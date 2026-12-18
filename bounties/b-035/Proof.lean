import LeanGuard

open LeanGuard

theorem encLE_decLE_canon : ∀ (k : Bytes), encLE k.length (decLE k) = k
  | [] => rfl
  | b :: bs => by
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, decLE, encLE]
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [h1, h2, encLE_decLE_canon bs]
    simp

theorem decLE_lt_canon : ∀ (k : Bytes), decLE k < 256 ^ k.length
  | [] => by simp [decLE]
  | b :: bs => by
    have hb : b.toNat < 256 := b.toNat_lt
    have ih := decLE_lt_canon bs
    simp only [List.length_cons, decLE, Nat.pow_succ]
    omega

theorem takeN_spec_canon {w : Nat} {bs a r : Bytes} (h : takeN w bs = some (a, r)) :
    a.length = w ∧ bs = a ++ r := by
  unfold takeN at h
  split at h
  · rename_i hw
    injection h with h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
    constructor
    · simp [List.length_take, hw]
    · exact (List.take_append_drop w bs).symm
  · cases h

theorem readLE_spec_canon {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  obtain ⟨⟨k, r'⟩, hk, h2⟩ := Option.map_eq_some_iff.mp h
  injection h2 with h2a h2b
  subst h2a; subst h2b
  obtain ⟨hlen, hbs⟩ := takeN_spec_canon hk
  constructor
  · have := decLE_lt_canon k
    rwa [hlen] at this
  · rw [hbs, ← hlen, encLE_decLE_canon]

theorem done_spec_canon {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    r = [] ∧ a = b := by
  unfold done at h
  split at h
  · rename_i hr
    exact ⟨hr, Option.some.inj h⟩
  · cases h

theorem takeN_eq_some_iff_canon {w : Nat} {bs a r : Bytes} :
    takeN w bs = some (a, r) ↔ a.length = w ∧ bs = a ++ r := by
  constructor
  · exact takeN_spec_canon
  · rintro ⟨hlen, rfl⟩
    rw [← hlen]; exact takeN_append a r

theorem readLE_eq_some_iff_canon {w : Nat} {bs r : Bytes} {n : Nat} :
    readLE w bs = some (n, r) ↔ n < 256 ^ w ∧ bs = encLE w n ++ r := by
  constructor
  · exact readLE_spec_canon
  · rintro ⟨hlt, rfl⟩
    exact readLE_encLE w n r hlt

theorem done_eq_some_iff_canon {α : Type} {a b : α} {r : Bytes} :
    done a r = some b ↔ r = [] ∧ a = b := by
  constructor
  · exact done_spec_canon
  · rintro ⟨rfl, rfl⟩; rfl

theorem decodeOptKey_spec_canon {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨
      ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  cases bs with
  | nil => simp [decodeOptKey] at h
  | cons x bs =>
    unfold decodeOptKey at h
    split at h
    · rename_i heq
      injection heq with hx hbs
      injection h with h1
      injection h1 with h1a h1b
      exact Or.inl ⟨h1a.symm, by rw [hx, hbs, h1b]⟩
    · rename_i heq
      injection heq with hx hbs
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨key, r'⟩, htake, h2⟩ := h
      injection h2 with h2a h2b
      obtain ⟨hlen, hbs'⟩ := takeN_spec_canon htake
      exact Or.inr ⟨key, h2a.symm, hlen, by rw [hx, hbs, hbs', h2b]⟩
    · cases h

theorem decodeSystem_canonical_canon {d : Bytes} {op : Op}
    (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeSystem at h
  split at h <;>
    try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
      done_eq_some_iff_canon] at h <;>
    first
      | obtain ⟨⟨a, b⟩, h1, rfl, rfl⟩ := h
      | cases h
  all_goals
    simp_all [readLE_eq_some_iff_canon, Op.kind, Op.WellFormed, encodeOp] <;> omega

theorem decodeToken_canonical_canon {d : Bytes} {op : Op}
    (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeToken at h
  split at h <;>
    try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
      done_eq_some_iff_canon] at h <;>
    first
      | obtain ⟨⟨a, b⟩, h1, ⟨c, e⟩, h3, rfl, rfl⟩ := h
      | obtain ⟨⟨a, b⟩, h1, rfl, rfl⟩ := h
      | obtain ⟨rfl, rfl⟩ := h
      | cases h
  case h_5 =>
    obtain (⟨rfl, rfl⟩ | ⟨key, rfl, hlen, rfl⟩) := decodeOptKey_spec_canon h3 <;>
      simp_all [readLE_eq_some_iff_canon, Op.kind, Op.WellFormed, encodeOp] <;> omega
  all_goals
    simp_all [readLE_eq_some_iff_canon, Op.kind, Op.WellFormed, encodeOp] <;> omega

theorem decodeComputeBudget_canonical_canon {d : Bytes} {op : Op}
    (h : decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeComputeBudget at h
  split at h <;>
    try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
      done_eq_some_iff_canon] at h <;>
    first
      | obtain ⟨⟨a, b⟩, h1, rfl, rfl⟩ := h
      | cases h
  all_goals
    simp_all [readLE_eq_some_iff_canon, Op.kind, Op.WellFormed, encodeOp] <;> omega

theorem decodeAta_canonical_canon {d : Bytes} {op : Op}
    (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeAta at h
  split at h <;> cases h
  simp_all [Op.kind, Op.WellFormed, encodeOp]

theorem decodeEsc_canonical_canon {d : Bytes} {e : EscOp}
    (h : decodeEsc d = some e) :
    (Op.esc e).kind = .escrow ∧ (Op.esc e).WellFormed ∧ encodeOp (Op.esc e) = d := by
  unfold decodeEsc at h
  split at h <;>
    try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
      done_eq_some_iff_canon] at h <;>
    first
      | obtain ⟨⟨ph, b1⟩, h1, ⟨pay, b2⟩, h2, ⟨salt, b3⟩, h3, ⟨n, b4⟩, h4,
          ⟨pr, b5⟩, h5, ⟨pv, b6⟩, h6, rfl, rfl⟩ := h
      | obtain ⟨⟨a, b⟩, h1, rfl, rfl⟩ := h
      | cases h
  case h_4 => injection h with h; subst h; simp_all [Op.kind, Op.WellFormed, encodeOp]
  case h_5 => injection h with h; subst h; simp_all [Op.kind, Op.WellFormed, encodeOp]
  all_goals
    simp_all [takeN_eq_some_iff_canon, readLE_eq_some_iff_canon,
      Op.kind, Op.WellFormed, encodeOp] <;> omega

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k <;> simp only [decodeOp] at h
  · exact decodeSystem_canonical_canon h
  · exact decodeToken_canonical_canon h
  · exact decodeComputeBudget_canonical_canon h
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact decodeEsc_canonical_canon he
  · exact decodeAta_canonical_canon h
  · injection h with h
    subst h
    exact ⟨rfl, trivial, rfl⟩
