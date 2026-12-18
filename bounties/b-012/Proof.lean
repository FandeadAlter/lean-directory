import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private theorem err_ne_zero_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    (hm : ∀ s code s', m s = .err code s' → code ≠ 0)
    (hf : ∀ a s code s', f a s = .err code s' → code ≠ 0) :
    ∀ s code s', (m >>= f) s = .err code s' → code ≠ 0 := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st => rw [hm_eq] at h; cases h; exact hm s code s' hm_eq
  | ok a s1 => rw [hm_eq] at h; exact hf a s1 code s' h

private theorem err_ne_zero_require (cond : Bool) (code : UInt64) (hc : code ≠ 0) :
    ∀ s c s', SolanaM.require cond code s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond
  · simp [SolanaM.fail] at h; obtain ⟨rfl, -⟩ := h; exact hc
  · simp [SolanaM.pure] at h

private theorem err_ne_zero_fail (code : UInt64) (hc : code ≠ 0) :
    ∀ s c s', (SolanaM.fail code : SolanaM Unit) s = .err c s' → c ≠ 0 := by
  intro s c s' h
  cases h; exact hc

private theorem err_ne_zero_pure {α : Type} (a : α) :
    ∀ s c s', (Pure.pure a : SolanaM α) s = .err c s' → c ≠ 0 := by
  intro s c s' h; cases h

private theorem err_ne_zero_rawLoadU64 (ptr : Ptr) :
    ∀ s c s', rawLoadU64 ptr s = .err c s' → c ≠ 0 := by
  intro s c s' h; cases h

private theorem err_ne_zero_rawLoadU8 (ptr : Ptr) :
    ∀ s c s', rawLoadU8 ptr s = .err c s' → c ≠ 0 := by
  intro s c s' h; cases h

-- reserve: fails are 1,2,overflow,3
private theorem err_ne_zero_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ∀ s c s', Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount s
      = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h

private theorem err_ne_zero_rawStoreU64 (ptr : Ptr) (v : UInt64) :
    ∀ s c s', rawStoreU64 ptr v s = .err c s' → c ≠ 0 := by
  intro s c s' h; cases h

private theorem err_ne_zero_pubkeyCopy (dst src : Ptr) :
    ∀ s c s', pubkeyCopy dst src s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold pubkeyCopy at h
  refine err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun _ =>
    err_ne_zero_rawStoreU64 _ _))))))) s c s' h

private theorem err_ne_zero_pubkeyEq (p1 p2 : Ptr) :
    ∀ s c s', pubkeyEq p1 p2 s = .err c s' → c ≠ 0 := by
  intro s c s' h
  have hok : pubkeyEq p1 p2 s = .ok (decide (readPubkey s p1 = readPubkey s p2)) s :=
    (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩
  rw [hok] at h; cases h

private theorem err_ne_zero_requireKeyEq (p1 p2 : Ptr) (err : UInt64) (hc : err ≠ 0) :
    ∀ s c s', requireKeyEq p1 p2 err s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold requireKeyEq at h
  exact err_ne_zero_bind _ _ (err_ne_zero_pubkeyEq _ _)
    (fun b => err_ne_zero_require b err hc) s c s' h

private theorem err_ne_zero_requireSigner (acc : AccountView) (err : UInt64) (hc : err ≠ 0) :
    ∀ s c s', AccountView.requireSigner acc err s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold AccountView.requireSigner AccountView.isSigner at h
  exact err_ne_zero_bind _ _ (err_ne_zero_bind _ _ (err_ne_zero_rawLoadU8 _)
      (fun b => err_ne_zero_pure (b != 0)))
    (fun b => err_ne_zero_require b err hc) s c s' h

private theorem err_ne_zero_requireWritable (acc : AccountView) (err : UInt64) (hc : err ≠ 0) :
    ∀ s c s', AccountView.requireWritable acc err s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold AccountView.requireWritable AccountView.isWritable at h
  exact err_ne_zero_bind _ _ (err_ne_zero_bind _ _ (err_ne_zero_rawLoadU8 _)
      (fun b => err_ne_zero_pure (b != 0)))
    (fun b => err_ne_zero_require b err hc) s c s' h

private theorem err_ne_zero_requireNonDup (acc : AccountView) (err : UInt64) (hc : err ≠ 0) :
    ∀ s c s', AccountView.requireNonDup acc err s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold AccountView.requireNonDup at h
  exact err_ne_zero_bind _ _ (err_ne_zero_rawLoadU8 _)
    (fun b => err_ne_zero_require _ err hc) s c s' h

private theorem err_ne_zero_nextCursor (acc : AccountView) :
    ∀ s c s', AccountView.nextCursor acc s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold AccountView.nextCursor at h
  refine err_ne_zero_bind _ _ (err_ne_zero_rawLoadU8 _) (fun dup => ?_) s c s' h
  by_cases hd : (dup == ABI.nonDupMarker) = true
  · simp only [hd]
    exact err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun _ => err_ne_zero_pure _)
  · simp only [hd]
    exact err_ne_zero_pure _

private theorem err_ne_zero_skipAccounts (cursor : Ptr) (rem : UInt64) :
    ∀ s c s', Input.skipAccounts cursor rem s = .err c s' → c ≠ 0 := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (cur : Ptr), r.toNat = n →
      ∀ s c s', Input.skipAccounts cur r s = .err c s' → c ≠ 0 from
    this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r cur hr s c s' h
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at h
    unfold Input.skipAccounts at h
    simp only [↓reduceDIte] at h
    cases h
  | succ k ih =>
    intro r cur hr s c s' h
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at h
    simp only [hne, ↓reduceDIte] at h
    refine err_ne_zero_bind _ _ (err_ne_zero_nextCursor _) (fun nxt => ?_) s c s' h
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    exact ih (r - 1) nxt hrsub

private theorem err_ne_zero_parse2 (input : Ptr) :
    ∀ s c s', Input.parse2 input s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold Input.parse2 Input.numAccounts at h
  exact err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun n =>
    err_ne_zero_bind _ _ (err_ne_zero_require _ Err.notEnoughAccountKeys (by decide)) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_nextCursor _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_nextCursor _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_skipAccounts _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun _ =>
    err_ne_zero_pure _)))))) s c s' h

private theorem err_ne_zero_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    ∀ s c s', Foundra.SpendQuota.initializeQuota quota authority budget perRequest s
      = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold Foundra.SpendQuota.initializeQuota AccountView.readDataU64
    AccountView.writeDataU64 at h
  exact err_ne_zero_bind _ _ (err_ne_zero_requireSigner _ Err.missingRequiredSignature (by decide)) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun version =>
    err_ne_zero_bind _ _ (err_ne_zero_require _ Err.accountAlreadyInitialized (by decide)) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_require _ Err.invalidArgument (by decide)) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_pubkeyCopy _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_rawStoreU64 _ _))))))))) s c s' h

private theorem err_ne_zero_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    ∀ s c s', Foundra.SpendQuota.reserveQuota quota authority sequence amount s
      = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold Foundra.SpendQuota.reserveQuota AccountView.readDataU64
    AccountView.writeDataU64 at h
  exact err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun version =>
    err_ne_zero_bind _ _ (err_ne_zero_require _ Err.uninitializedAccount (by decide)) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_requireKeyEq _ _ Err.incorrectProgramId (by decide)) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun budget =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun perRequest =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun reserved =>
    err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun expected =>
    err_ne_zero_bind _ _ (err_ne_zero_reserve _ _ _ _ _ _) (fun vals =>
    err_ne_zero_bind _ _ (err_ne_zero_rawStoreU64 _ _) (fun _ =>
    err_ne_zero_rawStoreU64 _ _))))))))) s c s' h

private theorem err_ne_zero_entrypoint (input : Ptr) :
    ∀ s c s', Foundra.SpendQuota.entrypoint input s = .err c s' → c ≠ 0 := by
  intro s c s' h
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts AccountView.dataLen loadU64 at h
  refine err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun count =>
    err_ne_zero_bind _ _ (err_ne_zero_require _ Err.invalidArgument (by decide)) (fun _ =>
    err_ne_zero_bind _ _ (err_ne_zero_parse2 _) (fun parsed =>
    match parsed with
    | (quota, authority, ix, programId) =>
      err_ne_zero_bind _ _ (err_ne_zero_require _ Err.invalidInstructionData (by decide)) (fun _ =>
      err_ne_zero_bind _ _ (err_ne_zero_requireNonDup _ Err.invalidAccountData (by decide)) (fun _ =>
      err_ne_zero_bind _ _ (err_ne_zero_requireNonDup _ Err.invalidAccountData (by decide)) (fun _ =>
      err_ne_zero_bind _ _ (err_ne_zero_requireWritable _ Err.invalidAccountData (by decide)) (fun _ =>
      err_ne_zero_bind _ _ (err_ne_zero_requireSigner _ Err.missingRequiredSignature (by decide)) (fun _ =>
      err_ne_zero_bind _ _ (err_ne_zero_requireKeyEq _ _ Err.illegalOwner (by decide)) (fun _ =>
      err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun size =>
      err_ne_zero_bind _ _ (err_ne_zero_require _ Err.invalidAccountData (by decide)) (fun _ =>
      err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun operation =>
      err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun first =>
      err_ne_zero_bind _ _ (err_ne_zero_rawLoadU64 _) (fun second => ?_)))))))))))))) s c s' h
  intro s c s' h
  by_cases h1 : (operation == 1) = true
  · rw [ite_eq_left h1] at h
    exact err_ne_zero_initializeQuota _ _ _ _ s c s' h
  · by_cases h2 : (operation == 2) = true
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      exact err_ne_zero_reserveQuota _ _ _ _ s c s' h
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      exact err_ne_zero_fail Err.invalidInstructionData (by decide) s c s' h

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      cases u
      rw [h] at accepted
      cases accepted
      rfl
    | err code s' =>
      rw [h] at accepted
      cases accepted
      exact absurd rfl (err_ne_zero_entrypoint input state 0 result h)
  unfold Foundra.SpendQuota.entrypoint at hok
  simp only [bind_ok_iff] at hok
  obtain ⟨count, s1, hcount, hok⟩ := hok
  obtain ⟨_, s2, hreq, hok⟩ := hok
  obtain ⟨parsed, s3, hparse, hok⟩ := hok
  obtain ⟨quota, auth, ix, programId⟩ := parsed
  -- purity: s1 = s2 = s3 = state
  have hs1 : s1 = state := PureM.numAccounts input state count s1 hcount
  have hs2 : s2 = s1 := PureM.require _ _ s1 _ s2 hreq
  have hs3 : s3 = s2 := PureM.parse2 input s2 _ s3 hparse
  rw [hs1] at hreq; rw [hs2, hs1] at hparse; rw [hs3, hs2, hs1] at hok
  -- parse2 facts
  unfold Input.parse2 at hparse
  simp only [bind_ok_iff] at hparse
  obtain ⟨n, t1, hn, hparse⟩ := hparse
  obtain ⟨_, t2, hnreq, hparse⟩ := hparse
  obtain ⟨acc1, t3, hacc1, hparse⟩ := hparse
  obtain ⟨after1, t4, hafter1, hparse⟩ := hparse
  obtain ⟨after, t5, hafter, hparse⟩ := hparse
  obtain ⟨ixLen, t6, hixLen, hparse⟩ := hparse
  have ht1 : t1 = state := PureM.numAccounts input state n t1 hn
  have ht2 : t2 = t1 := PureM.require _ _ t1 _ t2 hnreq
  have ht3 : t3 = t2 := PureM.nextCursor _ t2 acc1 t3 hacc1
  rw [ht1] at hnreq; rw [ht2, ht1] at hacc1
  -- acc1 = authority, quota = firstAccount
  have hacc1' : acc1 = authority := by
    have := hacc1.symm.trans second
    cases this; rfl
  rw [← hacc1'] at second
  obtain ⟨hquota, hauth⟩ : quota = Input.firstAccount input ∧ auth = acc1 := by
    cases hparse; exact ⟨rfl, rfl⟩
  rw [hquota, hauth] at hok
  obtain ⟨_, u1, hlen, hok⟩ := hok
  obtain ⟨_, u2, hnd1, hok⟩ := hok
  obtain ⟨_, u3, hnd2, hok⟩ := hok
  obtain ⟨_, u4, hw, hok⟩ := hok
  obtain ⟨_, u5, hsign, hok⟩ := hok
  have hu1 : u1 = state := PureM.require _ _ state _ u1 hlen
  have hu2 : u2 = u1 := PureM.requireNonDup _ _ u1 _ u2 hnd1
  have hu3 : u3 = u2 := PureM.requireNonDup _ _ u2 _ u3 hnd2
  have hu4 : u4 = u3 := PureM.requireWritable _ _ u3 _ u4 hw
  rw [hu1] at hnd1; rw [hu2, hu1] at hnd2; rw [hu3, hu2, hu1] at hw
  rw [hu4, hu3, hu2, hu1] at hsign
  -- signer fact
  have hsigner : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 := by
    unfold AccountView.requireSigner at hsign
    obtain ⟨b, v1, hb, hsign⟩ := (bind_ok_iff _ _ _ _ _).mp hsign
    have hv1 : v1 = state := PureM.isSigner _ state b v1 hb
    rw [hv1] at hsign
    have hcond := (require_ok_iff _ _ _ _ _).mp hsign
    unfold AccountView.isSigner at hb
    obtain ⟨byte, v2, hbyte, hb⟩ := (bind_ok_iff _ _ _ _ _).mp hb
    have hv2 : v2 = state := PureM.rawLoadU8 _ state byte v2 hbyte
    rw [hv2] at hb
    cases hb
    cases hbyte
    simp only [] at hcond
    -- hcond.1 : (state.readU8 (acc1 + offset) != 0) = true
    rw [← hacc1']
    intro hz
    rw [hz] at hcond
    simp at hcond
  obtain ⟨_, u6, howner, hok⟩ := hok
  obtain ⟨size, u7, hsize, hok⟩ := hok
  obtain ⟨_, u8, hsizeReq, hok⟩ := hok
  obtain ⟨operation, u9, hop, hok⟩ := hok
  obtain ⟨first, u10, hfirst, hok⟩ := hok
  obtain ⟨secondArg, u11, hsecond, hdispatch⟩ := hok
  have hu5 : u5 = state := PureM.requireSigner _ _ state _ u5 hsign
  have hu6 : u6 = u5 := PureM.requireKeyEq _ _ _ u5 _ u6 howner
  have hu7 : u7 = u6 := PureM.dataLen _ u6 size u7 hsize
  have hu8 : u8 = u7 := PureM.require _ _ u7 _ u8 hsizeReq
  have hu9 : u9 = u8 := PureM.loadU64 _ _ u8 operation u9 hop
  have hu10 : u10 = u9 := PureM.loadU64 _ _ u9 first u10 hfirst
  have hu11 : u11 = u10 := PureM.loadU64 _ _ u10 secondArg u11 hsecond
  rw [hu11, hu10, hu9, hu8, hu7, hu6, hu5] at hdispatch
  refine ⟨hsigner, ?_⟩
  by_cases hop1 : operation = 1
  · -- initializeQuota fails: version is 1, signer ok
    rw [show (operation == 1) = true by simp [hop1]] at hdispatch
    simp only [↓reduceIte] at hdispatch
    have hfail := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      (Input.firstAccount input) acc1 first secondArg state (by
        have h := initialized
        simp only [AccountView.dataPtr] at h ⊢
        rw [h]; decide)
    simp only [] at hfail
    rw [show SolanaM.runEntry (Foundra.SpendQuota.initializeQuota (Input.firstAccount input)
        acc1 first secondArg) state = (0, result) by
      unfold SolanaM.runEntry; rw [hdispatch]] at hfail
    exact absurd rfl hfail.1
  · by_cases hop2 : operation = 2
    · rw [show (operation == 1) = false by simp [hop1],
        show (operation == 2) = true by simp [hop2]] at hdispatch
      simp only [↓reduceIte] at hdispatch
      -- reserveQuota ok implies key eq: unfold
      have hdispatch' : (Foundra.SpendQuota.reserveQuota (Input.firstAccount input) acc1
          first secondArg) state = .ok () result := hdispatch
      unfold Foundra.SpendQuota.reserveQuota at hdispatch'
      change (AccountView.readDataU64 (Input.firstAccount input) 0 >>= _) state = .ok () result
        at hdispatch'
      obtain ⟨version, v1, hver, hdispatch⟩ := (bind_ok_iff _ _ _ _ _).mp hdispatch'
      obtain ⟨_, v2, hverReq, hdispatch⟩ := (bind_ok_iff _ _ _ _ _).mp hdispatch
      obtain ⟨_, v3, hkey, hdispatch⟩ := (bind_ok_iff _ _ _ _ _).mp hdispatch
      have hv1 : v1 = state := PureM.readDataU64 _ _ state version v1 hver
      have hv2 : v2 = v1 := PureM.require _ _ v1 _ v2 hverReq
      rw [hv1] at hverReq; rw [hv2, hv1] at hkey
      unfold requireKeyEq at hkey
      simp only [bind_ok_iff] at hkey
      obtain ⟨eq, w1, heq, hkey⟩ := hkey
      have hw1 : w1 = state := PureM.pubkeyEq _ _ state eq w1 heq
      rw [hw1] at hkey
      have hcond := (require_ok_iff _ _ _ _ _).mp hkey
      have hpub := (pubkeyEq_ok_iff _ _ _ _ _).mp heq
      rw [hcond.1] at hpub
      have : readPubkey state (AccountView.dataPtr (Input.firstAccount input) +
            Foundra.SpendQuota.authorityOffset) =
          readPubkey state (AccountView.keyPtr acc1) := by
        simpa using hpub.1.symm
      rwa [hacc1'] at this
    · rw [show (operation == 1) = false by simp [hop1],
        show (operation == 2) = false by simp [hop2]] at hdispatch
      simp [SolanaM.fail] at hdispatch
