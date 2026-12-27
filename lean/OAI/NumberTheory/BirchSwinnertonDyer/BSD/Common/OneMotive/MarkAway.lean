module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AwayInput

/-!
# Uniqueness and existence of away primitives

At fixed p and auxiliary coefficient prime ℓ ≠ p, the primitive at a
bounded mark is simply an invariant rational lift. It is unique, and
integral for almost all ℓ (with p fixed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix Filter

namespace BSD.Common.OneMotive

open P4

variable {Y : GS ℚ} [Y.IsSemiAV] {a : Shape} (M : OneMotive Y a) (p ℓ : Nat.Primes)

lemma atPrime_ext (d d' : (M.cof.atPrime p ℓ).V)
    (hd : ∀ g, (M.cof.atPrime p ℓ).V.ρ g d = d)
    (hd' : ∀ g, (M.cof.atPrime p ℓ).V.ρ g d' = d')
    (h : M.proj d = M.proj d') : d = d' := by
  obtain ⟨v, hv⟩ := (M.exact_atPrimeV p ℓ (d - d')).mp
    (by rw [π_atPrimeV, map_sub, h, sub_self])
  have h0 : v = 0 := by
    refine Y.cof_fixed_zero p ℓ _ (fun g => M.injective_ι_atPrimeV p ℓ ?_)
    rw [CRep.Hom.comm, hv, map_sub, hd, hd']
  rw [h0, map_zero] at hv
  exact sub_eq_zero.mp hv.symm

private theorem exists_primAway (i : a) :
    ∃ d : (M.cof.atPrime p ℓ).V,
      (∀ g, (M.cof.atPrime p ℓ).V.ρ g d = d) ∧
      (ℓ ≠ p → M.point i ∈ Y.boundedAt p → M.proj d = Pi.single i 1) := by
  by_cases h : ℓ ≠ p ∧ M.point i ∈ Y.boundedAt p
  · obtain ⟨v, hv⟩ := Y.cof_split p ℓ h.1
      ⟨Y.extend ℚ ℚ_[p] (M.point i), h.2⟩ _ (M.isKummerLoc_mark p ℓ i)
    refine ⟨Pi.single (M.right i) 1 - M.ι.atPrimeV p ℓ v, fun g => ?_, fun _ _ => ?_⟩
    · rw [map_sub, sub_eq_sub_iff_sub_eq_sub, M.mark_shiftV, ← CRep.Hom.comm, ← map_sub]
      exact congrArg _ (hv g)
    · rw [← π_atPrimeV M p ℓ, map_sub, π_atPrimeV_mark,
        (M.exact_atPrimeV p ℓ).apply_apply_eq_zero, sub_zero]
  · exact ⟨0, fun _ => map_zero _, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩

/-- Invariant rational lift when ℓ ≠ p and the mark is bounded. -/
@[no_expose] def primAway (i : a) : M.shape → ℚ_[ℓ] :=
  (M.exists_primAway p ℓ i).choose

lemma primAway_fixed (i : a) (g) :
    (M.cof.atPrime p ℓ).V.ρ g (M.primAway p ℓ i) = M.primAway p ℓ i :=
  (M.exists_primAway p ℓ i).choose_spec.1 g

lemma proj_primAway {i : a} (hne : ℓ ≠ p) (hi : M.point i ∈ Y.boundedAt p) :
    M.proj (M.primAway p ℓ i) = Pi.single i 1 :=
  (M.exists_primAway p ℓ i).choose_spec.2 hne hi

lemma eq_primAway {i : a} (hne : ℓ ≠ p) (hi : M.point i ∈ Y.boundedAt p)
    (d : (M.cof.atPrime p ℓ).V) (hd : ∀ g, (M.cof.atPrime p ℓ).V.ρ g d = d)
    (hπ : M.proj d = Pi.single i 1) :
    d = M.primAway p ℓ i :=
  M.atPrime_ext p ℓ d _ hd (M.primAway_fixed p ℓ i) (hπ.trans (M.proj_primAway p ℓ hne hi).symm)

variable {Z : GS ℚ} [Z.IsSemiAV]

lemma map_primAway {i : a} (N : OneMotive Z a) (f : M.cof ⟶ N.cof)
    (h : f ≫ N.π = M.π)
    (hne : ℓ ≠ p) (hi : M.point i ∈ Y.boundedAt p) (hi' : N.point i ∈ Z.boundedAt p) :
    f.atPrimeV p ℓ (M.primAway p ℓ i) = N.primAway p ℓ i := by
  apply N.eq_primAway p ℓ hne hi'
  · intro g
    rw [← CRep.Hom.comm, M.primAway_fixed]
  · rw [← π_atPrimeV N p ℓ, ← LinearMap.comp_apply, ← CRep.hom_comp,
      ← Coeff.comp_atPrimeV, h, π_atPrimeV, proj_primAway M p ℓ hne hi]

lemma map_primAway_absolute (f : M.cof ⟶ Z.cof) (i : a) :
    f.atPrimeV p ℓ (M.primAway p ℓ i) = 0 :=
  Z.cof_fixed_zero p ℓ _ (by intro g; rw [← CRep.Hom.comm, M.primAway_fixed])

/-! ### Integrality -/

omit [Y.IsSemiAV] in
private theorem exists_primAwayInt (i : a) :
    ∃ d : M.shape → ℤ_[ℓ],
      (∀ g, (M.cof.atPrime p ℓ).act g *ᵥ d = d) ∧
      ((∃ z : M.shape → ℤ_[ℓ], (∀ g, (M.cof.atPrime p ℓ).act g *ᵥ z = z) ∧
        M.proj z = Pi.single i 1) → M.proj d = Pi.single i 1) := by
  by_cases h : ∃ z : M.shape → ℤ_[ℓ], (∀ g, (M.cof.atPrime p ℓ).act g *ᵥ z = z) ∧
      M.proj z = Pi.single i 1
  · obtain ⟨d, hd, hπ⟩ := h
    exact ⟨d, hd, fun _ => hπ⟩
  · exact ⟨0, fun _ => mulVec_zero _, fun h' => (h h').elim⟩

/-- Auxiliary integral vector, lifting whenever an integral lift exists. -/
@[no_expose] def primAwayInt (i : a) : M.shape → ℤ_[ℓ] :=
  (M.exists_primAwayInt p ℓ i).choose

omit [Y.IsSemiAV] in
lemma primAwayInt_fixed (i : a) (g) :
    (M.cof.atPrime p ℓ).act g *ᵥ M.primAwayInt p ℓ i = M.primAwayInt p ℓ i :=
  (M.exists_primAwayInt p ℓ i).choose_spec.1 g

lemma eventually_proj_primAwayInt :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ i, M.point i ∈ Y.boundedAt p →
      M.proj (M.primAwayInt p ℓ i) = Pi.single i 1 := by
  filter_upwards [Y.cof_split_int p] with ℓ h i hi
  obtain ⟨v, hv⟩ := h ⟨Y.extend ℚ ℚ_[p] (M.point i), hi⟩ _ (M.isKummerLoc_mark p ℓ i)
  apply (M.exists_primAwayInt p ℓ i).choose_spec.2
  refine ⟨Pi.single (M.right i) 1 - M.incl v, fun g => ?_, ?_⟩
  · rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub]
    erw [M.mark_shift, hv, map_sub, M.act_incl]
    rfl
  · rw [map_sub, proj_single_right, proj_incl, sub_zero]

lemma coe_primAwayInt (hne : ℓ ≠ p) {i : a} (hi : M.point i ∈ Y.boundedAt p)
    (he : M.proj (M.primAwayInt p ℓ i) = Pi.single i 1) :
    (fun j => (M.primAwayInt p ℓ i j : ℚ_[ℓ])) = M.primAway p ℓ i := by
  refine M.eq_primAway p ℓ hne hi _ (fun g => ?_) ?_
  · ext j
    let f := algebraMap ℤ_[ℓ] ℚ_[ℓ]
    change (((M.cof.atPrime p ℓ).act g).map f *ᵥ (f ∘ _)) j = _
    rw [← RingHom.map_mulVec, primAwayInt_fixed]
    rfl
  · ext j
    change ((M.proj (M.primAwayInt p ℓ i) j : ℤ_[ℓ]) : ℚ_[ℓ]) = _
    simp [he, Pi.single_apply, apply_ite]

lemma eventually_coe_primAwayInt :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ i, M.point i ∈ Y.boundedAt p →
      (fun j => (M.primAwayInt p ℓ i j : ℚ_[ℓ])) = M.primAway p ℓ i := by
  filter_upwards [eventually_cofinite_ne p, M.eventually_proj_primAwayInt p] with ℓ hne h i hi
  exact M.coe_primAwayInt p ℓ hne hi (h i hi)

/-- For almost all coefficient primes, at every level, there is at most
one local invariant vector with any given projection. -/
lemma eventually_fixed_ext_mod :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ n (v w : M.shape → ZMod (ℓ.val ^ n)),
      M.proj v = M.proj w →
      (∀ g, ((M.cof.atPrime p ℓ).act g).map (PadicInt.toZModPow n) *ᵥ v = v) →
      (∀ g, ((M.cof.atPrime p ℓ).act g).map (PadicInt.toZModPow n) *ᵥ w = w) →
      v = w := by
  filter_upwards [Y.cof_fixed_mod p M] with ℓ h n v w hp hv hw
  rw [← sub_eq_zero]
  apply h
  · rw [map_sub, hp, sub_self]
  · intro g
    rw [mulVec_sub, hv, hw]

/-- For almost all coefficient primes, at every level, a local invariant
with projection supported on the bounded mark i is a multiple of its lift. -/
lemma eventually_primAwayInt_mod :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ i, M.point i ∈ Y.boundedAt p →
      ∀ n (r : ZMod (ℓ.val ^ n)) (v : M.shape → ZMod (ℓ.val ^ n)),
      M.proj v = Pi.single i r →
      (∀ g, ((M.cof.atPrime p ℓ).act g).map (PadicInt.toZModPow n) *ᵥ v = v) →
      v = r • (PadicInt.toZModPow n ∘ M.primAwayInt p ℓ i) := by
  filter_upwards [M.eventually_fixed_ext_mod p, M.eventually_proj_primAwayInt p]
    with ℓ he h i hi n r v hp hv
  refine he n v _ ?_ hv (fun g => ?_)
  · rw [hp]
    ext j
    change _ = r * PadicInt.toZModPow n (M.proj (M.primAwayInt p ℓ i) j)
    rw [h i hi, Pi.single_apply, Pi.single_apply]
    split <;> simp
  · rw [mulVec_smul]
    ext j
    rw [Pi.smul_apply, Pi.smul_apply]
    erw [← RingHom.map_mulVec, M.primAwayInt_fixed]
    rfl

end BSD.Common.OneMotive

end OAI.NumberTheory.BirchSwinnertonDyer
