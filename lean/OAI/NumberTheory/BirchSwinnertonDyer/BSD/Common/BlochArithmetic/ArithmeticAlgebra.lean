module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MWBasis

/-!
# Elementary counts for the Bloch arithmetic

Use a decomposition into a finite group and chosen lifts of a basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochArithmetic

open Function Filter

section Finite

variable (p : Nat.Primes) (X : Type) [AddCommGroup X] [Finite X]

lemma eventual_alogs :
    ∀ᶠ n : ℕ in atTop, alog p (ntors X (p.val ^ n)) = alog p X ∧
      alog p (ModPow p n X) = alog p X := by
  obtain ⟨k,hk⟩ := boundedPTorsion_of_fg p X
  filter_upwards [eventually_ge_atTop k] with n hn
  let f := nsmulAddMonoidHom (α := X) (p.val ^ n)
  have hr : alog p f.range = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p.val h
    obtain ⟨y,hy⟩ : ∃ y, p.val ^ n • y = x.val := x.prop
    have hy0 := hk (n+1) y (by
      rw [pow_succ', mul_smul, hy]
      exact congrArg Subtype.val (show p.val • x = 0 from hx ▸ addOrderOf_nsmul_eq_zero x))
    have hx0 : x = 0 := Subtype.ext (by
      rw [← hy, ← Nat.sub_add_cancel hn, pow_add, mul_smul, hy0, smul_zero]
      rfl)
    rw [hx0, addOrderOf_zero] at hx
    exact p.prop.ne_one hx.symm
  constructor
  · have h : Exact (ntors X (p.val^n)).subtype f.rangeRestrict :=
      fun _ => ⟨fun h => ⟨⟨_, congrArg Subtype.val h⟩,rfl⟩,
        by rintro ⟨x,rfl⟩; exact Subtype.ext x.prop⟩
    rw [alog_exact p h Subtype.val_injective f.rangeRestrict_surjective, hr, add_zero]
  · have h : Exact f.range.subtype (ModPow.mk p n) := by
      intro x
      rw [ModPow.mk_eq_zero]
      exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.prop⟩
    rw [alog_exact p h Subtype.val_injective (ModPow.mk_surjective p n), hr, zero_add]

end Finite

variable {ι M : Type} [AddCommGroup M]

def linComb [Fintype ι] (b : ι → M) : (ι → ℤ) →+ M where
  toFun z := ∑ i, z i • b i
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]

lemma linComb_single [Fintype ι] [DecidableEq ι] (b : ι → M) (i : ι) :
    linComb b (Pi.single i 1) = b i := by
  simp [linComb,Pi.single_apply]

/-- A projection and basis section with finite kernel. -/
structure Frame (ι M : Type) [AddCommGroup M] where
  coord : M →+ (ι → ℤ)
  sec : (ι → ℤ) →+ M
  leftInv : LeftInverse coord sec
  finite : Finite coord.ker

namespace Frame

attribute [instance] Frame.finite

variable (X : Frame ι M)

section Lift

variable [Fintype ι] {N : Type} [AddCommGroup N]

private lemma comb_leftInv (f : N →+ (ι → ℤ)) (b : ι → N)
    [DecidableEq ι] (h : ∀ i, f (b i) = Pi.single i 1) :
    LeftInverse f (linComb b) := by
  intro x
  ext i
  simp [linComb,h,Finset.sum_apply,Pi.single_apply]

end Lift

attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

lemma exists_of_basis [Fintype ι] (b : ι → M) (hb : IsMWBasis b)
    (ht : Nat.card (Submodule.torsion ℤ M) ≠ 0) :
    ∃ X : Frame ι M, X.sec = linComb b ∧
      Nat.card X.coord.ker = Nat.card (Submodule.torsion ℤ M) := by
  classical
  let T := Submodule.torsion ℤ M
  let e := hb.basis.equivFun
  let f := (e.toLinearMap.comp T.mkQ).toAddMonoidHom
  have hf (i) : f (b i) = Pi.single i 1 := by
    show e ((Submodule.torsion ℤ M).mkQ (b i)) = _
    rw [← hb.basis_apply]
    ext j
    simp [e,Pi.single_apply,eq_comm]
  have hc : Nat.card f.ker = Nat.card T := by
    refine Nat.card_congr ((Equiv.refl M).subtypeEquiv ?_)
    intro x
    show e (T.mkQ x) = 0 ↔ x ∈ T
    rw [EmbeddingLike.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero _
  exact ⟨⟨f,_,comb_leftInv _ b hf,Nat.finite_of_card_ne_zero (hc.symm ▸ ht)⟩,rfl,hc⟩


open PadicCompletion

variable [Finite ι] (p : Nat.Primes)

abbrev keel : PadicCompletion p M →ₗ[ℤ_[p]] (ι → ℤ_[p]) :=
  (piIntEquiv p ι).symm.toLinearMap.comp (PadicCompletion.map p X.coord)

lemma keel_of_sec [DecidableEq ι] (i) :
    X.keel p (of p (X.sec (Pi.single i 1))) = Pi.single i 1 := by
  rw [keel,LinearMap.comp_apply,map_of,X.leftInv _, ← piIntEquiv_single]
  exact LinearEquiv.symm_apply_apply ..

lemma keel_spec :
    Surjective (X.keel p) ∧ Finite (X.keel p).ker ∧
      alog p (X.keel p).ker = alog p X.coord.ker := by
  have sur : Surjective X.coord := fun z => ⟨_,X.leftInv z⟩
  refine ⟨(piIntEquiv p ι).symm.surjective.comp (map_surjective p _ sur),?_⟩
  let f := PadicCompletion.map p X.coord.ker.subtype
  have e : Exact X.coord.ker.subtype X.coord := fun z =>
    ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩,by rintro ⟨w,rfl⟩; exact w.prop⟩
  have b := boundedPTorsion_of_fg p (ι → ℤ)
  have hf : Injective f := map_injective_of_boundedPTorsion p e Subtype.val_injective b
  have k : (X.keel p).ker = f.range := by
    rw [keel,LinearEquiv.ker_comp]
    exact Submodule.ext (map_exact p e sur b)
  rw [k]
  let g := (LinearEquiv.ofInjective f hf).toEquiv
  exact ⟨Finite.of_equiv _ g,(alog_congr p g.symm).trans (alog_of_finite ..)⟩

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochArithmetic
