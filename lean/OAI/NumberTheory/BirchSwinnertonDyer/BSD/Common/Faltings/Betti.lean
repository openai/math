module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeNTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeSpan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement

/-!
# Integral trace via periods

Betti action is faithful and compares with the Tate action.
Compare also `GS.tateCofEquiv` and `OneMotive.diff_eval` for 1-motives in the rational setting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open Function CategoryTheory
open scoped TensorProduct

section
variable (p : Nat.Primes) (A : GS ℂ)

private def thread : A.lattice →ₗ[ℤ] Tate p (A.pts ℂ) :=
  AddMonoidHom.toIntLinearMap {
    toFun x := {
      seq n := (A.latticeToNTors (p.val ^ n) x).val
      zero' := by
        rw [pow_zero, GS.latticeToNTors_val, Nat.cast_one, inv_one, one_smul]
        exact x.prop
      step' n := by
        erw [GS.latticeToNTors_val, GS.latticeToNTors_val, ← map_nsmul A.exp,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_mul,
          mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (NeZero.ne _), one_mul] }
    map_zero' := Tate.ext fun n => congrArg Subtype.val (map_zero _)
    map_add' x y := Tate.ext fun n => congrArg Subtype.val (map_add _ x y) }

variable [A.IsAV]

private lemma bc : IsBaseChange ℤ_[p] (thread p A) := by
  apply Tate.isBaseChange
  · intro x
    obtain ⟨y, hy⟩ := A.surjective_latticeToNTors (pow_ne_zero 1 p.prop.ne_zero)
      ⟨x 1, x.pow_smul 1⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · intro y hy
    have : y ∈ (A.latticeToNTors (p.val ^ 1)).ker := Subtype.ext hy
    rw [pow_one, A.ker_latticeToNTors p.prop.ne_zero] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨z, hz.symm⟩

private lemma complex_trace (f : End A) :
    LinearMap.trace ℤ_[p] _ (Tate.map (f.onPts ℂ)) =
      (LinearMap.trace ℤ _ f.onLattice : ℤ_[p]) := by
  have e : (bc p A).equiv.conj (f.onLattice.baseChange ℤ_[p]) =
      Tate.map (f.onPts ℂ) := by
    apply LinearMap.ext
    rintro x
    obtain ⟨x, rfl⟩ := (bc p A).equiv.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]
    | tmul c y =>
      rw [LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, map_smul]
      refine congrArg (c • ·) (Tate.ext fun n => ?_)
      change (A.latticeToNTors _ (f.onLattice y)).val = f.app _ (A.latticeToNTors _ y).val
      rw [GS.latticeToNTors_val, GS.latticeToNTors_val, f.app_exp, map_smul f.lie]
      rfl
  rw [← e, LinearMap.trace_conj', LinearMap.trace_baseChange]
  rfl

private lemma complex_inj (f : End A) (h : f.onLattice = 0) : f = 0 := by
  have e : A.periodSpan ≤ f.lie.ker :=
    Submodule.span_le.mpr fun x hx => by
      have := DFunLike.congr_fun h ⟨x, hx⟩
      exact congrArg Subtype.val this
  rw [A.periodSpan_av] at e
  apply GS.hom_ext_ac (a := RingHom.id ℂ)
  intro x
  obtain ⟨z, rfl⟩ := A.surjective_exp_complex x
  rw [f.app_exp, show f.lie z = 0 from e trivial, map_zero]
  rfl

end

variable {K : Type} [Field K] [Algebra K ℂ] (A : GS K) [A.IsAV]

def bettiEnd : End A →+* Module.End ℤ A.betti where
  toFun f := f.onBetti
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma bettiEnd_injective : Function.Injective (bettiEnd A) := by
  rw [injective_iff_map_eq_zero]
  exact fun f h => GS.bc_injective_ff (ff_field (algebraMap K ℂ)) (complex_inj _ _ h)

lemma trace_betti [CharZero K] (p : Nat.Primes) (f : End A) :
    LinearMap.trace ℤ_[p] _ (f.onTp p) = (LinearMap.trace ℤ _ (bettiEnd A f) : ℤ_[p]) := by
  let i : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let e : A.Tp p ≃ₗ[ℤ_[p]] Tate p (A.pts ℂ) :=
    .ofBijective (Tate.map (A.mapPts i)) (A.bijective_tate_map p _ _)
  have he : e.conj (f.onTp p) = Tate.map (f.onPts ℂ) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact Tate.ext fun n => (f.onPts_mapPts i (x n)).symm
  rw [← LinearMap.trace_conj' _ e, he]
  exact complex_trace p (A.bc (algebraMap _ ℂ)) (f.bc _)

private lemma quasi {M : Type} [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
    (x y : Module.End ℤ M) (n : ℕ) (hn : 0 < n) (he : x * y * x = n • x)
    (ht : LinearMap.trace ℤ M (x * y) = 0) : x = 0 := by
  let t := x.rangeRestrict ∘ₗ y
  change LinearMap.trace ℤ M (x.range.subtype ∘ₗ t) = 0 at ht
  have h : t ∘ₗ x.range.subtype = n • LinearMap.id :=
    LinearMap.ext fun ⟨_, z, hz⟩ => by subst_vars; exact Subtype.ext (DFunLike.congr_fun he z)
  rw [LinearMap.trace_comp_comm', h, map_nsmul, LinearMap.trace_id,
    nsmul_eq_mul, mul_eq_zero, or_iff_right (by exact_mod_cast hn.ne'),
    Nat.cast_eq_zero, Module.finrank_eq_zero_iff_of_free] at ht
  exact LinearMap.ext fun z => congrArg Subtype.val (Subsingleton.elim (x.rangeRestrict z) 0)

lemma trace_separates (f : End A)
    (h : ∀ g, LinearMap.trace ℤ _ (bettiEnd A (f * g)) = 0) : f = 0 := by
  let X : AV K := ⟨A, inferInstance⟩
  obtain ⟨n, hn, g, e⟩ := AV.exists_quasinverse (A := X) (B := X) f
  change End A at g
  change f * g * f = n • f at e
  apply bettiEnd_injective
  rw [map_zero]
  exact quasi _ (bettiEnd A g) n hn (by rw [← map_mul, ← map_mul, e, map_nsmul])
    (by rw [← map_mul, h])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
