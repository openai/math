import OAI.Algebra.BigradedComplex.Complex
import OAI.CategoryTheory.Bigraded.GradedSpace

/-!
A direct sum decomposition determines a grading operator whose weight spaces are exactly the given
summands.
-/

namespace OAI.CategoryTheory.Bigraded

open OAI.Algebra.BigradedComplex
open Submodule

/-! ## Translate `Grading` to `GradedSpace` exactly -/

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Grading ℂ M)
noncomputable section

/-- Weighted sum on `Grading`. -/
def gradingOperator := L.sumMaps fun i => weight i • (LinearMap.id : Module.End ℂ M)

lemma gradingOperator_apply (i) (x : M) (h : x ∈ L.component i) :
    gradingOperator L x = weight i • x := by
  unfold gradingOperator
  rw [L.sumMaps_apply h _]; rfl

/-- More convenient for the eigenspace calculation. -/
lemma proj_gradingOperator (i) (x : M) :
    L.proj i (gradingOperator L x) = weight i • L.proj i x := by
  induction x using L.induction with
  | A x y h g => simp only [map_add,h,g,smul_add]
  | H j x h =>
    rw [gradingOperator_apply L j x h, map_smul]
    by_cases hi : i = j
    · subst i; rfl
    · rw [L.proj_eq_zero_of_ne hi h, smul_zero, smul_zero]

/-- `GradedSpace` carried by direct-sum over `Grading`. -/
def ofDecomposition : GradedSpace := {
  carrier := M
  grading := gradingOperator L
  spanned s h x := by
    induction x using L.induction with
    | H i x hx => exact h i x (gradingOperator_apply _ _ _ hx)
    | A x y hx hy => exact s.add_mem hx hy
}

lemma hasDegree_iff_mem (i) (x : M) : (ofDecomposition L).HasDegree i x ↔ x ∈ L.component i := by
  refine ⟨?_, fun h => ?_⟩
  · intro h
    change gradingOperator L x = weight i • x at h
    have eq : x = L.proj i x := by
      suffices hz : ∀ j, L.proj j (L.proj i x) = L.proj j x by
        have hx : L.components (L.proj i x) = L.components x := Finsupp.ext hz
        have inv : Function.Injective L.components := by
          intro x y hh
          let f : M →ₗ[ℂ] M := L.sumMaps fun _ => LinearMap.id
          have hv : f = LinearMap.id := L.hom_ext (fun i z hi => L.sumMaps_apply hi _)
          have eq : f x = f y :=
            congrArg (Finsupp.lsum ℂ (fun _ => (LinearMap.id : Module.End ℂ M))) hh
          rwa [hv] at eq
        exact (inv hx).symm
      intro j
      by_cases hm : j = i
      · subst j; exact L.proj_idempotent i x
      · rw [L.proj_orthogonal _ _ _ hm]
        have hv := proj_gradingOperator L j x
        rw [h, map_smul] at hv
        have zero : (weight i - weight j) • L.proj j x = 0 := by rw [sub_smul,hv,sub_self]
        exact ((smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr
              (weight_injective.ne (Ne.symm hm)))).symm
    exact ⟨x, eq.symm⟩
  · exact gradingOperator_apply _ _ _ h

end

end OAI.CategoryTheory.Bigraded
