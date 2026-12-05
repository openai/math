module

public import OAI.DifferentialTopology.Stabilization
public import Mathlib.Analysis.Quaternion

/-! Deformation of a matrix family to one fixing the first coordinate vector. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def stabilizer (v:E) := {A:E→L[ℝ] E|A.IsInvertible ∧ A v=v}

open scoped Quaternion in
lemma stabilizer_retract (h : finrank ℝ E = 4) {v : E} (w : v ≠ 0) :
   ∃r:(E→L[ℝ] E)→(E→L[ℝ] E), ContinuousOn r (isomorphismLocus E E) ∧ MapsTo r (isomorphismLocus E E) (stabilizer v) ∧
      ∀ A, A v = v → r A = A := by
 let C: E ≃L[ℝ] ℍ:= (LinearEquiv.ofFinrankEq E ℍ
   (h.trans Quaternion.finrank_eq_four.symm)).toContinuousLinearEquiv
 have n : C v ≠ 0 := (map_ne_zero_iff _ C.injective).mpr w
 have g {A:E→L[ℝ] E} (a:A.IsInvertible):C (A v)≠0:=(map_ne_zero_iff _ C.injective).mpr
    ((map_ne_zero_iff _ a.injective).mpr w)
 let t:=fun A:E→L[ℝ] E=>C v * (C (A v))⁻¹
 refine ⟨fun A=> C.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.mul ℝ ℍ (t A)) ∘L
     C.toContinuousLinearMap ∘L A,?_,?_,?_⟩
 · unfold t; fun_prop (disch := intros; apply g; assumption)
 · intro A a; replace a := mem_isomorphismLocus.mp a
   have b : t A ≠ 0 := mul_ne_zero n (inv_ne_zero (g a))
   exact ⟨ContinuousLinearMap.isInvertible_equiv.comp
      ((iso_inj (L := ContinuousLinearMap.mul ℝ ℍ (t A)) fun _ _ e => mul_left_cancel₀ b e).comp
        (ContinuousLinearMap.isInvertible_equiv.comp a)),
      by change C.symm (C v * _ * C (A v)) = v
         rw [inv_mul_cancel_right₀ (g a), C.symm_apply_apply]⟩
 intro A a; refine ContinuousLinearMap.ext fun u =>?_
 show C.symm (t A * C (A u)) = A u
 simp [t, a, n]

variable {X : Type}
 [TopologicalSpace X]

omit [FiniteDimensional ℝ F] in
lemma fixes_first_axis {A:ℝ×F →L[ℝ] ℝ×F}(h:A (1,0)=(1,0))(r:ℝ):A (r,0)=((1:ℝ→L[ℝ] ℝ) r,0):=by
   rw [show (r, (0 : F)) = r • ((1 : ℝ), 0) by simp, map_smul, h]
   simp

lemma homotopicOn_lower
   {A:X→ℝ×F →L[ℝ] ℝ×F}
   (h : finrank ℝ F = 3)
   (q : HomotopicOn (fun _ => 1) A univ (isomorphismLocus _ _))
   (f :∀ x, A x (1, 0) = (1, 0)) :
   HomotopicOn (fun _ => 1) (secondBlock ∘ A) univ (isomorphismLocus _ _) := by
 obtain ⟨r, c, m, e⟩ := stabilizer_retract (E := ℝ×F) (by simp[finrank_prod, h])
    (v := (1, 0)) (by simp [Prod.ext_iff])
 exact (((q.join c m).congrNear (g' := A) (f' := fun _ => 1) (fun _ _ => (e 1 rfl).symm)
         (fun x _ => (e _ (f x)).symm)).join continuous_secondBlock.continuousOn fun _ a =>
   show _ ∈ isomorphismLocus F F from secondBlock_invertible a.1 (fixes_first_axis a.2))

end DifferentialTopology

end

end

end OAI
