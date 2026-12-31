module
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Constant positive energy forms

A small interface for writing first-order symmetric hyperbolic systems
on finite-dimensional state spaces without committing to a basis or a
particular norm on the state space.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsEnergy (B : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  (∀ v w, B v w = B w v) ∧ ∀ v, v ≠ 0 → 0 < B v v

def IsSym (B : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) : Prop :=
  ∀ v w, B (A v) w = B v (A w)

lemma IsEnergy.nonneg {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsEnergy B) (v : E) : 0 ≤ B v v := by
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  · exact (h.2 v hne).le

open ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma IsEnergy.comp {B : F →L[ℝ] F →L[ℝ] ℝ} (h : IsEnergy B) {A : E →L[ℝ] F}
    (inj : Function.Injective A) : IsEnergy (B.bilinearComp A A) := by
  refine ⟨fun v w => h.1 (A v) (A w), fun v hv => h.2 (A v) ?_⟩
  exact (map_ne_zero_iff A inj).2 hv

variable (ι : Type*) [Fintype ι]

def piEnergy (B : E →L[ℝ] E →L[ℝ] ℝ) : (ι → E) →L[ℝ] (ι → E) →L[ℝ] ℝ :=
  ∑ i : ι, B.bilinearComp (proj i) (proj i)

lemma piEnergy_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : ι → E) :
    piEnergy ι B v w = ∑ i, B (v i) (w i) := by
  simp only [piEnergy, sum_apply]
  rfl

lemma IsEnergy.pi {B : E →L[ℝ] E →L[ℝ] ℝ} (h : IsEnergy B) : IsEnergy (piEnergy ι B) := by
  simp only [IsEnergy, piEnergy_apply]
  refine ⟨fun v w => Finset.sum_congr rfl fun _ _ => h.1 _ _, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => h.nonneg _) ⟨i, Finset.mem_univ _, h.2 _ hi⟩

variable (E) in
lemma exists_isEnergy [FiniteDimensional ℝ E] : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, IsEnergy B := by
  let b : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hb : IsEnergy b := ⟨fun v w => mul_comm v w, fun v h => mul_self_pos.2 h⟩
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  exact ⟨_, (hb.pi _).comp (A := e.toContinuousLinearMap) e.injective⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
