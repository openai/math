module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Profile

/-!
# Rate weights

Multiply any of the core depth exponents (spatial weights, `m`, word gains)
by κ: get affine functions of the rates, on the open set where κ is nonzero.
This simple observation helps when rates vary as parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Wedge

/-- Functions becoming affine in the rates upon multiplication by κ. -/
def Weight (f : Rates → ℝ) : Prop :=
  ∃ (b : ℝ) (A : Rates →L[ℝ] ℝ), ∀ v : Rates, v.κ ≠ 0 → v.κ * f v = b + A v

namespace Weight

variable {f g : Rates → ℝ}

lemma add (h : Weight f) (j : Weight g) : Weight (fun v => f v + g v) := by
  obtain ⟨b, A, h⟩ := h; obtain ⟨c, B, j⟩ := j
  refine ⟨b + c, A + B, fun v hv => ?_⟩
  rw [mul_add, h v hv, j v hv, add_apply]
  exact add_add_add_comm ..

lemma neg (h : Weight f) : Weight (fun v => - f v) := by
  obtain ⟨b, A, h⟩ := h
  refine ⟨-b, -A, fun v hv => ?_⟩
  rw [mul_neg, h v hv, neg_apply]
  abel

lemma const (a : ℝ) : Weight (fun _ => a) :=
  ⟨0, a • Axes.coord 0, fun _ _ => by rw [zero_add]; exact mul_comm _ _⟩

lemma wt (i : Fin 3) : Weight (fun v => Wedge.wt v i) := by
  cases i using Fin.cases with
  | zero => exact const 1
  | succ i =>
    refine ⟨0, Axes.coord i.castSucc.succ, fun v hv => ?_⟩
    rw [zero_add]
    exact mul_div_cancel₀ _ hv

lemma gain (w : Word) : Weight (fun v => w.gain v) := by
  induction w with
  | nil => exact const 0
  | cons a w ih =>
    apply add (f := fun v => a.gain v) _ ih
    cases a with
    | mul i => exact wt i
    | diff i => exact (wt i).neg
    | prim => exact const 1

lemma m : Weight Source.m := by
  refine ⟨1, (-1 / 2 : ℝ) • (Axes.coord 1 + Axes.coord 2), fun v hv => ?_⟩
  change _ = 1 + (-1 / 2 : ℝ) * (v.b 0 + v.b 1)
  unfold Source.m Rates.s Rates.α
  field_simp
  ring

lemma smooth (h : Weight f) (v : Rates) (hv : v.κ ≠ 0) : CAt ⊤ f v := by
  obtain ⟨b, A, h⟩ := h
  have e : CAt ⊤ Rates.κ v := contDiffAt_apply _ _ 0 _
  apply (((contDiffAt_const (c := b)).add A.contDiff.contDiffAt).div e hv).congr_of_eventuallyEq
  filter_upwards [e.continuousAt.eventually_ne hv] with u hu
  exact (eq_div_iff hu).mpr ((mul_comm _ _).trans (h u hu))

end Weight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio
