module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.MathematicalPhysics.NewtonianGravity.CommonQuantitative

/-!
# Numerical differentiation by finite differences
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

open Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]

variable {r M : α → ℝ}

namespace RunsV

variable {x : ∀ a, E a} {f : ∀ a, E a → F a} {s : ∀ a, Set (E a)}

/-- Evaluate a Jacobian given just a remainder bound and evaluation of the function
itself on a neighborhood. -/
theorem jac {A : ∀ a, E a →L[ℝ] F a}
    (hx : RunsV m C x) (hf : RunsVOn m C f s)
    (hE : GoodDim m C E) (hF : GoodDim m C F)
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ∀ v, ‖v‖ < r a →
      x a + v ∈ s a ∧ ‖f a (x a + v) - f a (x a) - A a v‖ ≤ M a * ‖v‖^2) :
    RunsV m C A := by
  refine clm hE hF ?_
  intro β D p e v hv
  refine of_approx fun k => ?_
  have d := hE.lift e
  have d' := hF.lift e
  have mv := hv.moderate d
  let L b := M (p b) * ‖v b‖^2
  have hL : Moderate D L := (hM.lift e).mul
    (mv.pow (.const 2) (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => sq_nonneg _)
  -- t = eps j: small enough both in domain and in remainder
  obtain ⟨i, hi⟩ := ((hr.lift e).min (.eps k)).exists_lt
  obtain ⟨j, hj⟩ := (mv.max hL).guard i
  let t := D.eps j
  have small : ∀ᶠ b in D.l, ‖t b • v b‖ < r (p b) ∧ L b * t b ≤ D.eps k b := by
    filter_upwards [hi, hj] with b h₁ h₂
    obtain ⟨hr', he⟩ := lt_min_iff.mp (h₂.trans_lt h₁)
    have pos := (D.eps_pos j b).le
    rw [norm_smul, Real.norm_of_nonneg pos, mul_comm (t b)]
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left ..) pos).trans_lt hr',
      (mul_le_mul_of_nonneg_right (le_max_right ..) pos).trans he.le⟩
  have h₁ := (e.tendsto.eventually h).and small
  have gx := hf e (hx.lift e) (h₁.mono fun b hb => by
    have hr' := (norm_nonneg _).trans_lt hb.2.1
    simpa only [add_zero] using (hb.1 0 ((norm_zero).trans_lt hr')).1)
  have gy := hf e ((hx.lift e).add (smul (.eps j) hv d) d)
    (h₁.mono fun b hb => (hb.1 _ hb.2.1).1)
  have inv : RunsR m D (fun b => (t b)⁻¹) :=
    (RunsR.mag j).congr (Eventually.of_forall fun _ => (inv_inv _).symm)
  exact ⟨_, smul inv (gy.sub gx d') d', h₁.mono fun b hb =>
    (dist_slope_le (hb.1 _ hb.2.1).2 (D.eps_pos ..)).trans hb.2.2⟩

theorem fderiv (hx : RunsV m C x) (hf : RunsVOn m C f s)
    (hE : GoodDim m C E) (hF : GoodDim m C F)
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ∀ y ∈ ball (x a) (r a),
      y ∈ s a ∧ ContDiffAt ℝ 2 (f a) y ∧ ‖iteratedFDeriv ℝ 2 (f a) y‖ ≤ M a) :
    RunsV m C (fun a => fderiv ℝ (f a) (x a)) := by
  refine jac hx hf hE hF hr hM (h.mono fun a ha v hv => ?_)
  exact ⟨(ha _ ((dist_self_add_left ..).trans_lt hv)).1,
    norm_sub_linear_le (fun y hy => (ha y hy).2) hv⟩

end RunsV

namespace RunsR

variable {x : α → X} {f : α → X → Y} {s : α → Set X}

theorem jac {A : α → X →L[ℝ] Y}
    (hx : RunsR m C x) (hf : RunsROn m C f s)
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ∀ v, ‖v‖ < r a →
      x a + v ∈ s a ∧ ‖f a (x a + v) - f a (x a) - A a v‖ ≤ M a * ‖v‖^2) :
    RunsR m C A :=
  RunsV.jac hx hf.v (.const _) (.const _) hr hM h

theorem fderiv (hx : RunsR m C x) (hf : RunsROn m C f s)
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ∀ y ∈ ball (x a) (r a),
      y ∈ s a ∧ ContDiffAt ℝ 2 (f a) y ∧ ‖iteratedFDeriv ℝ 2 (f a) y‖ ≤ M a) :
    RunsR m C (fun a => fderiv ℝ (f a) (x a)) :=
  RunsV.fderiv hx hf.v (.const _) (.const _) hr hM h

end RunsR

@[nc] theorem NCAt.fderiv {f : X → Y} {x : X} (hf : NCAt f x) :
    NCAt (fderiv ℝ f) x := by
  have := Coord.finiteDimensional Y
  obtain ⟨s, hs, hn⟩ := hf.nc
  have hc : ContinuousAt (iteratedFDeriv ℝ 2 f) x :=
    ((hf.analyticAt.contDiffAt (n := 3)).differentiableAt_iteratedFDeriv
      (by decide)).continuousAt
  obtain ⟨B, hB⟩ := exists_gt ‖iteratedFDeriv ℝ 2 f x‖
  have hb : ∀ᶠ y in 𝓝 x, y ∈ s ∧ ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ B :=
    (eventually_mem_set.mpr hs).and
      ((hf.analyticAt.eventually_analyticAt.mono fun _ h => h.contDiffAt).and
        (hc.norm (ge_mem_nhds hB)))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨hf.analyticAt.fderiv, ball x (r/2), ball_mem_nhds _ (half_pos hr), ?_⟩
  intro β D y hy he
  refine RunsR.fderiv (s := fun _ => s) hy ?_ (.const (half_pos hr)) (.const B) ?_
  · intro _ _ _ _ _ hz hs
    exact hn hz hs
  · refine he.mono fun b hy z hz => h ((dist_triangle z (y b) x).trans_lt ?_)
    exact (add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq (add_halves _)

end OAI.MathematicalPhysics.NewtonianGravity.NC
