module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.NC.Derivative

/-!
# Numerical differentiation with analytic bounds
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter Metric

variable {α : Type*} {C : Ctx α} {m : Mode}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

variable {x : α → E} {f : α → E → F} {s : α → Set E} {r M : α → ℝ}

private theorem half (hr : Guarded C r) : Guarded C (fun a => r a / 2) :=
  (hr.mul (.const (inv_pos.mpr zero_lt_two))).congr
    (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

private theorem moderate_div (hM : Moderate C M) (hr : Guarded C r) :
    Moderate C (fun a => M a / r a) :=
  (hM.mul hr.moderate_inv (hr.pos.mono fun _ ha => inv_nonneg.mpr ha.le)).congr
    (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

theorem RunsR.eval_analytic (hx : RunsR m C x) (hf : RunsROn .nc C f s)
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ball (x a) (r a) ⊆ s a ∧ ABound (r a) (f a) (x a) (M a)) :
    RunsR m C (fun a => f a (x a)) := by
  apply hf.eval hx
  intro k
  obtain ⟨i, hi⟩ := half hr
  obtain ⟨j, hj⟩ := (moderate_div hM (half hr)).guard k
  refine ⟨i ⊔ j, ?_⟩
  filter_upwards [h, hr.pos, hi, hj] with a ha hr0 hi hj y hy
  have hy' := (dist_comm ..).le.trans
    ((hy.trans (C.eps_anti (le_max_left ..) a)).trans hi)
  have hl := half_lt_self hr0
  have hp := (half_pos hr0).le
  refine ⟨ha.1 (mem_ball.mpr (hy'.trans_lt hl)), ?_⟩
  apply (ha.2.lip hl (mem_closedBall_self hp) (mem_closedBall.mpr hy')).trans
  rw [sub_half]
  exact (mul_le_mul_of_nonneg_left (hy.trans (C.eps_anti (le_max_right ..) a))
    (div_nonneg (ha.2.nonneg hr0) hp)).trans hj

theorem RunsR.fderiv_analytic
    (hx : RunsR m C x) (hf : RunsROn m C f s)
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ball (x a) (r a) ⊆ s a ∧ ABound (r a) (f a) (x a) (M a)) :
    RunsR m C (fun a => fderiv ℝ (f a) (x a)) := by
  have h' := half hr
  have hs := moderate_div (Moderate.const (↑(2 : ℕ))) h'
  refine hx.fderiv hf h'
    ((hs.pow (IsPoly.const 2) (h'.pos.mono fun _ h => div_nonneg (Nat.cast_nonneg _) h.le)).mul
      hM ((hr.pos.and h).mono fun _ ha => ha.2.2.nonneg ha.1)) ?_
  filter_upwards [h, hr.pos] with a ha hr0 y hy
  have ht := mem_ball.mp hy
  have hb := ha.2.move
    ((add_le_add_left ht.le (r a / 2)).trans_eq (add_halves (r a)))
  exact ⟨ha.1 (mem_ball.mpr (ht.trans (half_lt_self hr0))),
    hb.contDiffAt (half_pos hr0), hb.norm_iteratedFDeriv_le (half_pos hr0) 2⟩

theorem RunsR.fderiv_analytic_nc
    (hx : RunsR m C x) (hf : RunsROn .nc C f s)
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ball (x a) (r a) ⊆ s a ∧ ABound (r a) (f a) (x a) (M a)) :
    RunsR m C (fun a => fderiv ℝ (f a) (x a)) := by
  refine hx.fderiv_analytic (s := fun a => ball (x a) (r a / 2)) ?_ (half hr) hM ?_
  · intro β D p he y hy hs
    refine hy.eval_analytic (hf.lift he) ((half hr).lift he) (hM.lift he) ?_
    filter_upwards [he.tendsto.eventually h, hs] with b hb ht
    have hd := (add_le_add_left (mem_ball.mp ht).le _).trans_eq (add_halves (r (p b)))
    exact ⟨(ball_subset_ball' ((add_comm ..).le.trans hd)).trans hb.1, hb.2.move hd⟩
  · filter_upwards [h, hr.pos] with a ha hr0
    exact ⟨.rfl, ha.2.shrink (half_le_self hr0.le)⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC
