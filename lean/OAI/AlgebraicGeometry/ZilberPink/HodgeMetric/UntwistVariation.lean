module

import Mathlib.Analysis.Complex.AbsMax
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Untwist
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Variation of the logarithmic extension
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Filter _root_.Topology Metric

lemma circle_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℂ → X} {r C : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → DifferentiableAt ℂ f z)
    (b : ∀ z, ‖z‖ = r → ‖f z‖ ≤ C) {z} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ C :=
  Complex.norm_le_of_forall_mem_frontier_norm_le (U := closedBall 0 r)
    isBounded_closedBall
    (DifferentiableOn.diffContOnCl (by
      rw [isClosed_closedBall.closure_eq]
      exact fun w hw => (h w (mem_closedBall_zero_iff.mp hw)).differentiableWithinAt))
    (fun z hz => b z (by simpa [mem_sphere] using frontier_closedBall_subset_sphere hz))
    (subset_closure (mem_closedBall_zero_iff.mpr hz))

namespace UntwistedFrame

variable {b : NearbyMark B} {V : PeriodVariation B n} (s : UntwistedFrame b V)

lemma minus {y τ} (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) :
    (s.F y (Puiseux.q τ)).val = wave s.nc (-τ) * (V.P (b.seat y τ)).val := by
  rw [s.raw _ _ h,← mul_assoc,← wave_add,neg_add_cancel,wave_zero,one_mul]

variable (hv : V.Good)
include hv

lemma punct {y : B.D.Mark} {w : ℂ} (h : ‖w‖ < 2*b.rad y) (hw : w ≠ 0) :
    ContinuousAt (fun p => (s.F p.1 p.2).val) (y,w) := by
  obtain ⟨l,a,e⟩ := lift_q hw
  rw [← e.self_of_nhds] at h
  have l' := a.continuousAt.comp (continuous_snd.continuousAt (x := (y,w)))
  have c : ContinuousAt (fun p : B.D.Mark × ℂ => wave s.nc (-(l p.2))) (y,w) :=
    ((analytic_wave s.nc _).continuousAt.comp l'.neg)
  exact (c.mul
    (Units.continuous_val.continuousAt.comp (hv.cont.continuousAt.comp
      (b.contAt continuousAt_fst l' h)))).congr (by
        filter_upwards [continuousAt_snd.eventually e,b.room_ev continuousAt_fst l' h]
          with p e hp
        exact ((s.minus hp.le).symm.trans (congrArg (fun w => (s.F p.1 w).val) e)))

lemma center_cont (y : B.D.Mark) :
    ContinuousAt (fun p => (s.F p.1 p.2).val) (y,0) := by
  have p : ‖(0:ℂ)‖ < 2*b.rad y := by have := b.pos y; rw [norm_zero]; positivity
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let c := (s.F y 0).val
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp <|
    (((s.hol _ _ p).continuousAt).eventually (ball_mem_nhds c (half_pos hε))).and
      ((continuous_norm.tendsto 0).eventually (gt_mem_nhds p))
  have ry : r < 2*b.rad y := by
    simpa [abs_of_pos hr] using (h (a := (r : ℂ)) (by simp [abs_of_pos hr])).2
  have ev : ∀ᶠ x in 𝓝 y, ∀ z ∈ sphere 0 r, (s.F x z).val ∈ ball c (ε/2) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    have wz := h (sphere_subset_closedBall hz)
    exact (s.punct hv wz.2 (ne_of_mem_sphere hz hr.ne')).eventually (isOpen_ball.mem_nhds wz.1)
  filter_upwards [continuousAt_fst.eventually (ev.and
    ((continuousAt_const.mul b.continuous_rad.continuousAt).eventually (lt_mem_nhds ry))),
    continuousAt_snd.eventually (closedBall_mem_nhds _ hr)] with ⟨x,z⟩ ⟨ev,rx⟩ hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (circle_bound (f := fun w => (s.F x w).val - c)
    (fun w hw => (s.hol _ _ (hw.trans_lt rx)).differentiableAt.sub_const _)
    (fun w hw => ?_) (mem_closedBall_zero_iff.mp hz)) (half_lt_self hε)
  simpa [dist_eq_norm] using (mem_ball.mp (ev w (by simpa using hw))).le

lemma cont : Continuous (fun y => s.F y 0) := by
  open scoped Matrix.Norms.Operator in
    exact Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun y =>
        (s.center_cont hv y).tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const))

lemma deriv_punct {f : ℂ → B.D.Mark} {z} (hf : Slice B.face f z)
    (a : ι → ℂ) (da : ∀ i, HasDerivAt (fun z => center B (f z) i) (a i) z)
    {w} (hw : w ≠ 0) (h : ‖w‖ < 2*b.rad (f z)) :
    HasDerivAt (fun u => (s.F (f u) w).val)
      ((s.F (f z) w).val * ∑ i, a i • view B (V.ω (some i)) (f z) w) z := by
  obtain ⟨τ,rfl⟩ := q_surj hw
  rw [s.minus h.le,mul_assoc]
  open scoped Matrix.Norms.Operator in
    exact ((hv.deriv_side b hf a da h).const_mul _).congr_of_eventuallyEq
      ((b.room_ev hf.cont continuousAt_const h).mono fun _ h => s.minus h.le)

open KaehlerDifferential

lemma fits (g : Plot B.D) :
    HasDerivAt (fun u => (s.F (g.pt u) 0).val)
      ((s.F (g.pt 0) 0).val * V.boundaryEval g) 0 := by
  let a i := g.hit (D ℚ B.D.A (B.face.X i))
  let r := b.rad (g.pt 0)
  have rp : 0 < r := b.pos _
  have ev : ∀ᶠ z in 𝓝 0, Slice B.face g.pt z ∧ r < 2*b.rad (g.pt z) :=
    ((show Glass g.pt 0 from ⟨g.cont,g.hol⟩).eventually.mono fun _ h =>
      ⟨h.cont,fun _ => h.hol _⟩).and
      ((continuousAt_const.mul (b.continuous_rad.continuousAt.comp g.cont)).eventually
        (lt_mem_nhds (show r < 2*r by linarith)))
  obtain ⟨U,hU,o,z⟩ := _root_.mem_nhds_iff.mp ev
  let H w z := (s.F (g.pt z) w).val
  have lu : TendstoLocallyUniformlyOn H (H 0) (𝓝[≠] 0) U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have f := ((hU hx).1.cont.tendsto.mono_left nhdsWithin_le_nhds).comp
      (tendsto_snd (f := 𝓝[≠] (0:ℂ)) (g := 𝓝[U] x))
    have c := (s.center_cont hv (g.pt x)).tendsto
    exact ((c.comp (f.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
      (c.comp (f.prodMk_nhds (tendsto_fst.mono_right nhdsWithin_le_nhds)))).mono_right
      (nhds_le_uniformity _)
  have small : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 ∧ ‖w‖ < r :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((continuous_norm.tendsto _).eventually (gt_mem_nhds (by simpa using rp))))
  have d : ∀ᶠ w in 𝓝[≠] 0, DifferentiableOn ℂ (H w) U := by
    filter_upwards [small] with w hw x hx
    obtain ⟨slice,bnd⟩ := hU hx
    exact (s.deriv_punct hv slice _ (fun i => (slice.xy i).differentiableAt.hasDerivAt)
      hw.1 (hw.2.trans bnd)).differentiableAt.differentiableWithinAt
  suffices deriv (H 0) 0 = (s.F (g.pt 0) 0).val * V.boundaryEval g by
    rw [← this]
    exact ((lu.differentiableOn d o).differentiableAt (o.mem_nhds z)).hasDerivAt
  apply tendsto_nhds_unique ((lu.deriv d o).tendsto_at z)
  have c : Tendsto (fun w => ∑ i, a i • view B (V.ω (some i)) (g.pt 0) w)
      (𝓝[≠] 0) (𝓝 (V.boundaryEval g)) := by
    unfold PeriodVariation.boundaryEval
    simp_rw [← view_zero B]
    exact tendsto_finsetSum _ fun i _ =>
      ((analytic_view b _ _ (le_trans (by simpa using rp.le) (hU z).2.le)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).const_smul (a i)
  refine ((lu.tendsto_at z).mul c).congr' ?_
  filter_upwards [small] with w hw
  exact (s.deriv_punct hv (hU z).1 a (fun i => g.der _) hw.1 (hw.2.trans (hU z).2)).deriv.symm

end UntwistedFrame

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
