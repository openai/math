module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Stock
import OAI.Analysis.AsymptoticField.GaugeSpace.LayerEstimates
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# One-cell estimates

Strict linearization in dynamic units follows by applying Schwarz twice.
The full operations propagate any Mark mode (sequential limit stable),
which in particular gives analyticity for the Schwarz argument.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.NonlinearStack

open DifferentialLayer Analysis.AsymptoticField Matrix
open scoped Matrix.Norms.Elementwise

namespace Est

variable [Scale] {A : Type} [NormedCommRing A] [IsUltrametricDist A]
  [Algebra ℚ A] [NormedAlgebra 𝓡 A]
  {s : LayerSplice.Stock A} {c : Cell A} {p g : ℝ}

-- Local caches for the nested product spaces.
@[reducible] local instance (priority := high) :
    @NormedSpace 𝓡 (LayerSplice.Inputs A) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

@[reducible] local instance (priority := high) :
    @NormedSpace 𝓡 (LayerSplice.Outputs A) _ NormedAddCommGroup.toSeminormedAddCommGroup :=
  inferInstance

/-! ## Identifying the linearization -/

section

theorem lin_smul (h : CellLaw s c p g) (F v k x) :
    LayerSplice.lin c F v ((k : 𝓡) • x) = k • LayerSplice.lin c F v x := by
  rw [← algebraMap_smul A k x, ← algebraMap_smul A k (LayerSplice.lin c F v x)]
  have hk : c.slow (algebraMap 𝓡 A k) := by
    rw [Cell.slow, Algebra.algebraMap_eq_smul_one, h.smul_avg, h.avg_one]
  have ht : c.dt (algebraMap 𝓡 A k) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, h.smul_dt, Derivation.map_one_eq_zero, smul_zero]
  exact LayerSplice.lin_smul h.toLaws hk ht ..

section

omit [Scale] [Algebra ℚ A] [NormedAlgebra 𝓡 A]

theorem in_rd {x : LayerSplice.Inputs A} {r} (h : ‖x‖ ≤ Real.exp r) : (Gauge.norm A).ins.B x r := by
  simp only [Prod.norm_def, max_le_iff, Matrix.norm_le_iff (Real.exp_pos r).le,
    pi_norm_le_iff_of_nonneg (Real.exp_pos r).le] at h
  exact h

theorem out_rd {x : LayerSplice.Outputs A} {r}
    (h : (Gauge.norm A).outs.B x r) : ‖x‖ ≤ Real.exp r := by
  simp only [Prod.norm_def, max_le_iff, Matrix.norm_le_iff (Real.exp_pos r).le,
    pi_norm_le_iff_of_nonneg (Real.exp_pos r).le]
  exact h

end

variable [CompleteSpace A]

open Filter Topology Asymptotics in
/-- A quadratic error estimate in log coordinates gives the line derivative. -/
theorem of_quadratic {E Y : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {f L : E → Y} {z x : E} {q : ℝ} (C : ℝ)
    (homog : ∀ (t : 𝓡) v, L (t • v) = t • L v) (hx : ‖x‖ ≤ Real.exp q)
    (quad : ∀ {y : E} {r : ℝ}, r ≤ q → ‖y - z‖ ≤ Real.exp r →
      ‖f y - f z - L (y - z)‖ ≤ Real.exp (r + r + C)) :
    HasLineDerivAt 𝓡 f (L x) z x := by
  apply HasDerivAt.of_isLittleO
  simp only [sub_zero, zero_smul, add_zero]
  refine (IsBigO.of_bound (Real.exp (q + q + C)) ?_).trans_isLittleO
    (isLittleO_pow_id one_lt_two)
  have ht : ∀ᶠ t : 𝓡 in 𝓝 0, ‖t‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [ht] with t ht
  rcases eq_or_ne t 0 with rfl | ne
  · simp
  have hp := norm_pos_iff.mpr ne
  have hv : ‖z + t • x - z‖ ≤ Real.exp (Real.log ‖t‖ + q) := by
    rw [add_sub_cancel_left, norm_smul, Real.exp_add, Real.exp_log hp]
    gcongr
  have hr : Real.log ‖t‖ + q ≤ q := add_le_of_nonpos_left (Real.log_neg hp ht).le
  have := quad hr hv
  rw [add_sub_cancel_left, homog] at this
  refine this.trans_eq ?_
  simp only [Real.exp_add, Real.exp_log hp, norm_pow]
  rw [sq]
  ac_rfl

theorem line_deriv (h : CellLaw s c p g) (F m X) (x : LayerSplice.Inputs A) :
    HasLineDerivAt 𝓡 (LayerSplice.frozen c) (LayerSplice.lin c F X.1 x) (F, 0, m, X) x := by
  let z : LayerSplice.Inputs A := (F, 0, m, X)
  -- Enlarge the price to accommodate both base point and direction.
  -- On the frozen cell we can use arbitrarily large gap as well.
  let q := max p (max ‖z‖ ‖x‖)
  have qle : q ≤ Real.exp q := by tiny_linarith only [Real.add_one_le_exp q]
  have hq : p ≤ q := le_max_left ..
  obtain ⟨hz, hx⟩ := max_le_iff.mp ((le_max_right ..).trans qle)
  have qnn := h.nn.trans hq
  have e := ((h.toGood.mono hq).frozen_good
    (show 0 < 100 * q + 1 by tiny_linarith only [qnn])).estimates (lt_add_one _)
  apply of_quadratic (100 * q) (lin_smul h _ _) hx
  intro y r hr hv
  -- Quadratic error in the ordinary (ungraded) norm from RD.Estimates.
  have := e.still_err hr rfl (in_rd hz) (in_rd hv)
  rw [show LayerSplice.frozen c.frozen = LayerSplice.frozen c from rfl,
    show LayerSplice.lin c.frozen = LayerSplice.lin c from rfl] at this
  exact out_rd this

end

/-! ## Graded estimates by analytic interpolation -/

structure Bound (s : LayerSplice.Stock A) (c : Cell A) (p g : ℝ) : Prop extends CellLaw s c p g where
  ok : (Stock.OK s)
  large : tax p < g

namespace Bound

theorem bill (b : Bound s c p g) : LayerSplice.Est.Bill s c (Gauge.norm A) p g :=
  b.toCellLaw.bill b.ok b.large

theorem le (b : Bound s c p g) : 100 * p ≤ tax p := by
  unfold tax
  tiny_linarith only [b.nn]

variable [CompleteSpace A] (b : Bound s c p g)
open Filter Topology
include b

local instance {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X] :
    IsUltrametricDist (Mat3 X) :=
  inferInstanceAs (IsUltrametricDist (Vec (Vec X)))

local instance : CompleteSpace (Mat3 A) :=
  inferInstanceAs (CompleteSpace (Vec (Vec A)))

theorem result_mark {m : Mark A} {x} (h : m.CellOK c) (hx : m.ins.ok x)
    (hp : ∀ z : 𝓡, ‖z‖ < 1 → s.ins.B (x z) p) :
    m.outs.ok (fun z => LayerSplice.result c (x z)) :=
  h.outputs b.toLaws hx (fun z hz => b.bill.converges (hp z hz).2.2.2.1)

theorem rig : RigOn (LayerSplice.result c) {x | s.ins.B x p} :=
  fun _ hx hp => Mark.ana.outs.mp (b.result_mark b.toCellLaw.analytic (Mark.ana.ins.mpr hx) hp)

omit [CompleteSpace A] in
theorem frig : RigOn (LayerSplice.frozen c) {x | s.ins.B x p} :=
  fun _ hx _ => Mark.ana.outs.mp (b.toCellLaw.analytic.ice b.toLaws (Mark.ana.ins.mpr hx))

-- Marks for the linearization from its realization by limits.
theorem lin_mark {m : Mark A} {F v x}
    (h : m.CellOK c) (hF : m.defo.ok F) (hv : m.vec.ok v) (hx : m.ins.ok x) :
    m.outs.ok (fun z => LayerSplice.lin c (F z) (v z) (x z)) := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[≠] (0 : 𝓡))
  have l := h.toLaws
  have h0 : m.ins.ok (fun z => (F z, 0, 0, v z, 0)) := ⟨hF, l.mat.zero, l.vec.zero, hv, l.zero⟩
  refine l.outs.limit (fun n => l.outs.smul (u n)⁻¹ (l.outs.sub
    (h.ice b.toLaws (l.ins.add h0 (l.ins.smul (u n) hx))) (h.ice b.toLaws h0))) fun z _ => ?_
  exact (line_deriv b.toCellLaw (F z) 0 (v z, 0) (x z)).tendsto_slope_zero.comp hu

theorem lin_cost {F v} (hF : s.F.B F p) (hv : s.v.B v p) :
    s.ins.Cost (s.outs c) (LayerSplice.lin c F v) (tax p) := by
  have h0 : s.ins.B (F, 0, 0, v, 0) p := ⟨hF, s.S.zero, s.m.zero, hv, Gauge.zero _⟩
  intro x r hx
  have h := (b.ok.pay_outs b.toCellLaw).line b.ok.pay_ins b.frig b.bill.frozen_bound h0 hx
  rw [(line_deriv b.toCellLaw ..).lineDeriv] at h
  exact h.mono (by tiny_linarith only [b.le, b.nn])

theorem strict {F m X x y k d}
    (ha : s.ins.B (F, 0, m, X) p) (hk : 0 ≤ k) (hg : k ≤ g)
    (hx : s.ins.B (x - (F, 0, m, X)) (-k)) (hy : s.ins.B (y - (F, 0, m, X)) (-k))
    (hd : s.ins.B (x - y) d) :
    (s.outs c).B (LayerSplice.result c x - LayerSplice.result c y -
      LayerSplice.lin c F X.1 (x - y)) (d + tax p - k) := by
  have hkp : -k ≤ p := (neg_nonpos.mpr hk).trans b.nn
  have pay := b.ok.pay_outs b.toCellLaw
  -- Strict linearization of frozen + Lipschitz bound on freezing error.
  have f := pay.strict b.ok.pay_ins b.frig b.bill.frozen_bound ha hkp hx hy hd
  rw [(line_deriv b.toCellLaw ..).lineDeriv] at f
  have e := pay.lip b.ok.pay_ins (b.rig.sub b.frig) b.bill.error
    ((hx.mono hkp).of_sub ha) ((hy.mono hkp).of_sub ha) hd
  rw [sub_sub_sub_comm] at e
  exact (e.mono (by tiny_linarith only [b.le, b.nn, hg])).trans
    (f.mono (by tiny_linarith only [b.le, b.nn]))

theorem est : CellEst s c p g where
  result_bound _ h := (b.bill.result_bound _ h).mono b.le
  freeze _ h := (b.bill.error _ h).mono (by tiny_linarith only [b.le])
  lin_add := LayerSplice.lin_add _
  lin_smul := Est.lin_smul b.toCellLaw
  lin_cost _ _ := b.lin_cost
  strict _ _ _ _ _ _ _ := b.strict
  lin_mark h := b.lin_mark h
  child_change _ _ h k := (b.bill.child_change h k).mono b.le
  displ _ _ h k := (b.bill.displ h k).mono b.le
  displ_lip F v G w r hF hv hG hw hf hx := by
    have hr : RigOn (Function.uncurry c.displ) {x | (s.F.prod s.v).B x p} :=
      fun _ h hp => Mark.ana.disp.mp (b.toCellLaw.analytic.displ
        (fun z hz => b.bill.converges (hp z hz).2) b.toLaws
        (Mark.ana.defo.mpr h.fst) (Mark.ana.vec.mpr h.snd))
    exact (b.ok.pay_disp.lip (b.ok.pay_F.prod b.ok.pay_v) hr
      (fun _ h => b.bill.displ h.1 h.2)
      (a := (F, v)) ⟨hF, hv⟩ (b := (G, w)) ⟨hG, hw⟩ (t := r) ⟨hf, hx⟩).mono
      (by tiny_linarith only [b.le, b.nn])
  push _ _ _ hv _ _ hx := (b.bill.push hv hx).mono (by unfold tax; tiny_linarith only [b.nn])
  push_mark h hv hf hp := h.push (fun z hz => b.bill.converges (hp z hz)) hv hf
  result_mark h := b.result_mark h
  frozen_mark h hx := h.ice b.toLaws hx
  displ_mark h hF hv hp := h.displ (fun z hz => b.bill.converges (hp z hz)) b.toLaws hF hv

end Est.Bound

public theorem cellTheory : CellTheory where
  est h k e := Est.Bound.est ⟨k, h, e⟩

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
