module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Rigging
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory
public import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Common consequences of the layout margins

Time and depth; warmth in labels and physical masks;
the reference (storage) velocity.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration

open Set Filter VortexLayer
open scoped ContDiff Topology FastVector

namespace Rigging.OK

variable {d : Rigging} (h : d.OK)
include h

lemma rg : release ≤ d.g :=
  h.timing.timeline.1.trans (h.timing.timeline.2.1.trans h.timing.timeline.2.2.1)

lemma gb_lt : d.g < d.b :=
  sub_pos.mp ((show 0 < d.p.geo⁻¹ by payfund []).trans_le h.timing.early)

lemma gb : d.g ≤ d.b := h.gb_lt.le
lemma b_s : d.b ≤ d.s := h.timing.timeline.2.2.2.2
lemma sf : d.s ≤ d.f := h.plan.timeline.2.2.1
lemma rb : release ≤ d.b := h.rg.trans h.gb
lemma gs : d.g ≤ d.s := h.gb.trans h.b_s
lemma bf : d.b ≤ d.f := h.b_s.trans h.sf
lemma rs : release ≤ d.s := h.rb.trans h.b_s
lemma gf : d.g ≤ d.f := h.gb.trans h.bf
lemma rf : release ≤ d.f := h.rs.trans h.sf

lemma length_lower : d.p.tierBudget 81000 ≤ d.L := by
  have := h.aperture.length
  rw [h.aperture.support] at this
  change 100 * d.p.tierBudget 81000 ≤ d.L at this
  payfund [this]

lemma clock : Clocked d.R d.p.geo (Icc release d.f) := h.chartT.clock

lemma one (t : ℝ) (ht : t ∈ Icc release d.f) : 1 ≤ d.R t := h.clock.one t ht

lemma anti : AntitoneOn d.R (Icc d.g d.f) := h.plan.anti

lemma nonpos {t : ℝ} (ht : t ∈ Icc d.g d.f) : deriv d.R t ≤ 0 := by
  have hderiv := (h.clock.smooth.differentiable (by simp) t).hasDerivAt
  rw [← hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (h.gb_lt.trans_le h.bf) t ht)]
  exact h.anti.derivWithin_nonpos

lemma r_at_g :
    d.p.Rg / d.p.geo ≤ d.R d.g ∧ d.R d.g ≤ d.p.geo * d.p.Rg := by
  have hw : Within d.p.geom (d.R d.g) d.p.Rg := h.plan.at_g
  constructor <;> payfund [hw.1, hw.2]

lemma r_at_b :
    d.p.Rb / d.p.geo ≤ d.R d.b ∧ d.R d.b ≤ d.p.geo * d.p.Rb := by
  have hw := h.timing.b_depth
  constructor <;> payfund [hw.1, hw.2]

lemma r_at_s :
    d.p.Rs / d.p.geo ≤ d.R d.s ∧ d.R d.s ≤ d.p.geo * d.p.Rs := by
  have hw : Within d.p.geom (d.R d.s) d.p.Rs := h.plan.at_s
  constructor <;> payfund [hw.1, hw.2]

lemma r_at_f :
    d.p.Rf / d.p.geo ≤ d.R d.f ∧ d.R d.f ≤ d.p.geo * d.p.Rf := by
  have hw : Within d.p.geom (d.R d.f) d.p.Rf := h.plan.at_f
  constructor <;> payfund [hw.1, hw.2]

lemma r_fast {t : ℝ} (ht : t ∈ Icc release d.g) :
    d.p.Rg / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.geo * d.Sc := by
  obtain ⟨lo, hi⟩ := h.timing.fast_depth _ ht
  exact ⟨by payfund [lo], hi⟩

private lemma seg {t a b A B : ℝ} (ha : d.g ≤ a) (hb : b ≤ d.f)
    (wa : d.R a ≤ A) (wb : B ≤ d.R b) (ht : t ∈ Icc a b) :
    B ≤ d.R t ∧ d.R t ≤ A :=
  have ab := ht.1.trans ht.2
  have ht' : t ∈ Icc d.g d.f := ⟨ha.trans ht.1, ht.2.trans hb⟩
  ⟨wb.trans (h.anti ht' ⟨ha.trans ab, hb⟩ ht.2),
    (h.anti ⟨ha, ab.trans hb⟩ ht' ht.1).trans wa⟩

lemma r_slow {t : ℝ} (ht : t ∈ Icc d.g d.f) :
    d.p.Rf / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.geo * d.p.Rg :=
  h.seg le_rfl le_rfl h.r_at_g.2 h.r_at_f.1 ht

lemma r_early {t : ℝ} (ht : t ∈ Icc d.g d.b) :
    d.p.Rb / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.geo * d.p.Rg :=
  h.seg le_rfl h.bf h.r_at_g.2 h.r_at_b.1 ht

lemma r_late {t : ℝ} (ht : t ∈ Icc d.b d.f) :
    d.p.Rf / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.geo * d.p.Rb :=
  h.seg h.gb le_rfl h.r_at_b.2 h.r_at_f.1 ht

lemma r_freeze {t : ℝ} (ht : t ∈ Icc d.b d.s) :
    d.p.Rs / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.geo * d.p.Rb :=
  h.seg h.gb h.sf h.r_at_b.2 h.r_at_s.1 ht

lemma r_deep {t : ℝ} (ht : t ∈ d.plan.deep) :
    d.p.Rf / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.geo * d.p.Rs :=
  h.seg h.gs le_rfl h.r_at_s.2 h.r_at_f.1 ht

lemma T_r :
    (d.p.κ ^ (0.5:ℝ)) / d.p.keel ≤ d.n.T.r ∧
    d.n.T.r ≤ d.p.keel * (d.p.κ ^ (0.5:ℝ)) := by
  have hw : Within d.p.keel d.n.T.r (d.p.κ ^ (0.5:ℝ)) := h.needle.split
  constructor <;> payfund [hw.1, hw.2]

lemma U_r :
    d.p.Rs / d.p.keel ≤ d.n.U.r ∧ d.n.U.r ≤ d.p.keel * d.p.Rs := by
  have hw : Within d.p.keel d.n.U.r d.p.Rs := h.needle.begin_depth
  constructor <;> payfund [hw.1, hw.2]

lemma pitch :
    d.p.h₀ / d.p.tierBudget 30500 ≤ d.h ∧ d.h ≤ d.p.tierBudget 30500 * d.p.h₀ := by
  constructor <;> payfund [h.port.cell.1, h.port.cell.2]

lemma q :
    d.p.q₀ / d.p.geo ≤ d.q ∧ d.q ≤ d.p.geo * d.p.q₀ := by
  constructor <;> payfund [h.timing.q.1, h.timing.q.2]

end Rigging.OK

namespace Rigging.Deck

variable {d : Rigging} {b : Flat} {c : Chart} {I : Set ℝ} (hc : d.Deck b c I)
include hc

/-- Flat-cost movement in labels. -/
lemma hot_modulus (x y : R3) :
    |b.hot y - b.hot x| ≤ d.p.geo^2 *
      (‖hor (y-x)‖ / b.r + b.r^2 * |y 2 - x 2|) := by
  let m := zoom b.r b.per
  let f (z : R3) := b.hot (x + m z)
  let w := put (b.r⁻¹ • hor (y-x)) (b.r^2 * (y 2 - x 2))
  have hr : 0 < b.r := zero_lt_one.trans_le hc.one
  have hj : JetBoundOn 1 2 d.p.geo⁻¹ f univ d.p.geo := fun z _ => by
    simpa only [div_self hr.ne', mul_one] using! hc.hot_jet 1 b.r le_rfl x z
  have hmw : m w = y - x := by
    dsimp only [m, w]
    rw [zoom_apply, hor_put, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      put_2, Flat.per, inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]
    exact put_hor (y-x)
  have lip := hj.norm_sub_le (by payfund []) le_rfl convex_univ (mem_univ w) (mem_univ 0)
  dsimp only [f] at lip
  rw [hmw, add_sub_cancel, map_zero, add_zero, Real.norm_eq_abs, div_inv_eq_mul,
    ← sq, sub_zero] at lip
  refine lip.trans (mul_le_mul_of_nonneg_left ((norm_put_le _ _).trans ?_) (sq_nonneg _))
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, abs_mul, abs_of_nonneg (sq_nonneg _),
    inv_mul_eq_div]

end Rigging.Deck

/-! ## Fire masks -/

namespace Rigging.Deck

variable {d : Rigging} {b : Flat} {c : Chart} {I : Set ℝ} (h : d.Deck b c I)
variable {t : ℝ} {x y : R3}

include h

lemma fire_per (ht : t ∈ I) :
    IsPer d.L (c.push d.L t b.hot) :=
  h.fits.per_push ht h.hot_per.descends

lemma fire_eq (ht : t ∈ I) (hy : c.LabelAt d.L t y x) :
    c.push d.L t b.hot y = b.hot x :=
  h.fits.push_labelAt ht h.hot_per.descends hy

lemma fire_F (ht : t ∈ I) (hx : x ∈ c.dom) :
    c.push d.L t b.hot (c.F t x) = b.hot x :=
  h.fits.push_F ht h.hot_per.descends hx

lemma fire_range (t : ℝ) (y : R3) :
    c.push d.L t b.hot y ∈ Icc (0:ℝ) 1 := by
  unfold Chart.push
  split
  · exact h.hot_range _
  · exact ⟨le_rfl, zero_le_one⟩

omit h in
lemma fire_label (_deck : d.Deck b c I) (hy : 0 < c.push d.L t b.hot y) :
    ∃ x, c.LabelAt d.L t y x := by
  by_contra H
  simp [Chart.push, H] at hy

lemma fire_jet (ht : t ∈ I) (k : ℕ) :
    JetBoundOn k 2 ((d.p.tierBudget 112000)⁻¹ * (b.r / c.R t))
      (c.push d.L t b.hot) univ d.p.geo := by
  intro y _
  by_cases H : y ∈ c.inside d.L t (tsupport b.hot)
  · obtain ⟨x, _, hx⟩ := H
    refine (h.fits.jet_push h.chart ht h.hot_per.descends hx le_rfl ?_ ?_
      (h.axes_jet k t ht x)).shrink ?_
    all_goals payfund [h.depth t ht, h.one, h.clock.one t ht]
  · have hs : c.Supported (tsupport b.hot) b.hot :=
      fun _ _ he => image_eq_zero_of_notMem_tsupport he
    exact (JetBoundAt.zero.weaken (by payfund [])).congr
      (h.fits.push_outside_space h.interior hs ht H)

lemma fire_grad (ht : t ∈ I) (y : R3) :
    ‖fderiv ℝ (c.push d.L t b.hot) y‖ ≤ d.p.tierBudget 112100 * c.R t / b.r := by
  refine ((h.fire_jet ht 1 y trivial).fderiv_le ?_ le_rfl).trans ?_
  all_goals payfund [h.one, h.clock.one t ht]

lemma fire_lipschitz (ht : t ∈ I) (x y : R3) :
    |c.push d.L t b.hot x - c.push d.L t b.hot y| ≤
      d.p.tierBudget 112100 * c.R t / b.r * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h.fire_jet ht 1 z trivial).smooth.differentiableAt (by norm_num))
    (fun z _ => h.fire_grad ht z) trivial trivial

lemma fire_cut_zero (ht : t ∈ I) {v u : ℝ} (hx : v * c.push d.L t b.hot x < u) :
    (fun y => Real.smoothTransition (v * c.push d.L t b.hot y - u)) =ᶠ[𝓝 x] 0 := by
  have hc := (h.fire_jet ht 0 x trivial).smooth.continuousAt.const_mul v
  exact (hc.eventually (gt_mem_nhds hx)).mono fun _ hy =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)

lemma fire_cut_one (ht : t ∈ I) {v u : ℝ} (hx : u + 1 < v * c.push d.L t b.hot x) :
    (fun y => Real.smoothTransition (v * c.push d.L t b.hot y - u)) =ᶠ[𝓝 x] 1 := by
  have hc := (h.fire_jet ht 0 x trivial).smooth.continuousAt.const_mul v
  exact (hc.eventually (lt_mem_nhds hx)).mono fun _ hy =>
    Real.smoothTransition.one_of_one_le ((le_sub_iff_add_le').mpr hy.le)

lemma fire_cut_jet (ht : t ∈ I) (k : ℕ) {v u : ℝ} (hv : |v| ≤ d.p.tierBudget 0)
    (hu : |u| ≤ d.p.tierBudget 0) :
    JetBoundOn k 2 ((d.p.tierBudget 113000)⁻¹ * (b.r / c.R t))
      (fun x => Real.smoothTransition (v * c.push d.L t b.hot x - u)) univ 36 := by
  intro x _
  have hf := ((JetBoundAt.const v).mul (h.fire_jet ht k x trivial)).sub (JetBoundAt.const u)
  let a := (d.p.tierBudget 112500)⁻¹
  have ha : 0 ≤ a := by payfund []
  refine ((jetAt_smoothTransition _).comp' hf.smooth
    (((jetSeminorm_shrink ha (by payfund [])).trans (mul_le_mul_of_nonneg_left hf.hle ha)).trans
      (by payfund [hv, hu]))).shrink ?_
  payfund [h.one, h.clock.one t ht]

end Rigging.Deck

/-! ## Velocity -/

open Metric

lemma Needle.jet_per (n : Needle) (hl : 0 < n.L) (hw : n.booth.W < n.L / 2)
    (k : ℕ) (t : ℝ) {a b F} (hf : n.Event a b F) :
    JetBoundOn k 2 n.booth.P⁻¹ (periodize n.L (F.velocity t)) univ n.booth.P := by
  obtain ⟨_, hpay⟩ := hf.paid
  refine JetBoundOn.periodize hl hw
    (fun x hx => by_contra fun h0 => hx (hpay.field.supp t x h0)) fun x _ => ?_
  exact (hpay.field.jet k (t, x)).slice_right

namespace Rigging.OK

variable {d : Rigging} (h : d.OK)
include h

lemma length_pos : 0 < d.L := by payfund [h.length_lower]

lemma fits : d.n.booth.W < d.L / 2 := by
  linarith [h.aperture.length, h.aperture.supp]

lemma div_H (t) : coordDivergence (d.H t) = 0 := by
  rw [← h.coarse.velocity]
  exact Motion.coordDivergence_velocity ..

lemma cx_H (I : Set ℝ) : CxPer ∞ d.L d.H I := by
  rw [← h.coarse.velocity]
  exact ⟨cxOn_of_contDiff d.globe.smooth_velocity, fun t _ => h.coarse.per.velocity t⟩

lemma early_H (t) (ht : t ≤ release) :
    d.H t = (d.pur.per d.L).velocity t := by
  have supp : d.pur.SupportedIn (closedBall 0 d.n.booth.W) := h.purification.supp
  rw [H, tot, pre, h.needle.event.velocity_left _ (ht.trans h.rs), h.sail.velocity_left _ ht,
    supp.velocity_per h.length_pos h.fits]

lemma jet_H (k) (t) :
    JetBoundOn k 2 (d.p.tierBudget 100000)⁻¹ (d.H t) univ (d.p.tierBudget 100000) := by
  have key := @Needle.jet_per d.n h.length_pos h.fits k t
  rw [← h.aperture.cost, H, tot]
  rcases le_total t d.s with ht | ht
  · rw [h.needle.event.velocity_left _ ht]; exact key h.relates.event
  · rw [h.relates.event.velocity_right _ ht]; exact key h.needle.event

end Rigging.OK
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
