module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.CostLaw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Grid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Profile
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Scalar inversion

From the geometric one-segment comparison and statistics of the cost sequence,
deduce the laws for the records. Both records, plotted with the same axes

* `x`: log curvature scale, i.e. peak or log Y
* `z`: log cost scale, i.e. d or log(1/Δ),

run along the same grid `(a*n, B n)` up to bounded errors. They traverse all its
large indices. We use this both for cluster sets and to propagate the shared ASIP.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

open Filter Asymptotics Real MeasureTheory
open scoped Topology
noncomputable section

variable {a c γ τ : ℝ} {B : ℕ → ℝ} {x z f peak : ℝ → ℝ}

variable {n : ℝ → ℕ}
/-! ### ASIP: moving the Brownian argument

Both horizontal and vertical coordinates are axes, with drift (`a` or `c`)
and noise coefficient (0 or τ). To parameterize by an axis, use that axis divided
by its drift as a proxy for the index as far as Brownian fluctuations are concerned.
-/

variable {w : WPath} {α : Type} {l : Filter α} {m y : α → ℝ}

private structure Axis (c τ : ℝ) (w : WPath) (l : Filter α) (m y : α → ℝ) : Prop where
  top : Tendsto m l atTop
  good : PathGood w
  err : (fun i => y i - (c * m i + τ * w.val (m i))) =o[l] (fun i => √(m i))

private lemma pow_little {u v : ℝ} (h : u < v) (top : Tendsto m l atTop) :
    (fun i => m i ^ u) =o[l] (fun i => m i ^ v) := by
  have pos := top.eventually (eventually_gt_atTop 0)
  have t := tendsto_rpow_neg_atTop (sub_pos.mpr h)
  rw [neg_sub] at t
  refine (isLittleO_iff_tendsto' ?_).mpr
    ((t.comp top).congr' (pos.mono fun _ h => rpow_sub h _ _))
  exact pos.mono fun _ h e => False.elim ((rpow_pos_of_pos h v).ne' e)

private lemma of_bound (h : ∀ᶠ i in l, |y i| ≤ m i) : y =O[l] m :=
  IsBigO.of_bound 1 (h.mono fun _ hy => by rw [one_mul]; exact hy.trans (le_abs_self _))

private lemma Axis.growth (h : Axis c τ w l m y) :
    (fun i => y i - c * m i) =o[l] (fun i => m i ^ (0.9 : ℝ)) := by
  have bound := h.top.eventually h.good.growth
  have noise := (of_bound bound).trans_isLittleO
    (pow_little (u := 0.52) (v := 0.9) (by norm_num) h.top)
  have err := h.err.trans (by
    simp only [sqrt_eq_rpow]
    exact pow_little (v := 0.9) (by norm_num) h.top)
  refine (err.add (noise.const_mul_left τ)).congr_left fun i => ?_
  rw [← sub_sub, sub_add_cancel]

private lemma Axis.drift (h : Axis c τ w l m y) :
    Tendsto (fun i => y i / m i) l (𝓝 c) := by
  have slow := pow_little (u := 0.9) (v := 1) (by norm_num) h.top
  simp only [rpow_one] at slow
  have t := (h.growth.trans slow).tendsto_div_nhds_zero
  have s := t.add_const c
  rw [zero_add] at s
  refine s.congr' ((h.top.eventually (eventually_gt_atTop 0)).mono fun _ hi => ?_)
  rw [sub_div, mul_div_cancel_right₀ _ hi.ne', sub_add_cancel]

private lemma Axis.sqrt_cmp (h : Axis c τ w l m y) (p : 0 < c) :
    (fun i => √(m i)) =O[l] (fun i => √(y i)) := by
  have pos : ∀ᶠ i in l, 0 < y i := ((h.drift.eventually_const_lt p).and
    (h.top.eventually (eventually_gt_atTop 0))).mono fun _ hy =>
      (div_pos_iff_of_pos_right hy.2).mp hy.1
  have hd := h.drift.inv₀ p.ne'
  simp only [inv_div] at hd
  have cmp := isBigO_of_div_tendsto_nhds (pos.mono fun _ hy e => (hy.ne' e).elim) _ hd
  exact cmp.sqrt (pos.mono fun _ h => h.le)

private lemma Axis.shift (h : Axis c τ w l m y) (p : 0 < c) :
    (fun i => w.val (y i / c) - w.val (m i)) =o[l] (fun i => √(m i)) := by
  have slow := pow_little (u := 0.47) (v := 1/2) (by norm_num) h.top
  simp only [sqrt_eq_rpow]
  refine IsBigO.trans_isLittleO (of_bound ?_) slow
  filter_upwards [h.growth.def p, h.top.eventually (eventually_ge_atTop 0),
    h.top.eventually h.good.modulus] with i hi hpos k
  refine k _ ?_
  rw [norm_of_nonneg (rpow_nonneg hpos _)] at hi
  rw [div_sub' p.ne', abs_div, abs_of_pos p]
  exact (div_le_iff₀' p).mpr hi

-- Noise with the Brownian argument moved; this same calculation serves both directions.

private lemma Axis.invert {v : α → ℝ} {d ν : ℝ}
    (h : Axis c τ w l m y) (k : Axis d ν w l m v) (p : 0 < c) :
    (fun i => v i - ((d/c)*y i + (ν - (d/c)*τ)*w.val (y i / c))) =o[l] (fun i => √(y i)) := by
  have b := k.err.sub (h.err.const_mul_left (d/c))
  have s := (h.shift p).const_mul_left (ν - (d/c)*τ)
  refine ((b.sub s).trans_isBigO (h.sqrt_cmp p)).congr_left fun i => ?_
  linear_combination m i * (div_mul_cancel₀ d p.ne')

private lemma Grid.axes (g : Grid a B x z n)
    (h : Axis c τ w atTop Nat.cast B) :
    Axis a 0 w atTop (fun t => n t) x ∧ Axis c τ w atTop (fun t => n t) z := by
  have hn : Tendsto n atTop atTop := g.visits.le
  have top := h.top.comp hn
  have small := one_little (tendsto_sqrt_atTop.comp top)
  refine ⟨⟨top, h.good, ?_⟩, top, h.good,
    (g.second.trans_isLittleO small).triangle (h.err.comp_tendsto hn)⟩
  simp only [zero_mul, add_zero]
  exact g.first.trans_isLittleO small

private lemma PeakScale.tracks (h : PeakScale a B peak) (s : PositiveSteps B)
     (p : 0 < a) (q : 0 < c)
    (k : Axis c τ w atTop Nat.cast B) :
    Tracks (a/c) ((a/c)*(τ/√c)) a B peak (w.scale (-(√c)⁻¹)) := by
  have scale t : (τ/√c) * (w.scale (-(√c)⁻¹)).val t = -(τ * w.val (t/c)) := by
    rw [WPath.scale_val, neg_sq, inv_pow, sq_sqrt q.le, mul_comm c⁻¹, ← div_eq_mul_inv,
      div_neg, div_inv_eq_mul, mul_comm _ (√c), mul_neg, ← mul_assoc,
      div_mul_cancel₀ _ (sqrt_pos.mpr q).ne']
  constructor
  · obtain ⟨_, g⟩ := h.grid s
    obtain ⟨X, Z⟩ := g.axes k
    refine (Z.invert X q).tendsto_div_nhds_zero.congr fun d => ?_
    simp only [id, mul_assoc, scale, zero_sub, neg_mul, mul_neg]
  · intro f hf
    obtain ⟨_, g⟩ := hf.grid p
    obtain ⟨X, Z⟩ := g.axes k
    refine ((X.invert Z p).comp_tendsto tendsto_exp_atTop).tendsto_div_nhds_zero.congr fun x => ?_
    simp only [Function.comp_apply, log_exp, span, mul_zero, sub_zero]
    rw [mul_div_cancel_left₀ _ (div_pos p q).ne', scale, sub_neg_eq_add, div_div,
      div_mul_cancel₀ _ q.ne', div_eq_mul_inv x (a/c), inv_div, mul_comm x]

/-! ### Putting the laws together -/

variable {D : Set Plane}

private lemma axis_of (good : PathGood w)
    (err : Tendsto (fun n : ℕ => (B n - (c * n + τ * w.val n)) / √n)
      atTop (𝓝 0)) : Axis c τ w atTop Nat.cast B := by
  refine ⟨tendsto_natCast_atTop_atTop, good, (isLittleO_iff_tendsto' ?_).mpr err⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn e
  exact ((sqrt_pos.mpr hn).ne' e).elim

private lemma avg_pos (s : PositiveSteps B) {v : ℝ} (hv : v ∈ acc (avg B)) : 0 < v := by
  obtain ⟨c, hp, _, bd⟩ := s.avg_bounds
  obtain ⟨U, hU, uv⟩ := mapClusterPt_iff_ultrafilter.mp hv
  exact hp.trans_le (ge_of_tendsto uv ((bd.mono fun _ h => h.1).filter_mono hU))

private lemma acc_image (s : PositiveSteps B) :
    acc (slopeRatio a B) = (a / ·) '' acc (avg B) := by
  ext x; constructor
  · intro h
    obtain ⟨U, hU, ux⟩ := mapClusterPt_iff_ultrafilter.mp h
    obtain ⟨c, _, C, bd⟩ := s.avg_bounds
    obtain ⟨v, -, hv⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (avg B))
      (le_principal_iff.mpr (bd.filter_mono hU))
    have vs : v ∈ acc (avg B) := mapClusterPt_iff_ultrafilter.mpr ⟨U, hU, hv⟩
    exact ⟨v, vs, tendsto_nhds_unique (tendsto_const_nhds.div hv (avg_pos s vs).ne') ux⟩
  · rintro ⟨v, vs, rfl⟩
    obtain ⟨U, hU, uv⟩ := mapClusterPt_iff_ultrafilter.mp vs
    exact mapClusterPt_iff_ultrafilter.mpr ⟨U, hU, tendsto_const_nhds.div uv (avg_pos s vs).ne'⟩

private lemma PeakScale.ratios (h : PeakScale a B peak) (s : PositiveSteps B) (ha : 0 < a) :
    Ratios a B (fun d => peak d / d) :=
  let ⟨_, g⟩ := h.grid s
  g.ratios s ha

public lemma PeakScale.segment (h : PeakScale a B peak) (s : PositiveSteps B) (ha : 0 < a)
    (hγ : 0 < γ) : OnSegment γ a B peak := by
  have pr := h.ratios s ha
  have cr {Δ} (d : ClockScale a B Δ) : Ratios a B (exponent Δ) :=
    let ⟨_, g⟩ := d.grid ha
    g.ratios s ha
  exact {
    emitter _ e := e.law hγ
    peak_bounds := pr.bounds
    peak_acc := (Set.ext pr.cluster).trans (acc_image s)
    clock_bounds _ d := (cr d).bounds
    same_limits _ d := (Set.ext (cr d).cluster).trans (Set.ext pr.cluster).symm
  }

public theorem inversion [WienerAPI] {P : Profile} {B : Plane → ℕ → ℝ} {peak : Plane → ℝ → ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (hτ : 0 < τ) (ho : IsOpen D) (hn : D.Nonempty)
    (cost : CostLaw c τ P D B)
    (steps : ∀ y ∈ D, PositiveSteps (B y))
    (scale : ∀ y ∈ D, PeakScale a (B y) (peak y)) :
    OnDisk ⟨γ, a/c, (a/c)*(τ/√c), P.reciprocal a⟩ D a B peak := by
  have h := cost.good
  have hl : 0 < P.lo := by
    obtain ⟨y, hy, ey⟩ := cost.spectrum.realize ho hn
      (P.allowed_singleton (show P.lo ∈ P.band from ⟨le_rfl, h.lt.le⟩))
    exact avg_pos (steps y hy) (ey.symm ▸ Set.mem_singleton _)
  have hc := hl.trans h.center_mem.1
  have hu := hl.trans h.lt
  have hr := div_pos ha hc
  have hs := sqrt_pos.mpr hc
  have seg y hy := (scale y hy).segment (steps y hy) ha hγ
  have sp := cost.spectrum.reciprocal ha hl hu (fun y hy => (seg y hy).peak_acc)
  have hg := h.reciprocal ha hl
  refine ⟨div_pos ha hu, hg, mul_pos hr (div_pos hτ hs), ?_, sp, ?_, ?_⟩
  · have : NeZero (volume.restrict D) :=
      ⟨mt Measure.restrict_eq_zero.mp (ho.measure_pos volume hn).ne'⟩
    have mem := ae_restrict_mem (μ := volume) ho.measurableSet
    have drift : ∀ᵐ y ∂(volume.restrict D), Tendsto (avg (B y)) atTop (𝓝 c) := by
      rw [← ae_toFinite]
      refine WienerAPI.consequence (cost.asip _ inferInstance (by rwa [ae_toFinite])
        ((toFinite_absolutelyContinuous _).trans (Measure.restrict_le_self.absolutelyContinuous)))
        (fun _ _ good err => (axis_of good err).drift)
    rw [← ae_restrict_iff' ho.measurableSet]
    filter_upwards [mem, drift] with y hy hd
    have r := (scale y hy).ratios (steps y hy) ha
    exact (r.bounds.tendsto_iff _).mp ((r.limits _).mpr (tendsto_const_nhds.div hd hc.ne'))
  · exact sp.exceptional hg ho hn (fun _ _ hv => hv.not_subsingleton)
  · intro μ prob inside ac
    refine (cost.asip μ prob inside ac).rescale (-(√c)⁻¹)
      (neg_ne_zero.mpr (inv_ne_zero hs.ne')) ?_
    exact inside.mono fun y hy _ good err =>
      (scale y hy).tracks (steps y hy) ha hc (axis_of good err)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
