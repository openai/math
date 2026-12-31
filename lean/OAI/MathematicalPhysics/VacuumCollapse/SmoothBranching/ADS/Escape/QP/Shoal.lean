module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP.Drilling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch.Light

/-!
# Actual-packet estimates: the exterior

ADS `yescape`. Envelope and pencil estimates for the physical exterior.

* Normalize the local representative to critical inputs (both exterior
  and core).
* Apply exterior profiles. Pay for L² noise and other small errors
  from a *single* time envelope. The interpolation lemmas convert
  spatial RMS to pointwise estimates -- for the field itself as well
  as polarization defects. In particular we never differentiate an
  L² agreement.
* Derive metric-gradient estimates from the defect estimates. Both
  orders of the probe enter.
* Assemble the exterior conclusions of `PacketAPI`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.VPrice.Fall

open Years Ultra Set Filter Action RM Micro MeasureTheory
open Gauge (L2)
open scoped Years.TimePrice
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Front.Epoch Null Null.Edge Leak.Rays

variable [Lab]

/-! ## Critical normalization -/

abbrev wake [UIdx] := allowance instant
abbrev drag [UIdx] := pitch * wake
abbrev pay [UIdx] := freq * wake

theorem freq_p : Ev (0 < freq) := .of_forall (P_pos _)
theorem wp : Ev (0 < wake) := .of_forall (allowance_pos _)
theorem pay_p : Ev (0 < pay) := by unfold pay; ugrow [wp, freq_p]
theorem drag_p : Ev (0 < drag) := by unfold drag; ugrow [pp, wp]

theorem drags : drag ≐ pay := by unfold drag pay; ugrow [clocks]

theorem pays : pay ≲[faint] N ^ (200 * Years.eta) := by
  unfold pay wake allowance
  price [Timing.daylight instant]

theorem drag_le : drag ≲[faint] Λ ^ (0.0001:ℝ) := by
  price [drags, pays, valid.floor, lp]

theorem cold (h : ¬Hot pan) : pay ≲[faint] N ^ (-9 * eps) := by
  unfold Hot at h
  unfold pay wake allowance
  price [h]

def current [UIdx] : RunField := wake⁻¹ • xr
def surge [UIdx] : RawField :=
  injectPair current + wake • tie (injectPair current) (injectPair current)

theorem wired [UIdx] : wire = wake • surge := by
  have e : xr = wake • current := (smul_inv_smul₀ (allowance_pos instant).ne' _).symm
  rw [wire, e, tied, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    LinearMap.smul_apply, surge, smul_add]

theorem light [Light] : Stellar pan current 1 := Light.simple xr_ok

theorem hot [Light] : Hot pan → Stellar pan current (N ^ (-eps)) := Light.hot xr_ok

theorem current_bw [Light] : Leak.Bw (N ^ 20) freq current := by
  obtain ⟨_, -, lo, bw⟩ := light.width
  exact bw.widen ⟨bw.axes.l_lo, bw.axes.l_hi, (Pf instant).bound, (Pc instant).1⟩ .rfl lo.bound

/-! ## Exterior window -/

def wnd [UIdx] : Window := ⟨hub, R, Λ⟩

/-- Exterior case. -/
class Shoal : Prop where
  outer : Ev (¬car.Core)

theorem high [Shoal] : N ^ (Bcore + 1) ≲[faint] Λ :=
  .of_le (by price []) (Shoal.outer.mono fun g => (not_le.mp g).le)

theorem rim [Shoal] : Ev (Edge hub R) := by
  rcases valid.annulus with h|h
  · exfalso
    have x := high
    unfold Bcore at x
    price [x, h, mf]
  · exact (valid.shape.and h).mono fun g => ⟨g.1.pos, g.1.le, g.2, g.1.width⟩

private theorem window [Shoal] : Null.Edge.Valid pan wnd where
  shape := rim
  halo := by
    change arc instant tick ≲ _
    price [marked, Ev.of_forall (arc_le instant tick), Ev.of_forall (arc_nonneg instant tick)]
  pos := lp
  big := by
    have x := high
    change _ ≲[faint] Λ
    unfold Bcore at *
    price [x]
  size := by
    change Λ ≐[faint] R * freq
    ugrow [clocks, lam]

private theorem profile [Light] [Shoal] : Ev (wnd.FitsProfile surge) :=
  RMSAPI.profile window light.toTested current_bw (by
    change wake ≲[faint] N / freq
    have x := pays
    unfold pay at x
    price [x])

abbrev swellA [UIdx] := (R / Λ) • toFn (projectConn surge)
abbrev swellV [UIdx] := wnd.field surge

private theorem knob : Ev (drag * (R / Λ) = wake ∧ drag * (R^2 / Λ) = R * wake) := by
  filter_upwards [lam, rp, pp] with i h a b
  unfold drag
  rw [h]
  constructor <;> field_simp

private theorem knobA : Ev (toFn (projectConn wire) = drag • swellA) :=
  knob.mono fun h => by
    rw [wired, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
      swellA, smul_smul, h.1]

private theorem knobV : Ev (R • toFn wire = drag • Function.uncurry swellV) :=
  knob.mono fun h => by
    rw [wired, LinearMap.map_smul_of_tower, smul_smul, ← h.2, mul_smul]
    rfl

/-! ## Connection estimate -/

abbrev beachVol [UIdx] := volESU.restrict beach

theorem beach_dv : Ev (beachVol ≤ dv) := by
  have h : Ev (beach ⊆ daySet) := by
    exact ev_forall.mpr fun _ => ev_imp.mpr fun hp => (beach_day hp).mono fun g => ⟨g, trivial⟩
  exact h.mono fun g => Measure.restrict_mono g le_rfl

private theorem zoneMeas [UIdx] : MeasurableSet wnd.zone :=
  measurableSet_le
    (continuous_cdist.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

private theorem zoneContains : Ev (∀ᵐ p ∂beachVol, p ∈ wnd.zone) := by
  filter_upwards [rp] with i h
  refine (ae_restrict_mem measurableSet_closedBall).mono fun p g =>
    (cdist_le_dist _ _).trans (g.trans ?_)
  change _ ≤ 0.0001 * R
  price [h]

private theorem memA : Ev (Per swellA ∧ MemLp swellA 2 cylVol) := by
  filter_upwards [knobA, drag_p, (litA 0).ball.fits] with i e h fits
  have w := CRep.to_fn fits
  rw [show swellA = drag⁻¹ • toFn (projectConn wire) from by rw [e, inv_smul_smul₀ h.ne']]
  exact ⟨fun p => by rw [Pi.smul_apply, Pi.smul_apply, w.per p], w.memLp.const_smul _⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem perA : Ev (Per (wnd.zone.indicator swellA)) := by
  filter_upwards [memA] with i g p
  have e : cdist (ESU.shift Period.len p) wnd.c = cdist p wnd.c := by
    rw [cdist_comm, per_cdist _ p, cdist_comm]
  simp only [indicator, Window.zone, mem_ofPred_eq, e, g.1 p]
  split_ifs <;> rfl

theorem damp [Light] [Shoal] : WetSand := by
  have a : swellA ≲g[faint, L2 (cylVol.restrict wnd.zone)] R^2 * Λ ^ (-0.9:ℝ) :=
    .lof_lpNorm (memA.mono fun g => g.2.restrict _)
      (.of_le (.of_forall lpNorm_nonneg) (profile.mono fun g => g.conn))
  have b := ((((a.lindicator (.of_forall zoneMeas)).lcell perA _).lmeasure dv_short
    ).lmeasure beach_dv).lcongr (zoneContains.mono fun g => g.mono fun _ h => indicator_of_mem h _)
  have c : toFn (projectConn wire) ≲g[faint, L2 beachVol] R^2 * Λ ^ (-0.85:ℝ) := by
    apply (b.lscale (s := drag) ?_).trans (by ugrow [drag_le, lp, lf])
    intro p
    refine (Budget.Bound.of_ev_eq <| knobA.mono fun g => congrArg (fun f => ‖f p‖) g).trans ?_
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ugrow []
  have e : (toFn (projectConn wire) - eA ∘ airA)
      ≲g[faint, L2 beachVol] R^2 * Λ ^ (-0.85:ℝ) := by
    obtain ⟨_, g, k⟩ := airA_price.lmeasure beach_dv
    exact ⟨_, g, by ugrow [k, fc, rc, lc, lp]⟩
  simpa only [WetSand, Pi.sub_apply, sub_sub_cancel] using c.lsub e

/-! ## L² housekeeping

Choosing a majorant with *no* exceptional points, even for
nonmeasurable data, and slicing.
-/

omit [Lab] in
theorem upgrade {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {r : ℝ} (h : L2 μ f r) :
    ∃ g : α → ℝ, (∀ x, ‖f x‖ ≤ g x) ∧ MemLp g 2 μ ∧ L2 μ g r := by
  obtain ⟨rp, w, iw, d, bill⟩ := h
  change ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ w x at d
  let g := fun x => max ‖f x‖ (√(w x))
  have z : (fun x => √(w x)) =ᵐ[μ] g :=
    d.mono fun _ k => (max_eq_right <| Real.le_sqrt_of_sq_le k).symm
  have m : AEStronglyMeasurable g μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable iw.aestronglyMeasurable).congr z
  have p : L2 μ g r := by
    refine ⟨rp, w, iw, ?_, bill⟩
    filter_upwards [z, d] with x e k
    change ‖g x‖ ^ 2 ≤ w x
    rw [← e, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ((sq_nonneg _).trans k)]
  exact ⟨g, fun x => le_max_left .., (Gauge.L2_mem m).mp ⟨_, p⟩, p⟩

omit [Lab] in
theorem slicing {α β E : Type} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (h : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  obtain ⟨_, -, e⟩ := (Gauge.ball.lof_lpNorm h).lslice
  filter_upwards [e, h.aestronglyMeasurable.prodMk_left] with x e m
  exact (Gauge.L2_mem m).mp ⟨_, e⟩

/-! ## Spatial estimates -/

private theorem day_mble [UIdx] : MeasurableSet day :=
  measurableSet_le (measurable_id.sub_const _).norm measurable_const

private theorem memV :
    Ev (∀ᵐ t, t ∈ day → MemLp (swellV t) 2 area3) := by
  filter_upwards [wire_motif.ball.fits, knobV, drag_p, dv_short] with i f e h g
  have w := CRep.to_fn f
  have m := (w.per.memLp_cell w.memLp _).mono_measure g
  have p : MemLp (Function.uncurry swellV) 2 ((volume.restrict day).prod area3) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    have k := (m.const_smul R).const_smul drag⁻¹
    rw [e, inv_smul_smul₀ h.ne'] at k
    exact k
  exact (ae_restrict_iff' day_mble).mp (slicing p)

def static [UIdx] (t : ℝ) (q : S3) := toFn wire (t, q) - eV (air (t, q))

theorem bands : ∃ e : Hy (ℝ → ℝ), (e ≺₀g[coarse, L2 volume] 1) ∧
    Ev (∀ᵐ t, t ∈ day → L2 area3 (static t) (e t)) := by
  have h := air_price
  simp only [dv, daySet, ← Measure.restrict_prod_eq_prod_univ] at h
  obtain ⟨e, a, g⟩ := h.lslice (.of_forall inferInstance) (.of_forall inferInstance)
  refine ⟨_, a.lindicator (.of_forall day_mble), g.mono fun k => ?_⟩
  filter_upwards [(ae_restrict_iff' day_mble).mp k] with t q ht
  rw [indicator_of_mem ht]; exact q ht

def noise : Hy (ℝ → ℝ) := bands.choose

theorem noise_cost : noise ≺₀g[coarse, L2 volume] 1 := bands.choose_spec.1

structure Post [UIdx] (p : ESU) (r : ℝ) : Prop where
  peak : wnd.rms p.2 (swellV p.1) ≤ Λ ^ (0.005:ℝ)
  off : (∀ a, ¬ wnd.Stripe a p) → wnd.rms p.2 (swellV p.1) ≤ r
  on (a) : wnd.Stripe a p → ∀ b i j,
    wnd.rms p.2 (Window.defect a p b i j ∘ swellV p.1) ≤ r
  mem : MemLp (swellV p.1) 2 area3
  static : L2 area3 (static p.1) (noise p.1)

section
variable [Light] [Shoal]

theorem tides : ∃ e : Hy (ℝ → ℝ),
    (e ≲g[faint, L2 volume] √R * Λ ^ (-0.02:ℝ)) ∧
    Ev (∀ᵐ t, ∀ p ∈ beach, p.1 = t → Post p (e t)) := by
  obtain ⟨e, h⟩ := ev_exists.mp <| profile.mono fun g => g.rms
  refine ⟨e, .lof_lpNorm (h.mono fun g => g.2.1)
    (.of_le (.of_forall lpNorm_nonneg) (h.mono fun g => g.2.2.1)), ?_⟩
  have near : Ev (∀ p ∈ beach, clock p ∈ day) :=
    ev_forall.mpr fun _ => ev_imp.mpr beach_day
  filter_upwards [h, near, rp, memV, bands.choose_spec.2] with i g n r m k
  filter_upwards [g.2.2.2, m, k] with t g m k p hp ht
  subst t
  have d : dist p hub ≤ 0.0001 * R := hp.trans (by price [r])
  obtain ⟨a, b⟩ := max_le_iff.mp d
  obtain ⟨u, v, w⟩ := g a _ b
  exact ⟨u, v, w, m (n _ hp), k (n _ hp)⟩

def tide : Hy (ℝ → ℝ) := tides.choose

def height [UIdx] (p : ESU) := tide (clock p)

def ready [UIdx] (t : ℝ) : Prop := ∀ p ∈ beach, clock p = t → Post p (tide t)

theorem ready_ae : Ev (∀ᵐ t, ready t) := tides.choose_spec.2

end

abbrev Vox := Arr Ix.State
abbrev sand [UIdx] (p : ESU) := area3.restrict (Metric.closedBall p.2 pitchfork)
abbrev shaft [UIdx] := pitchfork ^ (1.5:ℝ)
def fuzz [UIdx] (p : ESU) := noise (clock p) / shaft

theorem shaft_p : Ev (0 < shaft) := by unfold shaft; ugrow [fork_p]
theorem shaft_c : shaft ≐[coarse] 1 := by unfold shaft; ugrow [fork_p, fork_c]

variable {p : Hy ESU} {b : Bool}

/-- Pointwise scaled reading, including defect readings by linearity. -/
theorem hearing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s A : Hy ℝ} {F : Hy (Vox →L[ℝ] E)}
    (sideP : Ev (side b p)) (near : Ev (p ∈ beach)) (post : Ev (Post p r))
    (hF : ‖F‖ ≲[faint] 1) (hear : Ev (wnd.rms p.2 (F ∘ swellV p.1) ≤ s))
    (low : Λ ^ (-100:ℝ) ≲[faint] A) (fuzzbound : fuzz p ≲[faint] A) (paid : drag * s ≲[faint] A) :
    R * ‖F (eV (sigV b p))‖ ≲[faint] A := by
  have field : F ∘ swellV p.1 ≲g[faint, L2 (sand p)] shaft * s := by
    apply GBound.lof_lpNorm (post.mono fun g => (F.comp_memLp' g.mem).restrict _)
    change Ev (pitchfork ^ (-1.5:ℝ) * lpNorm (F ∘ swellV p.1) 2 (sand p) ≤ s) at hear
    unfold shaft
    have a : Ev (0 ≤ lpNorm (F ∘ swellV p.1) 2 (sand p)) := .of_forall lpNorm_nonneg
    ugrow [hear, fork_p, a]
  have d : (fun q => drag • F (swellV p.1 q)) ≲g[faint, L2 (sand p)] shaft * A :=
    (field.lscale (s := drag) (fun q => by simp only [Function.comp_apply]; vgrow [])
      ).trans (by ugrow [paid])
  have error : static p.1 ≲g[faint, L2 (sand p)] shaft * A := by
    unfold fuzz at fuzzbound
    exact ⟨noise (clock p), post.mono fun g => g.static.lrestrict, by ugrow [shaft_p, fuzzbound]⟩
  have small : ‖R • F‖ ≲[faint] 1 := by vgrow [rp, rs, hF]
  suffices ‖(R • F) (eV (sigV b p))‖ ≲[faint] A by
    simp only [smul_apply, norm_smul, Real.norm_eq_abs] at this
    ugrow [this]
  apply sound small sideP (small_dist near) low
  apply (d.lsub (error.ldom (g := (R • F) ∘ static p.1)
    (fun q => by simp only [Function.comp_apply]; vgrow [small]))).lcongr
  filter_upwards [knobV] with i e
  apply Eventually.of_forall
  intro q
  have eq : R • toFn wire (p.1, q) = drag • swellV p.1 q := congrFun e (p.1, q)
  simp only [Function.comp_apply, static, smul_apply, ← map_smul,
    eq, map_sub, sub_sub_cancel]

theorem whole {r s A : Hy ℝ}
    (sideP : Ev (side b p)) (near : Ev (p ∈ beach)) (post : Ev (Post p r))
    (hear : Ev (wnd.rms p.2 (swellV p.1) ≤ s))
    (low : Λ ^ (-100:ℝ) ≲[faint] A) (fuzzbound : fuzz p ≲[faint] A) (paid : drag * s ≲[faint] A) :
    R * ‖sigV b p‖ ≲[faint] A := by
  have g : R * ‖eV (sigV b p)‖ ≲[faint] A :=
    hearing sideP near post (F := ContinuousLinearMap.id ℝ Vox) (by ugrow [])
      hear low fuzzbound paid
  have a : ‖rV (eV (sigV b p))‖ ≲[faint] ‖eV (sigV b p)‖ := by vgrow []
  simp only [readV] at a
  ugrow [g, a]

section
variable [Light] [Shoal]

theorem checked (near : Ev (p ∈ beach)) (h : Ev (ready (clock p))) : Ev (Post p (height p)) :=
  (near.and h).mono fun g => g.2 _ g.1 rfl

theorem breezy : Breezy := by
  apply fill noise_cost ready_ae
  intro b q sideP near h e
  have post := checked near h
  apply whole sideP near post (post.mono fun g => g.peak)
    (by ugrow [lp, lf]) _ (by ugrow [drag_le, lp, lf])
  unfold fuzz
  ugrow [e, fc, shaft_c, lp, lf]

/-- A common time envelope, including a small flat term at the beach. -/
def sumps [UIdx] : ℝ → ℝ :=
  fun t => |noise t / shaft| + |drag * tide t| +
    (Metric.closedBall tick R).indicator (fun _ => Λ ^ (-0.02:ℝ)) t

abbrev owing [UIdx] (p : ESU) := sumps (clock p)

abbrev grant [UIdx] := √R * Λ ^ (-0.019:ℝ)

theorem envelope : sumps ≲g[faint, L2 volume] grant := by
  refine (GBound.ladd ?_ ?_).ladd ?_
  · obtain ⟨s, g, k⟩ := noise_cost
    have h : noise ≲g[faint, L2 volume] s := ⟨s, g, .rfl⟩
    refine (h.lscale (s := shaft⁻¹) (fun t => by simp only [Real.norm_eq_abs]; ugrow [])
      ).trans ?_
    unfold grant
    ugrow [k, rc, rp, lc, lp, shaft_c, fc]
  · have h : tide ≲g[faint, L2 volume] √R * Λ ^ (-0.02:ℝ) := tides.choose_spec.1
    refine (h.lscale (s := drag) (fun t => by simp only [Real.norm_eq_abs]; ugrow [])
      ).trans ?_
    unfold grant
    ugrow [drag_le, lp, lf]
  · refine GBound.lindicator ?_ (.of_forall measurableSet_closedBall)
    apply (GBound.lbound (.of_forall (isFiniteMeasure_restrict.mpr
      measure_closedBall_lt_top.ne)) (fun t => .rfl)).trans
    simp only [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_closedBall]
    change |Λ ^ _| * √_ ≲[faint] grant
    unfold grant
    have e := rp.mono fun g => ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g.le)
    ugrow [e, rp, lp, lf]

theorem owed (n : Ev (p ∈ beach)) :
    Ev (owing p = |fuzz p| + |drag * height p| + Λ ^ (-0.02:ℝ)) := by
  filter_upwards [n, rp] with i n r
  have e := (clock_lip p hub).trans (n.trans (by price [r]) : dist p hub ≤ R)
  rw [owing, sumps, indicator_of_mem (show clock p ∈ Metric.closedBall tick R from e)]
  rfl

theorem pay_noise (n : Ev (p ∈ beach)) : fuzz p ≲[faint] owing p := by
  ugrow [owed n, lp]

theorem pay_high (n : Ev (p ∈ beach)) : drag * height p ≲[faint] owing p := by
  ugrow [owed n, lp]

theorem pay_low (n : Ev (p ∈ beach)) : Λ ^ (-100:ℝ) ≲[faint] owing p := by
  ugrow [owed n, lp, lf]

/-- A majorant to use in the final estimate. -/
structure Receipt [UIdx] (e : ℝ → ℝ) : Prop where
  covers (t) : |Λ ^ (0.001:ℝ) * sumps t| ≤ e t
  mem : MemLp e 2 volume
  cost : lpNorm e 2 volume ≤ √R * Λ ^ (-0.01:ℝ)

theorem receipt : ∃ e : Hy (ℝ → ℝ), Ev (Receipt e) := by
  have s : (fun t => Λ ^ (0.001:ℝ) * sumps t) ≲g[faint, L2 volume]
      Λ ^ (0.001:ℝ) * grant :=
    envelope.lscale fun _ => by simp only [Real.norm_eq_abs]; ugrow []
  obtain ⟨r, h, k⟩ := s
  unfold grant at k
  have w : Ev (r ≤ √R * Λ ^ (-0.01:ℝ)) := by ugrow [k, rp, lp, lf]
  apply ev_exists.mp
  filter_upwards [h, w] with i h u
  obtain ⟨e, c, m, a⟩ := upgrade h
  exact ⟨e, c, m, a.llpNorm.trans u⟩

theorem remit {v : Hy ℝ} {e : Hy (ℝ → ℝ)}
    (rcpt : Ev (Receipt e)) (h : v ≲[faint] owing p) :
    Ev (v ≤ e (clock p)) := by
  have k : Ev (|Λ ^ (0.001:ℝ) * owing p| ≤ e (clock p)) :=
    rcpt.mono fun g => g.covers _
  ugrow [h, k, lp, lf]

end

/-! ## Solder estimates -/

theorem spot_beach : Ev (car.spot ⊆ beach) :=
  (spot_slack.and slack_beach).mono fun g => g.1.trans g.2

theorem leg_small (b) (p : Hy ESU) :
    ‖legGap b p‖ ≲ ‖sigA b p‖ := by
  simp only [leg_eq, Function.comp_apply, ← norm_neck]
  vgrow []

theorem dgap_i (b) (p : Hy ESU) (i) :
    ‖dGap b p i‖ ≲ ‖sigV b p‖ := by
  vgrow [dgap.mono (fun g => g b p i), grad_le b p i]

omit [Lab] in
theorem barray {I E : Type} [Fintype I] [NormedAddCommGroup E]
    {a : Hy ℝ} {f : Hy (I → E)} {b : Budget} (h : ∀ i, ‖f i‖ ≲[b] a) :
    ‖f‖ ≲[b] a := by
  have k := bsum (t := Finset.univ) (f := fun i => ‖f i‖) (fun i _ => h i)
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)).trans k
  intro
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)

theorem dgap_small (b) (p : Hy ESU) :
    ‖dGap b p‖ ≲[faint] ‖sigV b p‖ :=
  barray fun i => by ugrow [dgap_i b p i]

/-- At a point covered by the cabin and on a specified side. -/
structure Spot (p : Hy ESU) (b : Bool) : Prop where
  inside : Ev (p ∈ car.spot)
  face : Ev (side b p)

namespace Spot

variable (h : Spot p b)
include h

theorem near : Ev (p ∈ beach) := (spot_beach.and h.inside).mono fun g => g.1 g.2

variable [Light] [Shoal]

theorem wave : R * ‖sigV b p‖ ≲[faint] Λ ^ (0.007:ℝ) :=
  breezy b p h.face ((spot_slack.and h.inside).mono fun g => g.1 g.2)

theorem neckA : ‖sigA b p‖ ≲[faint] Λ ^ (-0.2:ℝ) :=
  recede breezy damp h.face h.inside

theorem gap : ‖legGap b p‖ ≲[faint] Λ ^ (-0.2:ℝ) := by
  ugrow [leg_small b p, h.neckA]

theorem gradGap : R * ‖dGap b p‖ ≲[faint] Λ ^ (0.007:ℝ) := by
  ugrow [dgap_small b p, h.wave]

theorem away (ok : Ev (ready (clock p))) (off : Ev (∀ a, ¬ wnd.Stripe a p)) :
    R * ‖dGap b p‖ ≲[faint] owing p := by
  have s := checked h.near ok
  have w := whole h.face h.near s ((s.and off).mono fun g => g.1.off g.2)
    (pay_low h.near) (pay_noise h.near) (pay_high h.near)
  ugrow [w, dgap_small b p]

end Spot

theorem gain_of_small
    (h : ∀ p : Hy ESU, Spot p true →
      ‖sigA true p‖ ≺[faint] N ^ (-kap) ∧
      R * ‖sigV true p‖ ≺[faint] Λ * N ^ (-kap)) :
    Ev car.Gain := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun z => ?_
  have g : Spot p true := ⟨hp, z⟩
  change Ev (‖sigA true p‖ + ‖sigV true p‖ / P (clock p) ≤ _)
  ugrow [h p g, lam, rp, pp, day_cost (beach_day g.near), np]

theorem exterior_gain [Light] [Shoal] : Ev car.Gain := by
  refine gain_of_small fun p h => ?_
  price [h.neckA, h.wave, valid.floor, mf, lp]

/-! ## Differentiating the metric -/

abbrev FM := Mat 4 4

theorem split_join : Ev (∀ b p, side b p → splitSolder b p = bothSolder pump p) := by
  filter_upwards [StageCost.solder_match] with i g
  rintro (_|_) p h
  · rcases (show ESU.z p ≤ 0 from h).lt_or_eq with n|e
    · exact splitSolder_eq n
    · exact (g [] (by simp) p e).symm.trans (splitSolder_eq (b := true) e.ge)
  · exact splitSolder_eq h

theorem kitted : kitSize ≺ 1 := by unfold kitSize; price []

theorem split_cost (b) : Coeff .base 1 (splitSolder b) := by
  simpa only [sub_add_cancel] using
    ((StageCost.solder b).mono (by ugrow [kitted])).add (Coeff.const (v := 1) (by ugrow []))

theorem split_le (b) (p : Hy ESU) : ‖splitSolder b p‖ ≲[faint] 1 :=
  ((split_cost b).bound [] p).mono (Budget.base_le _)

theorem dsplit_le (b) (p : Hy ESU) (i) :
    ‖Ederiv i (splitSolder b) p‖ ≲[faint] 1 :=
  ((split_cost b).bound [i] p).mono (Budget.base_le _)

theorem split_one (b) : Ev (Cm ESU 1 (splitSolder b)) := by
  simpa only [Nat.cast_one] using (split_cost b).cm 1

theorem true_eq [UIdx] (b) : trueLeg b = splitSolder b + legGap b := by
  rw [legGap, add_sub_cancel]

theorem gap_smooth (b) : Ev (Cm ESU ∞ (legGap b)) := neck_smooth.mono fun g => by
  rw [leg_eq]
  exact (g b).postcomp legMap.contDiff

theorem gap_one (b) : Ev (Cm ESU 1 (legGap b)) :=
  (gap_smooth b).mono fun g => g.of_le (by decide)

theorem true_one (b) : Ev (Cm ESU 1 (trueLeg b)) :=
  ((split_one b).and (gap_one b)).mono fun g => by
    rw [true_eq]
    exact g.1.add g.2

def dyad : FM →L[ℝ] FM →L[ℝ] FM :=
  Pack.asCLM (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun x y => xᵀ * ESU.eta * y)
      (by simp [add_mul]) (by simp)
      (by simp [mul_add]) (by simp))

/-- Linearization at the first argument. -/
def swing : FM →L[ℝ] FM →L[ℝ] FM :=
  dyad.flip + dyad

omit [Lab] in
theorem swing_eq (x y) : swing x y = dyad y x + dyad x y := rfl

omit [Lab] in
theorem tensor_cm {f : ESU → FM} {k} (h : Cm ESU k f) :
    Cm ESU k (fun z => dyad (f z) (f z)) :=
  fun _ => ((h.postcomp dyad.contDiff).cmAt).clm_apply h.cmAt

omit [Lab] in
theorem d_tensor {f : ESU → FM} (h : Cm ESU 1 f) (i p) :
    Ederiv i (fun z => dyad (f z) (f z)) p = swing (f p) (Ederiv i f p) := by
  have g : Cm ESU 1 (fun z => dyad (f z)) := h.postcomp dyad.contDiff
  rw [Ederiv, frD, mderiv_clm_apply g.cmAt h.cmAt, mderiv_clm h.cmAt dyad]
  rfl

theorem d_true (b) : Ev (∀ p i, Ederiv i (trueLeg b) p =
    Ederiv i (splitSolder b) p + dGap b p i) :=
  ((split_one b).and (gap_one b)).mono fun g p i => by
    rw [true_eq]
    exact mderiv_add g.1.cmAt g.2.cmAt _

theorem d_trueG (b) : Ev (∀ p i, Ederiv i (trueG b) p =
    swing (trueLeg b p) (Ederiv i (trueLeg b) p)) :=
  (true_one b).mono fun g _ _ => d_tensor g _ _

theorem dg (b) : Ev (∀ p i, dgGap b p i =
    swing (splitSolder b p) (dGap b p i) +
    swing (legGap b p) (Ederiv i (trueLeg b) p)) := by
  filter_upwards [d_trueG b, d_true b, true_one b, split_one b] with j d f u v p i
  have e : dgGap b p i = Ederiv i (trueG b) p - Ederiv i (splitMetric b) p :=
    mderiv_sub (tensor_cm u).cmAt (tensor_cm v).cmAt _
  have s : Ederiv i (splitMetric b) p = swing (splitSolder b p) (Ederiv i (splitSolder b) p) :=
    d_tensor v _ _
  rw [e, d, s, f, true_eq, Pi.add_apply, map_add swing, add_apply,
    map_add (swing (splitSolder b p))]
  abel

def tilt (i : Fin 4) (v : State) := legMap (grad i v)

def lowerLeg (i : Fin 4) := legMap.comp (driftMap i)

theorem dgap_split : Ev (∀ b p i, dGap b p i =
    sign b • tilt i (sigV b p) + lowerLeg i (neck b p)) :=
  (dgap.and dneck).mono fun g b p i => by
    rw [g.1, g.2, map_add, map_smul]
    rfl

/-! ## Reading the polarization defects -/

open Matrix

omit [Lab] in
theorem pairing (u v : V 4) : CEFE.mdot u v = u ⬝ᵥ (ESU.eta *ᵥ v) := by
  rw [ESU.eta, dotProduct, Fin.sum_univ_succ, CEFE.mdot, CEFE.dot, CEFE.sum3_eq]
  simp only [mulVec_diagonal, vecT_zero, vecT_succ, neg_mul, one_mul, mul_neg]
  rfl

def sampleProbe (e : FM) (n u : V 4) (i : Fin 4) (r : Vox) :=
  probe e n u ⬝ᵥ fun s => r (.inr (i, s))

omit [Lab] in
theorem bil_dyad (e f : FM) (x y : V 4) :
    x ⬝ᵥ (dyad e f *ᵥ y) = (e *ᵥ x) ⬝ᵥ (ESU.eta *ᵥ (f *ᵥ y)) := by
  change x ⬝ᵥ ((eᵀ * ESU.eta * f) *ᵥ y) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem decode (e n u i) (v : State) :
    sampleProbe e n u i (eV v) = n ⬝ᵥ (dyad e (tilt i v) *ᵥ u) := by
  rw [bil_dyad, tilt, ← Pack.sum_vector aPack (grad i v), map_sum, sum_mulVec,
    mulVec_sum, dotProduct_sum, Complex.ofReal_sum, sampleProbe, dotProduct]
  apply Finset.sum_congr rfl
  intro s _
  have g : eV v (.inr (i, s)) = aPack (grad i v) s := Pack.enc_apply Pack.state v _
  rw [probe, g, pairing, map_smul, smul_mulVec, mulVec_smul, dotProduct_smul,
    smul_eq_mul, Complex.ofReal_mul, mul_comm]
  rfl

def unit4 (j : Fin 4) : V 4 := Pi.single j 1

omit [Lab] in
theorem bil_swap (e f : FM) (x y : V 4) :
    x ⬝ᵥ (dyad e f *ᵥ y) = y ⬝ᵥ (dyad f e *ᵥ x) := by
  have g : ESU.etaᵀ = ESU.eta := diagonal_transpose _
  rw [bil_dyad, bil_dyad, dotProduct_mulVec, ← mulVec_transpose, g, dotProduct_comm]

theorem decode_swing [UIdx] (a p i j v) :
    ((swing (bothSolder pump p) (tilt i v) *ᵥ Window.parallel a p) j : ℂ) =
      Window.defect a p true i j (eV v) + Window.defect a p false i j (eV v) := by
  let e := bothSolder pump p
  let n := Window.parallel a p
  change _ = sampleProbe e n (unit4 j) i (eV v) + sampleProbe e (unit4 j) n i (eV v)
  rw [decode, decode, bil_swap, ← Complex.ofReal_add, ← dotProduct_add, ← add_mulVec,
    unit4, single_dotProduct, one_mul]
  rfl

theorem parallel [UIdx] (a p) :
    rootRay (bothMetric p) .pos (nun a p) = Window.parallel a p := rfl

def row (i : Fin 4) : (Ix.a → ℂ) →L[ℝ] Vox →L[ℝ] ℂ :=
  let slice : Vox →ₗ[ℝ] (Ix.a → ℂ) := {
    toFun := fun r s => r (.inr (i, s))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  Pack.asCLM (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun q r => q ⬝ᵥ slice r)
      (fun _ _ _ => add_dotProduct ..) (fun _ _ _ => smul_dotProduct ..)
      (by simp [dotProduct_add]) (by simp))

def defectProbe [UIdx] (a : Sense) (p : ESU) (flip : Bool) (j : Fin 4) : Ix.a → ℂ :=
  let e := bothSolder pump p
  let n := Window.parallel a p
  if flip then probe e n (unit4 j) else probe e (unit4 j) n

def scope [UIdx] (a p flip i j) := row i (defectProbe a p flip j)

theorem scope_eq [UIdx] (a p flip i j) :
    (scope a p flip i j : Vox → ℂ) = Window.defect a p flip i j := rfl

theorem probe_le {e : Hy FM} {x y : Hy (V 4)}
    (he : ‖e‖ ≲[faint] 1) (hx : ‖x‖ ≲[faint] 1) (hy : ‖y‖ ≲[faint] 1) :
    ‖probe e x y‖ ≲[faint] 1 := by
  apply barray
  intro j
  simp only [probe, pairing, Complex.norm_real]
  mvbound [he, hx, hy]

omit [Lab] in
private theorem ray_time (g s x) : |rootRay g s x 0| ≤ 1 := by
  unfold rootRay
  suffices ∀ y : ℝ, |y⁻¹ * y| ≤ 1 from this _
  intro y
  by_cases h : y = 0
  · rw [h]; norm_num
  rw [inv_mul_cancel₀ h, abs_one]

variable [Light] [Shoal] {a : Hy Sense}

/-- On-stripe setting. -/
structure Scan (p : Hy ESU) (b : Bool) (a : Hy Sense) : Prop extends Spot p b where
  good : Ev (ready (clock p))
  stripe : Ev (wnd.Stripe a p)

namespace Scan

variable (h : Scan p b a)
include h

theorem aim : ‖Window.parallel a p‖ ≲[faint] 1 := by
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (y := 10) ?_) (by ugrow [])
  filter_upwards [rim, h.stripe, RayShape.align, h.inside] with i e s g d
  have dc : cdist p hub ≤ 0.001 * R :=
    (cdist_le_dist _ _).trans (d.trans (by change _ * R ≤ _; price [e.pos]))
  have ax : 0 < axis p := (show 0 < R/200 by price [e.pos]).trans_le
    ((Stripe.polar e dc).1 s.1)
  have hz : nun a p ≠ 0 := fun k => by
    have one := Stripe.nun_rad a ax
    rw [k, rad_zero] at one
    norm_num at one
  rw [← parallel]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (Fin.cases ?_ fun j => ?_)
  · exact (ray_time ..).trans (by norm_num)
  · let v := space (rootRay (bothMetric p) .pos (nun a p))
    refine (norm_le_pi_norm v j).trans ((norm_le_rad v).trans ((g.speed p _ _ hz).trans ?_))
    price [Stripe.width_dist p hub, e.top, e.hi, dc]

theorem solder : Ev (bothSolder pump p = splitSolder b p) :=
  (split_join.and h.face).mono fun g => (g.1 _ _ g.2).symm

theorem fee (flip i j) : ‖scope a p flip i j‖ ≲[faint] 1 := by
  have le : ‖bothSolder pump p‖ ≲[faint] 1 := by vgrow [h.solder, split_le b p]
  have q : ‖defectProbe a p flip j‖ ≲[faint] 1 := by
    cases flip
    · exact probe_le le (by ugrow []) h.aim
    · exact probe_le le h.aim (by ugrow [])
  unfold scope
  mvbound [q]

theorem observe (flip i j) :
    R * ‖Window.defect a p flip i j (eV (sigV b p))‖ ≲[faint] owing p := by
  have n := h.toSpot.near
  have post := checked n h.good
  simp only [← scope_eq]
  apply hearing h.face n post (h.fee flip i j) _ (pay_low n) (pay_noise n) (pay_high n)
  simp only [scope_eq]
  exact (post.and h.stripe).mono fun g => g.1.on a g.2 _ _ _

theorem target (i) :
    ‖swing (splitSolder b p) (tilt i (sigV b p)) *ᵥ Window.parallel a p‖
      ≲[faint] owing p / R := by
  apply barray
  intro j
  let z : Hy ℂ := Window.defect a p true i j (eV (sigV b p)) +
    Window.defect a p false i j (eV (sigV b p))
  have k : ‖z‖ ≲[faint] owing p / R := by
    unfold z
    vgrow [h.observe true i j, h.observe false i j, rp]
  refine (Budget.Bound.of_ev_eq ?_).trans k
  filter_upwards [h.solder] with _ e
  rw [← e, ← Complex.norm_real, decode_swing]

theorem residual (i) :
    ‖swing (splitSolder b p) (lowerLeg i (neck b p)) +
        swing (legGap b p) (Ederiv i (trueLeg b) p)‖
      ≲[faint] owing p / R := by
  have k : ‖neck b p‖ ≲[faint] Λ ^ (-0.2:ℝ) := by
    simpa only [norm_neck] using h.toSpot.neckA
  have d : ‖Ederiv i (trueLeg b) p‖ ≲[faint] Λ ^ (0.007:ℝ) / R := by
    vgrow [(d_true b).mono (fun g => g p i), dsplit_le b p i,
      h.toSpot.gradGap, rp, rs, lp, lf]
  mvbound [k, split_le b p, h.toSpot.gap, d]
  ugrow [owed h.toSpot.near, rp, rs, lp, lf]

theorem aimed (i) :
    R * ‖dgGap b p i *ᵥ rootRay (bothMetric p) .pos (nun a p)‖ ≲[faint] owing p := by
  let n : Hy (V 4) := Window.parallel a p
  have e : Ev (dgGap b p i *ᵥ rootRay (bothMetric p) .pos (nun a p) =
      sign b • (swing (splitSolder b p) (tilt i (sigV b p)) *ᵥ n) +
        (swing (splitSolder b p) (lowerLeg i (neck b p)) +
          swing (legGap b p) (Ederiv i (trueLeg b) p)) *ᵥ n) := by
    filter_upwards [dg b, dgap_split] with _ f g
    rw [f, g, map_add, map_smul, add_assoc, add_mulVec, smul_mulVec, parallel]
  refine (Budget.Bound.of_ev_eq (e.mono fun v => congrArg (fun x => R * ‖x‖) v)).trans ?_
  unfold n
  mvbound [h.target i, h.residual i, h.aim]
  ugrow [rp]

end Scan

/-! ## Assembling the exterior estimates -/

omit [Lab] [Light] [Shoal] in
theorem allFin {I : Type} [Finite I] {P : Hy (I → Prop)} (h : ∀ i, Ev (P i)) :
    Ev (∀ i, P i) :=
  eventually_all.mpr h

private theorem stripe_or {e : Hy (ℝ → ℝ)} (k : Ev (Receipt e))
    (h : Spot p b) (g : Ev (ready (clock p))) :
    Ev (R * ‖dGap b p‖ ≤ e (clock p) ∨ car.Sheet b p (e (clock p))) := by
  apply ev_or.mpr
  by_cases off : Ev (∃ a, wnd.Stripe a p)
  · right
    obtain ⟨a, s⟩ := ev_exists.mp off
    have scan : Scan p b a := ⟨h, g, s⟩
    have w : Ev (∀ i, R * ‖dgGap b p i *ᵥ rootRay (bothMetric p) .pos (nun a p)‖ ≤ e (clock p)) :=
      allFin fun i => remit k (scan.aimed i)
    filter_upwards [w, s, lp] with j w s l
    refine ⟨a, s.1, ?_, fun i => (w i).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg l.le _))⟩
    rw [show (0.10:ℝ) = 0.1 by norm_num]
    exact s.2
  · left
    exact remit k (h.away g ((ev_not.mpr off).mono fun n a u => n ⟨a, u⟩))

theorem exterior_edge : Ev car.EdgeControl := by
  obtain ⟨e, k⟩ := receipt
  have all : Ev (∀ p ∈ car.spot, ∀ b, side b p →
      ‖legGap b p‖ ≤ Λ ^ (-0.10:ℝ) ∧
      R * ‖dGap b p‖ ≤ Λ ^ (0.012:ℝ) ∧
      (ready (clock p) → R * ‖dGap b p‖ ≤ e (clock p) ∨ car.Sheet b p (e (clock p)))) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => allFin fun b => ev_imp.mpr fun z => ?_
    have h : Spot p b := ⟨hp, z⟩
    exact Ev.and (by ugrow [h.gap, lp, lf]) (Ev.and (by ugrow [h.gradGap, lp, lf])
      (ev_imp.mpr (stripe_or k h)))
  filter_upwards [all, k, ready_ae] with i w r u
  refine ⟨fun p hp b z => (w p hp b z).1, fun p hp b z => (w p hp b z).2.1,
    e, r.mem, r.cost, ?_⟩
  filter_upwards [u] with t h p hp eq b z
  subst t
  exact (w p hp b z).2.2 h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP
