module

public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Front
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Palisade
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
import OAI.Analysis.Calculus.JetBounds.Taylor


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Activation budget

A common raw clock and capital hypothesis for activating the
chamber, connecting the preparation scales and the two life pieces.
Before handoff we use the incident allowance from preparation;
its shape changes at the graph switch. Small rates are associated
to the slot precision requested. Always work at one late raw index,
under the standard separation hypotheses.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main R Set

variable [Scale] [p : Params]

/-- Small in the viscosity scale. -/
abbrev saving (d : ℚ) := vpow (- p.S d)

/-- Range for the precision requested at ascent, and a coarser
filing precision `1 / W` for VX (a voucher). -/
structure Rail (i : ℕ) (W ε : ℝ) : Prop where
  base : big 998 i ≤ W
  min : saving 967 i ≤ ε
  max : ε ≤ (W ^ (10^24:ℕ))⁻¹

namespace Rail

variable {i : ℕ} {W ε : ℝ} (h : Rail i W ε)
include h

lemma positive : 0 < ε := (scalePower_pos ..).trans_le h.min

-- The bank tactic uses a local funding hypothesis.

variable [Separated p] [Funded i]

omit [Funded i] in
lemma ceiling : ε ≤ (big 998 i)⁻¹ := by bank [h.base, h.max]
omit [Funded i] in
lemma voucher : W ≤ vpow 0.000001 i := by bank [h.base, h.max, h.min]

end Rail

variable [LayerGeneration.Cache] [LayerGeneration.Premiere] [Downbeat]

abbrev budget (i : ℕ) := Cache.p i
abbrev score (i : ℕ) := Premiere.program i
abbrev incident (i : ℕ) := (score i).incUnit (budget i)

/-- The preparation programme fits, in particular scheduling the seam as requested. -/
structure Capital (i : ℕ) : Prop where
  pin : LayerGeneration.Pinned (Scale.n i) (budget i)
  plan : (score i).OK (budget i)
  length : (score i).L = AmbientField.P i
  handoff : (score i).f = Downbeat.stop i

namespace Capital

variable {i : ℕ} (h : Capital i)
include h

lemma seat : (budget i).seat = cash 235 i := h.pin.at_70000
lemma geom : (budget i).geom = cash 211 i := h.pin.at_110000
lemma layer_scale : (budget i).tierBudget 120000 = big 600 i := h.pin.at_120000
lemma envelope : (budget i).P = big 860 i := h.pin.at_170000
lemma mixed : (budget i).mixed = big 902 i := h.pin.at_210000
lemma depth : (budget i).Rs = vpow (p.S 920) i := h.pin.at_220000
lemma viscosity : (budget i).V = big 1000 i := h.pin.at_250000
lemma crude : (budget i).crude = PhysicalCascade.high 925 i := h.pin.at_260000
lemma loose : (budget i).loose = PhysicalCascade.high 928 i := h.pin.at_270000
lemma T : (budget i).T = scalePower Expo.memOrd i := h.pin.T

lemma length_pos : 0 < (score i).L := h.length.symm ▸ scalePower_pos ..

lemma span : (score i).I = page i := by rw [Plan.I, h.handoff]; rfl

lemma begin_le : LayerGeneration.start ≤ (score i).g := h.plan.timeline.1
lemma graph_le : (score i).g ≤ (score i).s := h.plan.timeline.2.1
lemma deep_le : (score i).s ≤ (score i).f := h.plan.timeline.2.2.1
lemma length_time : LayerGeneration.start ≤ (score i).f :=
  h.begin_le.trans (h.graph_le.trans h.deep_le)
lemma early : Downbeat.stop i ≤ 0.30 := h.handoff ▸ h.plan.timeline.2.2.2
lemma early_one : Downbeat.stop i < 1 := h.early.trans_lt (by norm_num)
lemma le_stop : 0.18 ≤ Downbeat.stop i := h.handoff ▸ h.length_time
lemma stop_lt : Downbeat.stop i < lastTime i := h.early_one.trans (Age.R.good i).one_lt_last
lemma page_sub : page i ⊆ life i := Icc_subset_Icc_right h.stop_lt.le
lemma rest_sub : rest i ⊆ life i := Icc_subset_Icc_left h.le_stop

lemma deep_sub : (score i).deep ⊆ page i := by
  rw [← h.span]
  exact Icc_subset_Icc_left (h.begin_le.trans h.graph_le)

omit [LayerGeneration.Cache] [LayerGeneration.Premiere] [Downbeat] h p in
lemma life_sub : life i ⊆ wakes i :=
  Icc_subset_Icc_left (by norm_num)

-- The bank tactic uses a local funding hypothesis.

variable [Separated p] [Funded i]

section

omit [Funded i]

lemma graph_lt : (score i).g < (score i).s := by
  apply lt_of_le_of_ne h.graph_le
  have hg := h.plan.at_g.2
  rw [TierBudgets.Rg, h.viscosity, h.geom] at hg
  intro e
  rw [e] at hg
  have hs := h.plan.at_s.1
  rw [h.depth, h.geom] at hs
  exact (show (score i).R (score i).s < (score i).R (score i).s from by bank [hs, hg]).false

lemma incident_deep {t} (ht : t ∈ (score i).deep) :
    incident i t = (score i).R t ^ (-1.3:ℝ) :=
  ite_eq_right (not_le.mpr (h.graph_lt.trans_le ht.1))

lemma incident_bounds {t} (ht : t ∈ page i) :
    (budget i).V⁻¹ * (budget i).T⁻¹ ≤ incident i t ∧ incident i t ≤ (big 870 i)⁻¹ := by
  unfold incident Plan.incUnit
  rw [h.viscosity, h.T]
  split
  · exact ⟨le_rfl, by bank []⟩
  next ht' =>
    have hs : t ∈ Icc (score i).g (score i).f := ⟨(not_le.mp ht').le, h.handoff.symm ▸ ht.2⟩
    have lo := h.plan.depth.one _ hs
    have hi := (h.plan.anti (left_mem_Icc.mpr (h.graph_le.trans h.deep_le))
      hs hs.1).trans h.plan.at_g.1
    rw [h.geom, TierBudgets.Rg, h.viscosity] at hi
    have fin := h.plan.at_f.2
    have rf : (budget i).Rf = big 870 i := h.pin.at_180000
    rw [h.geom, rf] at fin
    have endpt := right_mem_Icc.mpr (h.graph_le.trans h.deep_le)
    have mono := h.plan.anti hs endpt hs.2
    exact ⟨by bank [lo, hi], by bank [lo, fin, h.plan.depth.one _ endpt, mono]⟩

lemma incident_le_one {t} (ht : t ∈ page i) : incident i t ≤ 1 :=
  (h.incident_bounds ht).2.trans (by bank [])

lemma incident_min {t} (ht : t ∈ page i) :
    vpow (-2) i ≤ incident i t :=
  le_trans (by rw [h.viscosity, h.T]; bank []) (h.incident_bounds ht).1

/-- A better bound on the deep part (for handling light calls). -/
lemma deep_min {t} (ht : t ∈ (score i).deep) :
    vpow (-0.00001) i ≤ incident i t := by
  rw [h.incident_deep ht]
  have hs : t ∈ Icc (score i).g (score i).f := ⟨h.graph_le.trans ht.1, ht.2⟩
  have lo := h.plan.depth.one _ hs
  have hi := (h.plan.anti ⟨h.graph_le, h.deep_le⟩ hs ht.1).trans h.plan.at_s.1
  rw [h.depth, h.geom] at hi
  bank [lo, hi]

end

end Capital

namespace Rail

-- The bank tactic uses a local funding hypothesis.

variable {i : ℕ} {W ε : ℝ} [Separated p] [Funded i]

omit [Funded i] in
lemma floor_echo (h : Rail i W ε) (c : Capital i) :
    (budget i).Rs ^ (-1e-16:ℝ) ≤ ε := by
  rw [c.depth]
  bank [h.min]

omit [Funded i] in
lemma ceil_echo (h : Rail i W ε) (c : Capital i) :
    ε ≤ (budget i).mixed⁻¹ := by
  rw [c.mixed]
  bank [h.ceiling]

end Rail
end StableCascade.Activation

/-!
## Nominal weather

Particular reference representatives are linked through literal
sky receipts. We need them with both ordinary and Gevrey estimates;
here and for perturbations we always use a fixed cost for switching
from Gevrey to ordinary through a finite order.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main R Chamber Set Cage
open scoped FastVector ContDiff

variable [Scale] [p : Params] {i : ℕ}

lemma period (i) : 0 < AmbientField.P i := scalePower_pos ..

lemma ordinary [Separated p] [Funded i] {f : R3 → R3} {M}
    (h : JetBoundOn 1000010 2 (shortRadius i) f univ M) :
    JetBoundOn 1000010 1 1 f univ (big 510.1 i * M) := by
  have hs : 1 ≤ big 510.05 i := by bank []
  exact (((h.lower 1).scale hs).shrink (by bank [])).weaken
    (mul_le_mul_of_nonneg_right (by bank []) (h.nonneg univ_nonempty))

lemma short_le [Separated p] [Funded i] : shortRadius i ≤ farRadius i := by bank []

namespace Landing

/-- Radius on which to secure literal tails. Much smaller than
even the inverse of crude coefficient budgets. -/
abbrev radius (i) := (PhysicalCascade.high 950 i)⁻¹

lemma radius_pos : 0 < radius i := inv_pos.mpr (scalePower_pos ..)
lemma center : |(0:ℝ)| ≤ radius i := by rw [abs_zero]; exact radius_pos.le

variable [Separated p] [Funded i]

lemma radius_le : radius i ≤ 0.75 := by bank []

lemma radius_le_one : radius i ≤ 1 := radius_le.trans (by norm_num)

end Landing

variable [LayerGeneration.Premiere] [Cloud] [Downbeat]

abbrev offset (i) := Cloud.sky i - (score i).H

/-- Sky for both legs; on the page, admissible as a correction off the
preparation background. Here `stock` is an ordinary price on the background-plus-
correction. -/
structure Day (i : ℕ) : Prop where
  sky : Air i (Cloud.sky i) (life i)
  stock {t} : t ∈ life i →
    JetBoundOn 1000010 1 1 (Cloud.sky i t) univ (big 510.2 i)
  air : Air i (offset i) (page i)
  fine {t} : t ∈ page i → ∀ k, JetBoundOn k 2 (farRadius i)
    (offset i t) univ (PhysicalCascade.high 955 i)⁻¹

lemma day [Separated p] [AmbientField.Matinee] [ReturnCalibration.Coupon]
    [AmbientField.TrajectoryColumnBounds] [AmbientField.TrajectoryColumnBounds.Prices] :
    Ev i, Day i := by
  filter_upwards [eventually_funded, AmbientField.Matinee.error, AmbientField.Matinee.texture,
    AmbientField.TrajectoryColumnBounds.Prices.basis.roll] with i _ err texture roll
  refine ⟨?_, ?_, ⟨texture.1, texture.2⟩, fun {t} ht k => (err _ ht k).shrink (by bank [])⟩
  · have reg : CxPer ∞ (AmbientField.P i) (Cloud.sky i) (life i) :=
      ⟨cxOn_of_contDiff roll.smooth, fun t _ => roll.per t⟩
    exact ⟨reg.cxRPer (period i) isCompact_Icc, fun t _ => roll.sol t⟩
  · intro t ht
    exact (ordinary (i := i)
      ((roll.price 1000010 (Capital.life_sub ht)).shrink (by bank []))).weaken (by bank [])

lemma Day.offset_small [LayerGeneration.Cache] [Separated p] [Funded i] (h : Day i)
    (c : Capital i) {W ε} (r : Rail i W ε) {t} (ht : t ∈ page i) :
    ∀ k, JetBoundOn k 2 (farRadius i) (offset i t) univ (ε ^ 2000 * incident i t) :=
  fun k => (h.fine ht k).weaken (by bank [c.incident_min ht, r.min])

omit [Cloud] in
lemma capital [LayerGeneration.Cache] [Cache.Pins]
    [LaunchDepth.Screening] [Premiere.OK] [Venue] [Venue.Ap] [Downbeat.Prepares] :
    Ev i, Capital i := by
  filter_upwards [Cache.Pins.has, Premiere.OK.ready,
    Downbeat.Prepares.length, Venue.Ap.length] with i pin ok len len'
  exact ⟨pin, ok.toOK, len.trans len', by rw [Downbeat.Prepares.stop_eq]⟩

end StableCascade.Activation

/-!
## Upgrading the ascent solution

We need a chamber solution jet through all spatial orders to
continue from the landing without seams or losses. On a chord near
zero the ascent solver gives a joint field with only finitely many
orders requested. Since that field solves at each parameter value
and our actual data are smooth, we can upgrade it along the chord
and then identify the coefficients. This works even if we already
need the *next* load at the exit instant.
-/

namespace StableCascade.Activation

open Chamber LayerGeneration Filter Set
open scoped ContDiff Topology FastVector FastVorticity

lemma curl_mix {f g : R3 → R3} (h : Differentiable ℝ f)
    (k : Differentiable ℝ g) (u : ℝ) : curl (f + u • g) = curl f + u • curl g :=
  funext fun y => (curl_op.add (h y) ((k y).const_smul u)).trans
    (congrArg (_ + ·) (curl_op.const_smul u g y))

namespace Landing

local notation "Flow" => ℝ → R3 → R3

/-! ### Loading an ascent scan -/

/-- A scan fits the chosen chamber path on a small chord; equality
of loads not required at the exit instant. -/
structure Fits (p : LayerGeneration.TierBudgets) (P : LayerGeneration.Plan)
    (s : LayerGeneration.Scan) (A B D : Load) (r : ℝ) : Prop where
  mem : SpatiallyPeriodic ∞ P.L s.base.m
  tangent : SpatiallyPeriodic ∞ P.L s.tan.m
  reg : A.Reg P.L P.I
  reg₁ : B.Reg P.L P.I
  reg₂ : D.Reg P.L P.I
  visc (x : ℝ) : |x| ≤ r → Visc (Load.path A B D x).ν P.I
  agree (x : ℝ) : |x| ≤ r → ∀ t ∈ Ico LayerGeneration.start P.f,
    (Load.path A B D x).ν t = (s.pt x).ν p ∧
    (Load.path A B D x).σ t = 1 ∧
    (Load.path A B D x).H t = ((s.pt x).ambient P + (s.pt x).e) t

def half (C : LayerGeneration.Viscous) : Flow := (2:ℝ)⁻¹ • C.δ₂

/-- A useful certificate for joining to the rough chamber. -/
structure Transfer (P : LayerGeneration.Plan) (s : LayerGeneration.Scan)
    (A B D : Load) (C : LayerGeneration.Viscous) : Prop where
  quadratic : Quadratic P.L A C.base B C.δ D (half C) P.I
  initial : C.base LayerGeneration.start = curl s.base.m
  initial₁ : C.δ LayerGeneration.start = curl s.tan.m
  initial₂ : half C LayerGeneration.start = 0

theorem second_eq (C : LayerGeneration.Viscous) : C.δ₂ = (2:ℝ) • half C :=
  (smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) C.δ₂).symm

theorem Transfer.reg_second {P s A B D C} (h : Transfer P s A B D C) :
    CxPer ∞ P.L C.δ₂ P.I := by
  rw [second_eq]
  exact h.quadratic.cx₂.smul_time (continuousOn_const (c := (2:ℝ)))

namespace Fits

variable [SpeedTheory] {p : LayerGeneration.TierBudgets}
  {P : LayerGeneration.Plan} {s : LayerGeneration.Scan} {A B D : Load} {r : ℝ}
    (h : Fits p P s A B D r)
    (hL : 0 < P.L) (ht : LayerGeneration.start ≤ P.f) (hr : r ≤ 0.75)
    {k : ℕ} {C : LayerGeneration.Viscous} (hC : C.Good p P k s)

include h hL ht hr hC

theorem solution {x : ℝ} (hx : |x| ≤ r) :
    Chamber.Sol P.L (Load.path A B D x) (C.ω x) P.I := by
  have hu := hx.trans hr
  refine Sol.upgrade hL ht
    ((h.reg.add (h.reg₁.smul _ hL) hL).add (h.reg₂.smul _ hL) hL)
    (h.visc x hx) ?_ ((hC.reg x hu).of_le ?_) ?_
  · rw [hC.initial x hu]
    exact (h.mem.add (h.tangent.smul x)).lin hL .curl (by per_order)
  · exact le_trans (by norm_num : (2:ℕ∞ω) ≤ 3) (le_add_self)
  · refine (hC.vort x hu).congr_Ico (fun t ht => (h.agree x hx t ht).1)
      ?_ (eqOn_refl ..) (eqOn_refl ..)
    intro t ht
    rw [vel, inducedSpeed, (h.agree x hx t ht).2.1, (h.agree x hx t ht).2.2, one_smul]
    rfl

theorem transfer [SpeedJetTheory] (hr' : 0 < r) : Transfer P s A B D C := by
  let S := {x | |x| ≤ r}
  have hi (x : ℝ) (hx : x ∈ S) :
      C.ω x LayerGeneration.start = curl s.base.m + x • curl s.tan.m := by
    rw [hC.initial x (le_trans hx hr)]
    exact curl_mix (h.mem.smooth.differentiable (by simp))
      (h.tangent.smooth.differentiable (by simp)) x
  have hS : S ∈ 𝓝 0 :=
    (continuous_abs.tendsto 0) (Iic_mem_nhds (by simpa using hr'))
  obtain ⟨q, e, f, g⟩ := Load.coefficients (u := C.δ) (v := half C)
    ht hS (fun _ hx => h.solution hL ht hr hC hx) hi
    (h.tangent.lin hL .curl (by per_order)) h.reg₁ h.reg₂
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨q, e, f, g⟩

end Fits
end Landing
end StableCascade.Activation

/-! ### Slice prices from the joint estimate -/

namespace StableCascade.LayerGeneration.Viscous.Good

open Filter Set
open scoped ContDiff FastVector

variable {C : LayerGeneration.Viscous} {p : LayerGeneration.TierBudgets}
  {P : LayerGeneration.Plan} {k : ℕ} {s : LayerGeneration.Scan}
    (h : C.Good p P k s)
    {t : ℝ}

include h

lemma chord (ht : t ∈ P.I) (x : R3) :
    JetBoundOn (k+4) 1 1 (fun v => C.ω v t x) (Icc (-0.75) 0.75) p.loose :=
  fun v hv => (h.joint v (abs_le.mpr hv) _ ht x).slice_left

theorem move (ht : t ∈ P.I) {u : ℝ} (hu : |u| ≤ 0.75) (x : R3) :
    ‖C.ω u t x - C.base t x‖ ≤ p.loose * |u| := by
  simpa only [LayerGeneration.Viscous.base, sub_zero, Real.norm_eq_abs] using
    (Good.chord h ht x).norm_sub_le_unit (by omega) (convex_Icc ..) (abs_le.mp hu)
      (abs_le.mp (by norm_num : |(0:ℝ)| ≤ 0.75))

/-- A tail estimate on a chord gives one on both derivatives. -/
theorem tail (ht : t ∈ P.I) {r e : ℝ} (hr : 0 < r) (hr' : r ≤ 0.75)
    {x : R3} (hs : ∀ v : ℝ, |v| ≤ r → ‖C.ω v t x‖ ≤ e) :
    let B := interpCost 1 ^ 4 * Real.sqrt (e * p.loose)
    ‖C.δ t x‖ ≤ B / r ∧ ‖C.δ₂ t x‖ ≤ B / (r^2 / 2) := by
  have ha (v : ℝ) (hv : v ∈ Metric.closedBall (0 : ℝ) r) : |v| ≤ r := by
    simpa [Metric.mem_closedBall] using hv
  have hj : JetBoundOn (2*2) 1 r (fun v => C.ω v t x) (Metric.closedBall 0 r) p.loose :=
    fun v hv => (Good.chord h ht x v (abs_le.mp ((ha v hv).trans hr'))).mono
      (by omega) le_rfl (hr'.trans (by norm_num))
  have hb := hj.interp_half hr fun v hv => hs v (ha v hv)
  unfold LayerGeneration.Viscous.δ LayerGeneration.Viscous.δ₂
  refine ⟨(le_div_iff₀' hr).mpr ?_, (le_div_iff₀' (by positivity)).mpr ?_⟩
  · simpa [jetWeight, max_eq_right hr.le, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      hb.term (show 1 ≤ 2 from by decide)
  · simpa [jetWeight, max_eq_right hr.le, Nat.factorial,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hb.term le_rfl

end StableCascade.LayerGeneration.Viscous.Good

/-!
## Landing as a guest

At the stop, the ascent field has two jobs:

* connect through second order to the late chamber;
* give registered launch data, which requires among other things
  a very small exterior tail.

For the latter, use the through-tail barrier only on the primal
solution (on a small chord); this yields the differentiated tails
by interpolation. Together with the Echo we shall have a Guest
in the Paper III development here.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main R Set PressureFeedback Cage
open ChamberPackets Chamber
open scoped ContDiff FastVector FastVorticity

variable [Scale] [p : Params]

lemma Rail.limit {i : ℕ} [Separated p] [Funded i] {W ε}
    (h : Rail i W ε) : Entry.Limit (bills i) W ε := by
  refine ⟨(show big 920 i ^ 100 ≤ W by bank [h.base]), ?_⟩
  bank [h.base, h.max]

variable [LayerGeneration.Cache] [LayerGeneration.Premiere] [Downbeat] {i : ℕ}

namespace Capital

lemma region_eq (h : Capital i) : region i = LayerGeneration.cube 0 (score i).L := by
  rw [h.length]
  ext
  simp only [region, LayerGeneration.cube, mem_ofPred_eq, mem_Icc, abs_le, PiLp.zero_apply, sub_zero]

variable [Almanac] [Stamped i]

lemma round (h : Capital i) {t} (ht : t ∈ page i) :
    D i t = halo (dRad i) :=
  Stamped.rounds (life_sub (h.page_sub ht)) <|
    (ht.2.trans h.early).trans (le_add_of_nonneg_right (inv_nonneg.mpr (scalePower_pos ..).le))

variable [Separated p] [Funded i]

lemma core (h : Capital i) {x t} (ht : t ∈ page i)
    (hx : ‖x‖ ≤ 6 * (budget i).seat) :
    1 ≤ D i t x ∧ ‖x‖ ≤ AmbientField.P i / 5 := by
  rw [h.seat] at hx
  rw [h.round ht]
  exact ⟨halo_one (scalePower_pos ..) (by bank [hx]), by bank [hx]⟩

end Capital

namespace Landing

variable [Almanac] [Cloud]

/-- Loadings ready to land. -/
structure Ready (i) (s : LayerGeneration.Scan) (A B G : Load) : Prop where
  fits : Fits (budget i) (score i) s A B G (radius i)
  air (x : ℝ) : |x| ≤ radius i → LightAir i (Load.path A B G x) (page i)
  start (x : ℝ) : |x| ≤ radius i →
    Tail i 0.18 0.40 0.0144 (curl (s.pt x).m)

variable [Separated p] [Funded i] {s : LayerGeneration.Scan} {C : LayerGeneration.Viscous}

section

omit [Almanac] [Cloud]

variable (c : Capital i)
    (hC : C.Good (budget i) (score i) 500 s)
    {t : ℝ}

include c hC

lemma faint {x} (hx : |x| ≤ radius i) (ht : t ∈ page i) (y) :
    ‖C.ω x t y‖ ≤ (big 599 i)⁻¹ := by
  rw [← c.span] at ht
  have hs := norm_le_norm_sub_add (C.ω x t y) (C.base t y)
  refine hs.trans ((add_le_add (Viscous.Good.move hC ht (hx.trans radius_le) y)
    (hC.ω_size _ ht y)).trans ?_)
  rw [c.loose, c.layer_scale]
  bank [hx]

lemma page_price (ht : t ∈ page i) (y) :
    ‖C.base t y‖ ≤ (big 599 i)⁻¹ :=
  faint c hC center ht y

lemma base_stock (ht : t ∈ page i) {x} (hx : |x| ≤ radius i) :
    JetBoundOn 20 1 1 (C.ω x t) univ (PhysicalCascade.high 929 i) := by
  rw [← c.span] at ht
  exact fun y _ => ((hC.joint x (hx.trans radius_le) t ht y).slice_right.order
    (by decide)).weaken (by rw [c.loose]; bank [])

lemma jet_prices (ht : t ∈ page i) :
    bcNorm 20 (C.δ t) ≤ PhysicalCascade.high 929 i ∧
    bcNorm 20 (half C t) ≤ PhysicalCascade.high 929 i := by
  rw [← c.span] at ht
  constructor
  · exact ((hC.slope ht (by decide)).sup_le univ_nonempty).trans
      (by rw [c.loose]; push_cast; bank [])
  · exact (((hC.curvature ht (by decide)).const_smul (2:ℝ)⁻¹).sup_le univ_nonempty).trans
      (by rw [c.loose]; push_cast; bank [])

end

namespace Ready

variable [SpeedTheory]
    {A B G : Load}
    (h : Ready i s A B G) (c : Capital i)
    (hC : C.Good (budget i) (score i) 500 s)
include h c hC

lemma transfer [SpeedJetTheory] : Transfer (score i) s A B G C :=
  h.fits.transfer c.length_pos c.length_time radius_le hC radius_pos

lemma initial_div [SpeedJetTheory] :
    coordDivergence (C.base LayerGeneration.start) = 0 ∧
      coordDivergence (C.δ LayerGeneration.start) = 0 ∧
      coordDivergence (half C LayerGeneration.start) = 0 := by
  have t := h.transfer c hC
  rw [t.initial, t.initial₁, t.initial₂]
  exact ⟨funext fun _ => coordDivergence_curl ((h.fits.mem.smooth.of_le (by per_order)).contDiffAt),
    funext fun _ => coordDivergence_curl ((h.fits.tangent.smooth.of_le (by per_order)).contDiffAt),
    coordDivergence_op.zero⟩

variable (guard : Seawall i)
include guard

lemma path_tail {x} (hx : |x| ≤ radius i) :
    ∀ t ∈ page i, Tail i t 0.37 0.014 (C.ω x t) := by
  have hs := h.fits.solution c.length_pos c.length_time radius_le hC hx
  rw [c.length, c.span] at hs
  refine guard.page_tail ⟨hs, h.air _ hx, ?_⟩ ?_ ?_
  · intro t ht
    exact ((base_stock c hC ht hx).order (by decide)).sup_le univ_nonempty
  · exact fun _ ht y => (faint c hC hx ht y).trans (by bank [])
  · change Tail _ _ _ _ (C.ω x LayerGeneration.start)
    rw [hC.initial _ (hx.trans radius_le)]
    exact h.start x hx

lemma tail :
    ∀ t ∈ page i, Tail i t 0.37 0.014 (C.base t) :=
  h.path_tail c hC guard center

end Ready

/- Normalize the extremely precise raw tail targets. -/
omit [Almanac] [Cloud] [LayerGeneration.Cache]
  [LayerGeneration.Premiere] [Downbeat] [Separated p] [Funded i] in
lemma log_charge (q : ℚ) :
    (bills i).x q = Real.exp (scalePower (p.B 700 * q) i) := by
  exact congrArg Real.exp (Real.rpow_mul (Scale.pos i).le (p.B 700) (q : ℝ)).symm

namespace Ready

variable [SpeedTheory] [Stamped i]
    {A B G : Load}
    (h : Ready i s A B G) (c : Capital i)
    (hC : C.Good (budget i) (score i) 500 s)
    (guard : Seawall i)

include h c hC guard

-- Exterior tail through both derivatives (including the full second derivative).
private lemma exterior {t} (ht : t ∈ page i)
    {y} (hy : y ∈ LayerGeneration.cube 0 (score i).L) (hout : 1.66 * dRad i ≤ ‖y‖) :
    let e := ((bills i).x 1.2)⁻¹
    ‖C.base t y‖ ≤ e ∧ ‖C.δ t y‖ ≤ e ∧ ‖C.δ₂ t y‖ ≤ e := by
  rw [← c.region_eq] at hy
  have hie : D i t y ≤ 0.37 := by
    rw [c.round ht]
    have h' := (le_div_iff₀ (show 0 < dRad i from scalePower_pos ..)).mpr hout
    exact max_le (by norm_num) (min_le_of_right_le (by linarith only [h']))
  have small := h.tail c hC guard t ht y hy hie
  have chord := Viscous.Good.tail hC (c.span.symm ▸ ht)
    radius_pos radius_le (x := y)
    (fun _ hx => h.path_tail c hC guard hx t ht y hy hie)
  have hi := interpCost_pos 1
  rw [c.loose] at chord
  rw [log_charge]
  push_cast
  exact ⟨small.trans (by bank []),
    chord.1.trans (by bank [interpCost_one_le, hi]), chord.2.trans (by bank [interpCost_one_le, hi])⟩

lemma scan_tail [SpeedJetTheory] [KernelTheory] [PreserveCore]
    {cam : Camera (bills i)} (hr : cam.radius = dRad i) :
    Entry.ScanTail cam (score i) C := by
  have ht : (score i).f ∈ (score i).I := right_mem_Icc.mpr c.length_time
  have hp := c.span ▸ ht
  have tails y hy (hout : 1.66 * cam.radius ≤ ‖y‖) :=
    h.exterior c hC guard hp hy (hr ▸ hout)
  obtain ⟨dw, du, dv⟩ := h.initial_div c hC
  have tr := h.transfer c hC
  have q := tr.quadratic
  refine ⟨⟨(q.closed c.length_time dw).div _ ht, q.cx.slice _ ht,
      fun y hy hout => (tails y hy hout).1⟩,
    ⟨(q.closed₁ c.length_time dw du).div _ ht, q.cx₁.slice _ ht,
      fun y hy hout => (tails y hy hout).2.1⟩,
    ⟨?_, tr.reg_second.slice _ ht,
      fun y hy hout => (tails y hy hout).2.2⟩⟩
  rw [second_eq, Pi.smul_apply, coordDivergence_op.const_smul_pi,
    (q.closed₂ c.length_time dw du dv).div _ ht, smul_zero]

end Ready
end Landing
end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
