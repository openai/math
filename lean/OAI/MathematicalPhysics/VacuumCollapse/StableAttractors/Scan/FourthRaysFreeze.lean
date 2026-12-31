module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysShear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import Mathlib.Analysis.SpecialFunctions.Arsinh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Ray comparison up to first variation

Actual (or finalized) metric versus frozen cylinder, at arbitrary time centers.
In zeroth order, use quiet cruise to compare to station (then freeze).
For limiting generators, variation comparison via the shear: integrate the tariff
using the crossing geometry, compare by Gronwall, then put back the differential
of the bend-variable instead of shear. Includes varying the starting and ending times.
We work on phase space with frequency; dehomogenize at the end (`FinalAir.cmp`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

noncomputable section
open scoped VDom
set_option autoImplicit false

open scoped Accelerate FastAdditive

section
open scoped Dominance EvRW Price

open Ep Set Cyl Atmosphere

variable {a b t u : ℋ ℝ}

/-! ## Integration -/

lemma approx_min (f : ℋ (ℝ → ℝ)) {c δ : ℋ ℝ}
    (low : ∀ ⦃t : ℋ ℝ⦄, Mid a b t → Ev (c ≤ f t)) (pos : Ev (0 < δ)) :
    ∃ u : ℋ ℝ, Mid a b u ∧ ∀ ⦃t : ℋ ℝ⦄, Mid a b t → Ev (f u ≤ f t + δ) := by
  have h : Ev (∀ t ∈ uIcc a b, c ≤ f t) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact @low
  have m : Ev (∃ u ∈ uIcc a b, ∀ t ∈ uIcc a b, f u ≤ f t + δ) := by
    evt [h, pos]
    let S := f '' uIcc a b
    have l : BddBelow S := ⟨c, by rintro _ ⟨t, i, rfl⟩; exact h t i⟩
    obtain ⟨_, ⟨u, i, rfl⟩, lt⟩ := exists_lt_of_csInf_lt
      (show S.Nonempty from ⟨_, a, left_mem_uIcc, rfl⟩) (lt_add_of_pos_right _ pos)
    exact ⟨u, i, fun t j => lt.le.trans (by gcongr; exact csInf_le l ⟨t, j, rfl⟩)⟩
  simp only [Ev.exists_iff, Ev.and_iff, Ev.forall_iff, Ev.imp_iff] at m
  exact m

/-- Oscillation over a short piece reflects the total variation between endpoints. -/
lemma local_step {a b d : ℝ} (p : 0 < d) {f : ℝ → ℝ} (h : ContinuousOn f (uIcc a b)) :
    ∃ u ∈ uIcc a b, ∃ t ∈ uIcc a b, |t - u| ≤ d ∧
      (|f b - f a| / (d + |b - a|)) * d ≤ |f t - f u| := by
  let r := |f b - f a| / (d + |b - a|)
  have e : r * d = |f b - f a| - r * |b - a| := by
    rw [eq_sub_iff_add_eq, ← mul_add]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨t, i, m⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    (f := fun t => |f t - f a| - r * |t - a|) (by fun_prop)
  change ∃ u ∈ _, ∃ t ∈ _, _ ∧ r * d ≤ _
  by_cases s : |t - a| ≤ d
  · refine ⟨a, left_mem_uIcc, t, i, s, ?_⟩
    rw [e]
    exact (m right_mem_uIcc).trans (sub_le_self _ (by unfold r; positivity))
  obtain ⟨u, j, k, l⟩ : ∃ u ∈ uIcc a t, |t - u| = d ∧ |t - a| = d + |u - a| := by
    by_cases lt : t < a
    · refine ⟨t + d, ?_⟩; rw [mem_uIcc]; price
    · refine ⟨t - d, ?_⟩; rw [mem_uIcc]; price
  have ju := uIcc_subset_uIcc left_mem_uIcc i j
  refine ⟨u, ju, t, i, k.le, ?_⟩
  have v : |f u - f a| - r * |u - a| ≤ |f t - f a| - r * |t - a| := m ju
  rw [l, mul_add] at v
  linarith only [v, abs_sub_le (f t) (f u) (f a)]

section
variable [Epoch] [Ladder]

@[price_unfold] def span [Cur] := diffB ^ (-0.005 : ℝ)
@[price_unfold] def tick [Cur] := diffB ^ (-0.02 : ℝ)

omit [Ladder] in
lemma span_unit : Ev (0 < span) ∧ ordinary.Dom span 1 := by
  constructor
  · evt []; unfold span diffB; have := H.pos; positivity
  · dominance only [H.pow_mag 0, show 0 < dB from Epoch.tiny_pos _]

/-- Log-like primitive centered on a narrowest crossing. -/
private def clock [Cur] (o t : ℝ) : ℝ :=
  t - o + tick * Real.arsinh (H.val * (t - o))

omit [Ladder] in
private lemma clock_deriv [Cur] (o t : ℝ) : HasDerivAt (clock o)
    (1 + tick * ((Real.sqrt (1 + (H.val * (t - o)) ^ 2))⁻¹ * H.val)) t := by
  have d := (hasDerivAt_id' t).sub_const o
  simpa only [mul_one] using! d.add ((d.const_mul H.val).arsinh.const_mul tick)

private lemma clock_size {o t : ℋ ℝ} (h : Ev (|t - o| ≤ span)) :
    ordinary.Dom (clock o t) span := by
  have up (x : ℋ ℝ) (hx : Ev (|x| ≤ span)) :
      Ev (Real.arsinh (H.val * x) ≤ Real.log H.val) := by
    have iff [Cur] (z : ℝ) := (Real.le_log_iff_exp_le H.pos (x := z))
    simp only [iff, Real.exp_arsinh]
    dominance only [hx, H.pow_mag 0]
  have l := up (-(t - o)) (by simpa only [abs_neg])
  simp only [mul_neg, Real.arsinh_neg] at l
  unfold clock
  vdom! [h, up (t - o) h, l, H.log_mag]

lemma tariff_bill {A : ℋ Atmosphere} {p : ℋ (ℝ → X 4)}
    (short : ordinary.Dom (b - a) 1)
    (width : ∀ {t : ℋ ℝ}, Mid a b t → Ev (H.val⁻¹ ≤ A.width (p t) ∧ A.width (p t) ≤ 1))
    (pair : ∀ {t u : ℋ ℝ}, Mid a b t → Mid a b u → Ev (|t - u| ≤ span) →
      K.g.Dom (t - u) (A.width (p u) + A.width (p t))) :
    Bill a b (fun t => A.tariff (p t)) := by
  intro f df cost
  have e := (df.on.and span_unit.1).mono fun ⟨d, h⟩ => local_step h d.continuousOn
  simp only [Ev.exists_iff, Ev.and_iff] at e
  obtain ⟨u, hu, t, ht, len, lo⟩ := e
  have mid {s : ℋ ℝ} (h : Mid u t s) : Mid a b s := Mid.sub hu ht h
  have sm {r s : ℋ ℝ} (i : Mid u t r) (j : Mid u t s) : Ev (|r - s| ≤ span) := by
    evt [i.mem, j.mem, len]
    price
  obtain ⟨o, ho, w⟩ := approx_min (a := u) (b := t) (fun r => A.width (p r))
    (fun _ i => (width (mid i)).mono fun h => h.1)
    (δ := H.val⁻¹) (Ev.all (inv_pos.mpr H.pos))
  have d : ordinary.Dom (f t - f u) span := by
    have df' : Mobile u t f := fun _ h => df (mid h)
    obtain ⟨r, h, e⟩ := df'.ratio (g := clock o) (by
      intro _ _
      exact Ev.all (clock_deriv ..).differentiableAt)
    have rate : ordinary.Dom (A.tariff (p r)) (deriv (clock o) r) := by
      evrw [Ev.all (clock_deriv o r).deriv]
      dominance only [pair (mid h) (mid ho) (sm h ho), w h,
        Ev.and_iff.mp (width (mid h)), Ev.and_iff.mp (width (mid ho)), H.pow_mag 0]
    have nz : Ev (0 < deriv (clock o) r) := by
      evt []
      rw [(clock_deriv ..).deriv]
      unfold tick diffB
      have := H.pos
      positivity
    dominance only [rate, nz, e, cost (mid h), clock_size (sm .left ho), clock_size (sm .right ho)]
  dominance only [d, lo, short, span_unit, H.pow_mag 0]

end

/-- Linearized stability with a relative error costing infinitesimal times
an integrable weight. For the exact solution g, assume it remains bounded.
For the approximate solution f, assume no growth hypothesis. -/
lemma Bill.cv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {w : ℋ (ℝ → ℝ)} {L : ℋ (ℝ → F →L[ℝ] F)} {f g : ℋ (ℝ → F)}
    (bill : Bill a b w)
    (pos : ∀ {t : ℋ ℝ}, Mid a b t → Ev (1 ≤ w t))
    (bd : ∀ {t : ℋ ℝ}, Mid a b t → ordinary.Dom (g t) 1 ∧ ordinary.Dom (L t) 1)
    (df : Mobile a b f)
    (dg : ∀ {t : ℋ ℝ}, Mid a b t → Ev (HasDerivAt g (L t (g t)) t))
    (res : ∀ {t : ℋ ℝ}, Mid a b t →
      ¬ ordinary.Dom (w t * (1 + ‖f t‖)) ‖deriv f t - L t (f t)‖)
    (ini : Cv (f a - g a) 0) :
    Cv (f b - g b) 0 := by
  let err : ℋ (ℝ → ℝ) := fun t => ‖deriv f t - L t (f t)‖ / (w t * (1 + ‖f t‖))
  have small {t : ℋ ℝ} (h : Mid a b t) : ¬ ordinary.Dom (1 : ℋ ℝ) (err t) := by
    unfold err
    dominance only [pos h, res h]
  obtain ⟨u, i, m⟩ := approx_min (a := a) (b := b) (c := -1) (fun t => -err t)
    (fun _ h => by vdom [small h]) (δ := K.val⁻¹) (Ev.all (inv_pos.mpr K.pos))
  let ρ : ℋ ℝ := |err u| + K.val⁻¹
  have p : Ev (0 < ρ) := Ev.all (add_pos_of_nonneg_of_pos (abs_nonneg _) (inv_pos.mpr K.pos))
  have s : ¬ ordinary.Dom (1 : ℋ ℝ) ρ := by unfold ρ; vdom [small i, K.pow_mag 0]
  have d {t : ℋ ℝ} (h : Mid a b t) : Ev (HasDerivAt (f - g)
      (deriv f t - L t (f t) + L t (f t - g t)) t) := by
    evt [df h, dg h] with df dg
    rw [map_sub, ← add_sub_assoc, sub_add_cancel]
    exact df.hasDerivAt.sub dg
  have e := bill.padded (f - g) p (by
    intro t h
    refine ⟨_, d h, ?_⟩
    simp only [Pi.sub_apply]
    have r : Ev (err t ≤ ρ) := by evt [m h]; unfold ρ; price
    unfold err at r
    dominance +defeq only [p, s, pos h, r, bd h, op (L t) (f t - g t)])
  simp only [Pi.sub_apply] at e
  rw [cv_zero_iff]
  vdom [s, e, cv_zero_iff.mp ini]

/-! ## Freezing the scene -/

lemma ray_vec_cv {x : ℋ Node} {x₀ : Node} {g : ℋ GField} {g₀ : GField}
    (ok : Ev (RayOK g x)) (o : RayOK g₀ x₀) (p : Cv x.p x₀.p)
    (h : CvJet 2 g x.pt g₀ x₀.pt) : CvJet 1 (vec g) x (vec g₀) x₀ :=
  (CvJet.const cv_const).prodMk (Ray.cvJet_rhs ok o p h (CvJet.const cv_const))

variable [Epoch]
local notation "Xr" => (Region.exterior)
local notation "S" => (Region.exterior.scene.g)
local notation "F" => (flatStation.G Side.outer)
local notation "h₀" => (flatStation.H Side.outer)

namespace Stage
variable [Stage]

lemma hor : IsHorizon 1 .outer F univ h₀ :=
  (flat.geo.horizon _).of_le (by have := ready'.large; norm_cast; omega)

end Stage

omit [Epoch] in
lemma dir_V (g : GField) (t : ℝ) {z : Ray.Phase 3} (n : z.2 ≠ 0) :
    V g (t, Ray.dir z) = V g (t, z) :=
  V_dil (inv_pos.mpr (Ray.freq_pos.mpr n)) g (t, z)

namespace Echo
variable [Stage]
  {d : ℋ ℝ} {s : ℝ} {x : ℋ (X 3)} {y : X 3} (e : Echo .outer d) (c : Cv (t - d) s) (p : Cv x y)
include e c p

lemma generator (v : X 3) (vn : v ≠ 0) (h : (s, Ray.dir (y, v)) ∈ horSet .outer h₀) :
    Crossing Xr (X.cons t x) ∧ Cv (exteriorGen (X.cons t x)) (V F (s, y, v)) := by
  obtain ⟨θ, hθ, l⟩ := h
  change Ray.dir (y, v) = horLift .outer h₀ s θ at l
  have hz : gap h₀ (X.cons s y) = 0 := by
    change gap _ (Ray.event s (Ray.dir (y, v))) = 0
    rw [l]
    exact Stage.hor.gap_lift trivial (len_pos.mp (by rw [show len θ = 1 from hθ]; norm_num))
  have b := Stage.hor.rad_mem trivial hz
  have r : 0 < rad (X.cons s y) := by price only [b]
  have i : y ∈ ball 1 := show rad (X.cons s y) ≤ 1 by price only [b]
  have j := e.gap_cv c p (rad_pos.mp r)
  refine ⟨⟨rfl, by simpa only [hz] using j.val⟩, ?_⟩
  let n : ℋ (X 3) := X.tail (normal .outer (station.H Side.outer) (X.cons t x))
  let N := X.tail (normal .outer h₀ (X.cons s y))
  have ne : N ≠ 0 := Stage.hor.normal_ne le_rfl trivial r
  have eq : Ray.dir (y, v) = Ray.dir (y, N) := by
    refine Prod.ext rfl ?_
    rw [l]
    have y' : horPos h₀ s θ = y := congrArg Prod.fst l.symm
    unfold horLift
    rw [y']
    rfl
  have cv : Cv n N := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    simp only [n, N, normal, Side.sign, one_smul]
    exact (j.pd (l := 0) k.succ (by simp)).val
  have ok : Ev (RayOK S (t, x, n)) := by
    evt [Stage.temp Xr (X.cons t x),
      cv.ev (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ne)]
      with f a
    exact Ray.good_null.mpr ⟨f, a⟩
  have o : Seed.Good (seed F (s, y, N)) :=
    ⟨(Stage.frozen_temporal (σ := .outer) (x := X.cons s y) i).temporal, ne⟩
  have a : Cv (V S (t, x, n)) (V F (s, y, N)) :=
    Cv.post ((e.jet c p i).val.prodMk_nhds cv) (Seed.V_reg o).continuousAt
  rw [← dir_V F s vn, eq, dir_V F s ne]
  exact a.congr_ev (ok.mono fun o => o.vec_pt.symm)

end Echo

omit [Epoch] in
lemma Mid.cv {a₀ b₀ : ℝ} {d : ℋ ℝ} (m : Mid a b t)
    (ca : Cv (a - d) a₀) (cb : Cv (b - d) b₀) :
    ∃ t₀ ∈ uIcc a₀ b₀, Cv (t - d) t₀ := by
  apply exists_cv_uIcc ca cb
  evt [m.mem]
  rw [mem_uIcc]; price

/-! ## Comparing a segment to the limit

For arbitrary time intervals with converging endpoints (after
a common period shift); actual segment staying in tube 1.
-/

/-- A metric finalized on the tube. -/
structure FinalAir (A : ℋ Atmosphere) (g : ℋ GField) (d : ℋ ℝ) : Prop where
  sound : Sound A Xr
  echo : Echo .outer d
  final (p : ℋ (X 4)) (i : Ev (p ∈ tube 1)) :
    H.Bd (-200) (tape 2 g p - tape 2 Region.exterior.sun p)

/-- Segment to compare. Unit initial frequency. -/
structure Probe (A : ℋ Atmosphere) (g : ℋ GField) (d a b : ℋ ℝ) (z : ℋ (Ray.Phase 3))
    (a₀ b₀ : ℝ) (z₀ : Ray.Phase 3) : Prop extends FinalAir A g d where
  ca : Cv (a - d) a₀
  cb : Cv (b - d) b₀
  cz : Cv z z₀
  unit : Ev (Ray.freq z = 1)
  seg : Ev (Ray.Segment g a b z (tube 1))

variable {A : ℋ Atmosphere} {g : ℋ GField} {d : ℋ ℝ} {z : ℋ (Ray.Phase 3)}
  {a₀ b₀ : ℝ} {z₀ : Ray.Phase 3}
local notation "endpt" => (trail g a z b)
local notation "stationary" => (trail S a z b)
local notation "limit" => (trail F a₀ z₀ b₀)

namespace FinalAir
variable (h : FinalAir A g d)
include h

lemma medium (p : ℋ (X 4)) (i : Ev (p ∈ tube 1)) (temp : Ev (TemporalAt 2 g p)) :
    Medium A Xr g p :=
  Medium.of_tape (h.sound.good _ i) temp (by decide) (h.final p i)

lemma metric_gap (p : ℋ (X 4)) (i : Ev (p ∈ tube 1)) :
    Cv (g p - S p) 0 := by
  have d := (h.final p i).coord ⟨[], by simp⟩
  change H.Bd _ (g p - Region.exterior.sun p) at d
  rw [cv_zero_iff]
  vdom [d, (h.sound.good p i).near]

end FinalAir

namespace Probe
variable (h : Probe A g d a b z a₀ b₀ z₀)
include h

lemma sub {s : ℝ} (i : Mid a b t) (c : Cv (t - d) s) : Probe A g d a t z a₀ s z₀ :=
  { h with cb := c, seg := (h.seg.and i).mono fun ⟨h, i⟩ => h.mono i }

lemma shorter (i : Mid a b t) :
    ∃ s ∈ uIcc a₀ b₀, Probe A g d a t z a₀ s z₀ :=
  let ⟨s, j, c⟩ := i.cv h.ca h.cb
  ⟨s, j, h.sub i c⟩

lemma start : Probe A g d a a z a₀ a₀ z₀ := h.sub .left h.ca
lemma freq : Ray.freq z₀ = 1 := unit_freq h.cz h.unit

lemma short : ordinary.Dom (b - a) 1 := by vdom [h.ca.dom, h.cb.dom]
lemma passage : Passage A Xr g (tube 1) a b z := Passage.make h.sound h.seg h.medium

lemma inside : Ev ((endpt).pt ∈ tube 1) := h.seg.mono fun seg => seg.stays _ right_mem_uIcc
lemma medium_end : Medium A Xr g (endpt).pt := h.passage.medium .right

variable [Stage]

lemma quiet : Quiet A Xr a b (trail g a z) :=
  h.passage.cruise.outer (by decide) h.short

lemma trim : Trim endpt :=
  h.quiet.trim (Trim.unit (by simpa [trail, Node.freq] using h.unit))

lemma frame : Frame A Xr endpt := ⟨h.medium_end.good, h.trim⟩

lemma shadow : Cv ((stationary).z - (endpt).z) 0 := by
  have s := h.quiet.shadow h.start.trim
  simp only [trail, Ray.flow_self] at s
  change ¬ K.Lo 0 (endpt - stationary) at s
  have c : Cv (stationary - endpt) 0 := cv_zero_iff.mpr (by vdom [s])
  exact c.snd_nhds

lemma flows (s u : ℋ ℝ) : Ev (Ray.Flows S 0 s u z) :=
  Stage.wide_flows h.unit _ _

lemma frozen_run :
    Ray.Segment F a₀ b₀ z₀ (tube 1) ∧
    CvJet 1 (fun q => Ray.flow S 0 q.1 q.2.1 q.2.2) (a, b, z)
      (fun q => Ray.flow F 0 q.1 q.2.1 q.2.2) (a₀, b₀, z₀) := by
  refine h.echo.freeze_ray h.ca h.cb h.cz h.unit (fun u m => ?_)
  obtain ⟨_, _, q⟩ := h.shorter m
  obtain ⟨y, j, p⟩ := exists_cv_mem (ball_compact 1) q.inside
  refine ⟨y, j, ?_⟩
  change Cv (trail g a z u).z.1 y at p
  simpa only [Prod.fst_sub, sub_add_cancel, Prod.fst_zero, zero_add] using! q.shadow.fst_nhds.add p

lemma run_cv : Cv (endpt).z (limit).z := by
  have s : Cv (stationary).z (limit).z := h.frozen_run.2.val
  simpa using! s.sub h.shadow

lemma tube_lim : (limit).x ∈ ball 1 :=
  h.frozen_run.1.stays _ right_mem_uIcc

lemma limit_ok : RayOK F limit := h.frozen_run.1.flows.good
lemma scene_ok : Ev (RayOK S endpt) := (Stage.lit Xr h.trim).ok
lemma stationary_ok : Ev (RayOK S stationary) :=
  (h.flows a b).mono fun f => f.good

lemma scene_jet : CvJet 2 S (endpt).pt F (limit).pt :=
  h.echo.jet h.cb h.run_cv.fst_nhds h.tube_lim

lemma vec_cv : CvJet 1 (vec S) stationary (vec F) limit :=
  ray_vec_cv h.stationary_ok h.limit_ok h.frozen_run.2.val.snd_nhds
    (h.echo.jet h.cb h.frozen_run.2.val.fst_nhds h.tube_lim)

lemma lit : Lit g endpt := h.medium_end.lit h.trim
lemma ok : Ev (RayOK g endpt) := h.lit.ok

lemma velocity_cv : Cv (V g endpt) (V F limit) := by
  have v : Cv (g (endpt).pt) (F (limit).pt) := by
    simpa using! (h.metric_gap _ h.inside).add h.scene_jet.val
  exact Cv.post (v.prodMk_nhds h.run_cv.snd_nhds)
    (Seed.V_reg h.limit_ok.seed_ok).continuousAt

lemma encounter (gen : (b₀, Ray.dflow F a₀ b₀ z₀) ∈ horSet .outer h₀) :
    Encounter A g endpt := by
  have d := h.echo.generator h.cb h.run_cv.fst_nhds (limit).p h.limit_ok.seed_ok.2 gen
  refine ⟨h.medium_end, h.final _ h.inside, h.trim, d.1, ?_⟩
  have v : Cv (exteriorGen (endpt).pt) (V F limit) := d.2
  simpa using! h.velocity_cv.sub v

lemma vec_bend : Cv (𝒟 (A.bend Xr) endpt (vec g endpt)) (vec F limit) := by
  have r := h.frame.bend_ray ((h.medium_end.vec_near h.trim).mono (by norm_num))
  have := Stage.ladder'
  have q := h.frame.quiet (h.quiet.off .right)
  have c : Cv (𝒟 (A.bend Xr) endpt (vec g endpt) - vec S endpt) 0 :=
    cv_zero_iff.mpr (by dominance +defeq only [r, q])
  simpa using! c.add (ray_vec_cv h.scene_ok h.limit_ok h.run_cv.snd_nhds h.scene_jet).val

end Probe

variable [Stage]

lemma FinalAir.rayCmp (h : FinalAir A g d) : RayCmp g d F := by
  constructor
  · intro t t₀ x x₀ c p i
    have j := h.echo.jet c p (p.mem_closed (ball_compact 1).isClosed i)
    change CvJet 2 S _ _ _ at j
    simpa using! (h.metric_gap (X.cons t x) i).add j.val
  · intro a b a₀ b₀ z z₀ ca cb cz n seg
    have p : Probe A g d a b z a₀ b₀ z₀ := ⟨h, ca, cb, cz, n, seg⟩
    exact ⟨p.frozen_run.1,
      Cv.post p.run_cv (Ray.dir_reg p.limit_ok.snd_ne).continuousAt,
      (freq_cv p.run_cv).div (freq_cv cz) (by rw [p.freq]; norm_num)⟩

def Rides (a₀ b₀ : ℝ) (z₀ : Ray.Phase 3) : Prop :=
  ∀ s ∈ uIcc a₀ b₀, (s, Ray.dflow F a₀ s z₀) ∈ horSet .outer h₀

namespace Probe
open Scan.Extensions
variable (h : Probe A g d a b z a₀ b₀ z₀)
include h
local notation "x" => (trail g a z)

lemma matrix_gap (e : Encounter A g endpt) (clear : Ev (A.width (endpt).pt = 1)) :
    Cv (𝒟 (vec g) endpt - 𝒟 (vec S) stationary) 0 := by
  have j := e.clear h.scene_jet clear
  have c := ray_vec_cv h.ok h.limit_ok h.run_cv.snd_nhds j
  simpa using! (c.fderiv_cv le_rfl).sub (h.vec_cv.fderiv_cv le_rfl)

lemma point_deriv (i : Mid a b t) :
    Ev (HasDerivAt (fun t => (x t).pt) (V g (x t)) t) := by
  obtain ⟨_, _, q⟩ := h.shorter i
  evt [h.passage.trail_deriv i, q.ok] with d o
  rw [← o.vec_pt]
  exact d.node_pt

variable (ride : Rides a₀ b₀ z₀)
include ride

lemma meet (i : Mid a b t) : Encounter A g (x t) :=
  let ⟨_, j, q⟩ := h.shorter i
  q.encounter (ride _ j)

lemma pair (i : Mid a b t) (j : Mid a b u) (sm : Ev (|t - u| ≤ span)) :
    K.g.Dom (t - u) (A.width (x u).pt + A.width (x t).pt) := by
  by_cases same : Ev (t = u)
  · vdom [same]
  obtain ⟨_, _, pt⟩ := h.shorter i
  obtain ⟨s₀, _, pu⟩ := h.shorter j
  have := Stage.ladder'
  have ne := Ev.not_iff.mpr same
  have dt : ¬ K.Lo 0 (t - u) := by dominance only [sm]

  let v₀ := V F (trail F a₀ z₀ s₀)
  have sec : Cv ((t - u)⁻¹ • ((x t).pt - (x u).pt)) v₀ := by
    refine tendsto_pi_nhds.mpr fun n => ?_
    let f : ℋ (ℝ → ℝ) := fun s => (x s).pt n
    have df {s : ℋ ℝ} (k : Mid u t s) : Ev (HasDerivAt f (V g (x s) n) s) :=
      (h.point_deriv (j.sub i k)).mono fun h =>
        (ContinuousLinearMap.proj n : X 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h
    have m : Mobile u t f := fun _ k => (df k).mono fun d => d.differentiableAt
    obtain ⟨s, k, e⟩ := m.scalar
    have ds : Cv (s - u) 0 := cv_zero_iff.mpr (by vdom [dt, k.mem])
    have cs : Cv (s - d) s₀ := by simpa only [sub_add_sub_cancel, zero_add] using! ds.add pu.cb
    refine (tendsto_pi_nhds.mp (h.sub (j.sub i k) cs).velocity_cv n).congr' ?_
    evt [e, df k, ne] with e d ne
    change _ = (t - u)⁻¹ * (f t - f u)
    rw [e, inv_mul_cancel_left₀ (sub_ne_zero.mpr ne), d.deriv]

  have eu := h.meet ride j
  refine (h.sound.pair pu.inside pt.inside eu.cross (h.meet ride i).cross ?_ ⟨?_, ?_⟩ :)
  · have e : Ev ((x t).pt - (x u).pt = (t - u) • ((t - u)⁻¹ • ((x t).pt - (x u).pt))) :=
      ne.mono fun n => (smul_inv_smul₀ (sub_ne_zero.mpr n) _).symm
    evrw [e]
    dominance +defeq only [dt, sec.dom]
  · change Ev (|t - u| ≤ _)
    dominance only [sm, H.pow_mag 0]
  · simpa only [sub_add_sub_cancel, v₀, sub_self, add_zero] using!
      (sec.sub pu.velocity_cv).add eu.gen

lemma bill : Bill a b (fun t => A.tariff (x t).pt) :=
  tariff_bill h.short (fun i => (h.meet ride i).cost.width) (fun i j => h.pair ride i j)

end Probe

/-! ## First variation -/

section
omit [Epoch] [Stage]

/-- Linearized solution, varying initial phase space datum. -/
def string (g : GField) (a : ℝ) (z w : Ray.Phase 3) : Route :=
  fun t => (0, 𝒟 (Ray.flow g 0 a t) z w)

def variation (g : GField) (a b : ℝ) (z : Ray.Phase 3) (i : Node) (db : ℝ) : Node :=
  (db, 𝒟 (fun q => Ray.flow g 0 q.1 q.2.1 q.2.2) (a, b, z) (i.t, db, i.z))

/-- Initial variation after removing the motion in time. -/
def pluck (g : GField) (a : ℝ) (z : Ray.Phase 3) (i : Node) : Ray.Phase 3 :=
  i.z - i.t • Ray.rhs g 0 a z

variable {g : GField} {a t : ℝ} {z : Ray.Phase 3}

lemma string_start (w : Ray.Phase 3) : string g a z w a = (0, w) := by
  rw [string, show Ray.flow g 0 a a = id from funext fun _ => Ray.flow_self, fderiv_id]
  rfl

lemma pluck_eq (i : Node) : ((0, pluck g a z i) : Node) = i - i.t • vec g (a, z) := by
  refine Prod.ext ?_ rfl
  change (0 : ℝ) = i.t - i.t * 1
  ring

lemma variation_eq (f : Ray.Flows g 0 a t z) (i : Node) (dt : ℝ) :
    variation g a t z i dt = dt • vec g (trail g a z t) + string g a z (pluck g a z i) t := by
  rw [variation, f.fderiv_all]
  refine Prod.ext ?_ rfl
  change dt = dt * 1 + 0
  ring

lemma vec_space (o : RayOK g (t, z)) (w : Ray.Phase 3) :
    𝒟 (vec g) (t, z) (0, w) = (0, 𝒟 (Ray.rhs g 0 t) z w) := by
  obtain ⟨p, e, d⟩ := exists_arc z w
  subst z
  have r : CAt 1 (Ray.rhs g 0 t) (p 0) :=
    o.reg_rhs.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have dp : HasDerivAt (fun t' => (t, p t')) (0, w) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk d
  exact (o.vec_reg.arc dp rfl).unique
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (r.arc d rfl))

lemma string_linear (f : Ray.Flows g 0 a t z) (w : Ray.Phase 3) :
    Linearized g (trail g a z) (string g a z w) t := by
  refine ⟨f.good, (hasDerivAt_id' t).prodMk f.hasDerivAt, ?_⟩
  rw [trail, string, vec_space (z := Ray.flow _ _ _ _ _) f.good]
  exact (hasDerivAt_const t (0 : ℝ)).prodMk (f.deriv_fderiv_apply w)

end

namespace Probe
variable (h : Probe A g d a b z a₀ b₀ z₀)
include h

lemma stationary_string (w₀ : Ray.Phase 3) :
    Cv (string S a z w₀ b) (string F a₀ z₀ w₀ b₀) :=
  cv_const.prodMk_nhds (Cv.clm_apply (h.frozen_run.2.right.right.fderiv_cv le_rfl) cv_const)

/-- Variation comparison via the shear. -/
lemma string_cmp (ride : Rides a₀ b₀ z₀)
    {w : ℋ (Ray.Phase 3)} {w₀ : Ray.Phase 3}
    (ini : Cv (𝒟 (A.bend Xr) (a, z) (0, w)) (0, w₀)) :
    Cv (𝒟 (A.bend Xr) endpt (string g a z w b)) (string F a₀ z₀ w₀ b₀) := by
  rw [(h.meet ride .right).bend_cv]
  let f : ℋ Route := A.slide g (trail g a z) (string g a z w)
  let l : ℋ Route := string S a z w₀
  let L : ℋ (ℝ → Node →L[ℝ] Node) := fun t => 𝒟 (vec S) (trail S a z t)
  have start : Cv (f a) (0, w₀) :=
    (h.meet ride .left).bend_cv.mp (by simpa only [trail, string_start, Ray.flow_self])
  have lin {t : ℋ ℝ} (i : Mid a b t) :
      Ev (Linearized g (trail g a z) (string g a z w) t) :=
    (h.passage.flows i).mono fun r => string_linear r w
  have cmp : Cv (f b - l b) 0 := by
    apply (h.bill ride).cv (L := L)
    · exact fun i => (h.meet ride i).one_le
    · intro t i
      obtain ⟨_, _, q⟩ := h.shorter i
      exact ⟨(q.stationary_string w₀).dom, (q.vec_cv.fderiv_cv le_rfl).dom⟩
    · intro t i
      exact (h.meet ride i).diff (lin i)
    · intro t _
      exact (h.flows a t).mono fun r => (string_linear r w₀).var
    · intro t i
      obtain ⟨_, _, q⟩ := h.shorter i
      exact (h.meet ride i).residual (lin i) (L t) (q.vec_cv.fderiv_cv le_rfl).dom
        (q.matrix_gap (h.meet ride i))
    · simpa only [l, string_start, sub_self] using! start.sub (cv_const (a := ((0 : ℝ), w₀)))
  simpa only [l, sub_add_cancel, zero_add] using! cmp.add (h.stationary_string w₀)

lemma start_frame : Frame A Xr (a, z) := by
  simpa only [trail, Ray.flow_self] using h.start.frame

/-- Add varying start and end times. -/
lemma var_cmp (ride : Rides a₀ b₀ z₀)
    {i : ℋ Node} {i₀ : Node} {db : ℋ ℝ} {db₀ : ℝ}
    (cb : Cv db db₀)
    (ini : Cv (𝒟 (A.bend Xr) (a, z) i) i₀) :
    Cv (𝒟 (A.bend Xr) endpt (variation g a b z i db))
      (variation F a₀ b₀ z₀ i₀ db₀) := by
  have ca : Cv i.t i₀.t :=
    Cv.congr_ev ini.fst_nhds ((h.start_frame.bend_jet i).mono fun j => congrFun j.1 0)
  have start : Cv (𝒟 (A.bend Xr) (a, z) (0, pluck g a z i)) (0, pluck F a₀ z₀ i₀) := by
    simp only [pluck_eq, map_sub, map_smul]
    apply ini.sub (ca.smul _)
    simpa only [trail, Ray.flow_self] using! h.start.vec_bend
  rw [variation_eq h.frozen_run.1.flows]
  apply Cv.congr_ev ((cb.smul h.vec_bend).add (h.string_cmp ride start))
  evt [h.passage.flows .right] with f
  rw [variation_eq f, map_add, map_smul]

end Probe
end

/-! ## Angular correction -/
open StableAttractors.Extensions

open Ep Atmosphere Cyl _root_.Filter Topology
local notation "R" => (Region.exterior)

lemma Node.open_ok {x : Node} (o : x.ok) : ∀ᶠ y in 𝓝 x, y.ok :=
  (continuous_len.comp continuous_snd.snd).continuousAt.eventually (lt_mem_nhds o.pos)

section
variable {g : GField} {x : Node} {b : ℝ} (f : Ray.Flows g 0 x.t b x.z)
  {p : ℝ → Node} {q : ℝ → ℝ} {i : Node} {j : ℝ}
include f

omit f in
lemma arc_tuple (dp : HasDerivAt p i 0) (dq : HasDerivAt q j 0) :
    HasDerivAt (fun s => ((p s).t, q s, (p s).z)) (i.t, j, i.z) 0 :=
  dp.fst_val.prodMk (dq.prodMk dp.snd_val)

lemma arc_end (dp : HasDerivAt p i 0) (dq : HasDerivAt q j 0) (ep : p 0 = x) (eq : q 0 = b) :
    HasDerivAt (fun s => trail g (p s).t (p s).z (q s)) (variation g x.t b x.z i j) 0 :=
  dq.prodMk (f.reg.arc (arc_tuple dp dq) (by simp only [ep, eq]))

lemma arc_dir (dp : HasDerivAt p i 0) (dq : HasDerivAt q j 0) (ep : p 0 = x) (eq : q 0 = b) :
    HasDerivAt (fun s => (trail g (p s).t (p s).z (q s)).unit)
      (j, dflowVar g x.t b x.z i.t j i.z) 0 := by
  have d : CAt 1 (fun a => Ray.dflow g a.1 a.2.1 a.2.2) (x.t, b, x.z) :=
    ((Ray.dir_reg f.good.snd_ne).lower le_top).comp (x.t, b, x.z) f.reg
  exact dq.prodMk (d.arc (arc_tuple dp dq) (by simp only [ep, eq]))

lemma variation_dir (i : Node) (j : ℝ) :
    𝒟 Ray.dir (trail g x.t x.z b).z (variation g x.t b x.z i j).z =
    dflowVar g x.t b x.z i.t j i.z := by
  obtain ⟨p, ep, dp⟩ := exists_arc x i
  obtain ⟨q, eq, dq⟩ := exists_arc b j
  have d : CAt 1 Ray.dir (trail g x.t x.z b).z := (Ray.dir_reg f.good.snd_ne).lower le_top
  exact (d.arc (arc_end f dp dq ep eq).snd_val (by rw [ep, eq])).unique
    (arc_dir f dp dq ep eq).snd_val

end

variable [Epoch]

def Atmosphere.correction [Cur] (A : Atmosphere) : Corr :=
  fun x => (A.bend R x).p

structure Turns [Cur] (A : Atmosphere) (x : Node) : Prop where
  ok : x.ok
  C : CAt 1 (A.bend R) x
  works : (A.bend R x).ok

section

variable [Cur] {A : Atmosphere} {x : Node}
local notation "B" => (A.bend R)
local notation "act" => (Corr.act A.correction)

lemma act_eq (ok : x.ok) :
    act x = Ray.dir (B x).z := by
  change Ray.dir (B (x.dil x.freq⁻¹)).z = _
  rw [bend_dil _ _ (inv_pos.mpr ok.pos)]
  exact Ray.dir_dil (inv_pos.mpr ok.pos) _

lemma Turns.dirC (h : Turns A x) : CAt 1 Ray.dir (B x).z :=
  (Ray.dir_reg (Node.ok_iff.mp h.works)).lower le_top

lemma Turns.actC (h : Turns A x) : CAt 1 act x :=
  (h.dirC.comp x h.C.snd).congr_of_eventuallyEq
    ((Node.open_ok h.ok).mono fun _ o => act_eq o)

lemma Turns.project (h : Turns A x) (i : Node) :
    𝒟 act x i = 𝒟 Ray.dir (B x).z (𝒟 B x i).z := by
  obtain ⟨p, e, d⟩ := exists_arc x i
  subst x
  have dB := (h.C.arc d rfl).snd_val
  exact (h.actC.arc d rfl).unique <|
    (h.dirC.arc dB rfl).congr_of_eventuallyEq
      ((d.continuousAt.eventually (Node.open_ok h.ok)).mono fun _ o => act_eq o)

/-- Lift an input variation by allowing a radial change. We keep the
length of the bent momentum fixed along the lifted arc. -/
lemma Turns.lift (h : Turns A x) (i : Node) :
    ∃ (p u : ℝ → Node) (j : Node), p 0 = x ∧ HasDerivAt p i 0 ∧ u 0 = x ∧ HasDerivAt u j 0 ∧
      𝒟 B x j = (i.t, Ray.dil (B x).freq (𝒟 act x i)) ∧
      ∀ᶠ s in 𝓝 0, ∃ r : ℝ, 0 < r ∧ u s = (p s).dil r := by
  obtain ⟨p, e, d⟩ := exists_arc x i
  subst x
  let m := (B (p 0)).freq
  let r := fun s => m / (B (p s)).freq
  let u := fun s => (p s).dil (r s)
  have pos : 0 < m := h.works
  have r0 : r 0 = 1 := div_self pos.ne'
  have e : u 0 = p 0 := by simp [u, r0, Node.dil, Ray.dil_one]
  have dp := d.differentiableAt
  have dr : DifferentiableAt ℝ r 0 :=
    differentiableAt_const _ |>.div
      (((Ray.freq_reg (Node.ok_iff.mp h.works)).diff le_top).comp 0
        (f := fun s => (B (p s)).z) (h.C.diff1.comp 0 (f := p) dp).snd)
      pos.ne'
  have du : DifferentiableAt ℝ u 0 :=
    dp.fst.prodMk (dp.snd.fst.prodMk (dr.smul dp.snd.snd))
  have rp : ∀ᶠ s in 𝓝 0, 0 < r s := dr.continuousAt.eventually (lt_mem_nhds (by rw [r0]; norm_num))
  refine ⟨p, u, _, rfl, d, e, du.hasDerivAt, ?_, rp.mono (fun _ a => ⟨_, a, rfl⟩)⟩
  have a := h.actC.arc d rfl
  have k : HasDerivAt (fun s => ((p s).t, Ray.dil m (act (p s))))
      (i.t, Ray.dil m (𝒟 act (p 0) i)) 0 :=
    d.fst_val.prodMk (a.fst_val.prodMk (a.snd_val.const_smul m))
  apply (h.C.arc du.hasDerivAt e).unique (k.congr_of_eventuallyEq ?_)
  filter_upwards [rp, d.continuousAt.eventually (Node.open_ok h.ok)] with s pos o
  rw [act_eq o, Ray.dir, ← Ray.dil_mul]
  dsimp only [u]
  rw [bend_dil _ _ pos]
  simp only [r, div_eq_mul_inv]
  rfl

variable {g : GField} {b : ℝ}
local notation "y" => (trail g x.t x.z b)

lemma project_end (f : Ray.Flows g 0 x.t b x.z)
    (h : Turns A x) (v : Turns A y) (w : Turns A (y).unit)
    (i : Node) (db : ℝ) :
    ∃ j : Node,
      𝒟 B x j = (i.t, Ray.dil (B x).freq (𝒟 act x i)) ∧
      𝒟 act (y).unit (db, dflowVar g x.t b x.z i.t db i.z) =
        𝒟 Ray.dir (B y).z (𝒟 B y (variation g x.t b x.z j db)).z := by
  obtain ⟨p, u, j, ep, dp, eu, du, m, n⟩ := h.lift i
  obtain ⟨q, eq, dq⟩ := exists_arc b db
  refine ⟨j, m, ?_⟩
  rw [← v.project]
  apply (w.actC.arc (arc_dir f dp dq ep eq) (by simp only [ep, eq])).unique
  apply (v.actC.arc (arc_end f du dq eu eq) (by rw [eu, eq])).congr_of_eventuallyEq
  have go : ∀ᶠ s in 𝓝 0, Ray.Flows g 0 (p s).t (q s) (p s).z :=
    (arc_tuple dp dq).continuousAt.eventually
      (by simp only [ep, eq]; exact f.eventually)
  filter_upwards [n, go] with s r fs
  obtain ⟨r, pos, e⟩ := r
  rw [e]
  let z := Ray.flow g 0 (p s).t (q s) (p s).z
  have m' : Ray.dir (Ray.dir z) = Ray.dir z := Ray.dir_dil (inv_pos.mpr fs.freq_pos) z
  change act (q s, Ray.dir z) =
    act (q s, Ray.flow g 0 (p s).t (q s) (Ray.dil r (p s).z))
  rw [fs.flow_dil pos]
  simp only [Corr.act, m', Ray.dir_dil pos]
  rfl

end

variable {A : ℋ Atmosphere} {g : ℋ GField} {d a b : ℋ ℝ} {z : ℋ (Ray.Phase 3)}
  {a₀ b₀ : ℝ} {z₀ : Ray.Phase 3} {x : ℋ Node}

local notation "B" => (A.bend R)
local notation "act" => (Corr.act A.correction)

lemma Frame.turns (h : Frame A R x) : Ev (Turns A x) := by
  evt [h.trim.ok, h.bend_reg 1 le_top, h.bend_trim.ok]
  exact ⟨by assumption, by assumption, by assumption⟩

lemma Frame.unit (h : Frame A R x) : Frame A R x.unit :=
  ⟨h.toGood, Trim.unit (h.trim.ok.mono fun o => Ray.freq_dir (Node.ok_iff.mp o))⟩

lemma Frame.phase (h : Frame A R x) (c : Cv x.z z₀) :
    Cv (B x).z z₀ := by
  have d : Cv (B x - x) 0 := cv_zero_iff.mpr (by vdom [h.bend_close])
  simpa using! d.snd_nhds.add c

namespace Atmosphere.Sound

lemma period (s : Sound A R) : Ev (Corr.Periodic A.correction Δ) := by
  evt [s.echo rfl] with e
  intro t z
  rw [Atmosphere.correction, Atmosphere.correction, bend_p, bend_p]
  have pt : Node.pt (t + Δ, z) = Node.pt (t, z) + X.cons Δ 0 := by
    unfold Node.pt Ray.event
    rw [← X.cons_add, add_zero]
  unfold ψ chip speed V E seed
  rw [pt, e.1 _, e.2.1 _, e.2.2 _]

lemma regular (s : Sound A R) (n : ℕ) : Ev (Corr.Regular n A.correction) := by
  simp only [Corr.Regular, Ev.forall_iff, Ev.imp_iff]
  intro t z u i
  have f : Frame A R (t, z) := ⟨s.good _ i, Trim.unit u⟩
  evt [f.bend_reg n le_top, f.bend_trim.ok] with c o
  exact ⟨c.snd.snd, Node.ok_iff.mp o⟩

lemma initial [Stage] (s : Sound A R) (c : Cv z z₀)
    (unit : Ev (Ray.freq z = 1)) (i : Ev (z.1 ∈ ball 1)) :
    Cv (act (a, z)) z₀ ∧
    ∀ {v : ℋ (X 3)} {v₀}, Cv v v₀ →
      Cv (𝒟 act (a, z) (0, 0, v)) (𝒟 Ray.dir z₀ (0, v₀)) := by
  have f : Frame A R (a, z) := ⟨s.good _ i, Trim.unit unit⟩
  have fr := unit_freq c unit
  have r := Ray.dir_reg (Ray.freq_pos.mp (by rw [fr]; norm_num))
  have j := CvJet.fixed r (f.phase c)
  constructor
  · have eq : Ray.dir z₀ = z₀ := by rw [Ray.dir, fr, inv_one, Ray.dil_one]
    have cv : Cv (act (a, z)) (Ray.dir z₀) :=
      j.val.congr_ev (f.turns.mono fun h => (act_eq h.ok).symm)
    rwa [eq] at cv
  intro v v₀ cv
  let u : ℋ Node := (0, 0, v)
  have e : Ev (u.pt = 0) := Ev.all (by intro; exact X.cons_zero_zero)
  have d := f.nearly_vertical (u := u) (by vdom [e]) (by change H.Bd _ v; vdom [cv.dom])
  have m : Cv (𝒟 B (a, z) u - u) 0 := cv_zero_iff.mpr (by
    vdom [node_sub (𝒟 B (a, z) u) u, f.bend_jet u, d, tail (𝒟 (A.ψ R) (a, z) u)])
  have cu : Cv (𝒟 B (a, z) u).z (0, v₀) := by
    simpa using! m.snd_nhds.add (show Cv u.z (0, v₀) from cv_const.prodMk_nhds cv)
  exact (Cv.clm_apply (j.fderiv_cv le_top) cu).congr_ev
    (f.turns.mono fun h => (h.project u).symm)

end Atmosphere.Sound

local notation "F" => (flatStation.G Side.outer)

variable [Stage]

/-- Dehomogenize: from the variation comparison with frequency
we deduce the projectivized one. -/
lemma Probe.angular (h : Probe A g d a b z a₀ b₀ z₀)
    (ride : Rides a₀ b₀ z₀)
    {i : ℋ Node} {i₀ : Node} {db : ℋ ℝ} {db₀ : ℝ}
    (ca : Cv i.t i₀.t) (cb : Cv db db₀)
    (ini : Cv (𝒟 act (a, z) i) i₀.z) :
    Cv (𝒟 act (trail g a z b).unit (db, dflowVar g a b z i.t db i.z))
      (dflowVar F a₀ b₀ z₀ i₀.t db₀ i₀.z) := by
  have m := h.start_frame
  have freq : Cv (B (a, z)).freq 1 := h.freq ▸ freq_cv (m.phase h.cz)
  have p := ((h.passage.flows .right).and (m.turns.and
    (h.frame.turns.and h.frame.unit.turns))).mono fun ⟨f, t, v, o⟩ =>
      project_end (x := (a, z)) f t v o i db
  simp only [Ev.exists_iff, Ev.and_iff] at p
  obtain ⟨j, q, e⟩ := p
  have cv : Cv (Ray.dil (B (a, z)).freq (𝒟 act (a, z) i)) i₀.z := by
    simpa using! ini.fst_nhds.prodMk_nhds (freq.smul ini.snd_nhds)
  have r := h.var_cmp ride (i := j) (i₀ := i₀) cb
    (Cv.congr_ev (ca.prodMk_nhds cv) (q.mono fun q => q.symm))
  have D := (CvJet.fixed (Ray.dir_reg h.limit_ok.snd_ne) (h.frame.phase h.run_cv)).fderiv_cv le_top
  rw [← variation_dir (x := (a₀, z₀)) h.frozen_run.1.flows]
  exact (D.clm_apply r.snd_nhds).congr_ev (e.mono fun e => e.symm)

theorem FinalAir.cmp (h : FinalAir A g d) :
    WeakCmp g A.correction d F (horSet .outer (flatStation.H .outer)) where
  toRayCmp := h.rayCmp
  corr _ c u i := h.sound.initial c u i
  linear := by
    intro t u t₀ u₀ z z₀ ca cb cz unit seg ride dt du dt₀ du₀ dz dz₀ p q r
    have test : Probe A g d t u z t₀ u₀ z₀ := ⟨h, ca, cb, cz, unit, seg⟩
    exact test.angular ride (i := (dt, dz)) (i₀ := (dt₀, dz₀)) p q r

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
