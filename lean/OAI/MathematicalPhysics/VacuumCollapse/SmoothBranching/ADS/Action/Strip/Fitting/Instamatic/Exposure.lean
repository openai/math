module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionStripFittingWheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Photographing the strip

Begins the verification of launch calibration (cf. ADS Y and `Plate.Calibration`).
Given a seed and the strip estimates, consider a photo-location
`(t, θ, χ)` in the film ring. Its image in launch spacetime, through
the *gauged* seed, is quite close to a reference point, determined by
the slipped sheet. The cost allowance for screen comparisons here is
`p.ε`, following the pulse.

First we do the launch side: the reference point can actually
replace that image for reading off the time derivative of the launch
pulse. Thus when in the calibration integral we ultimately replace
the radius by the slipped optical parameter, we get a clean match to
the launch density integral.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Fitting.Instamatic

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

open Set Filter
open Ultra Years WGeo Canvas CEFE Align Launch Soft.Geo Front.Plate
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Launch.Price
sb_fix_matrix

attribute [local price_def] dew

structure Photo where
  t : ℝ
  θ : V 3
  χ : ℝ

def Photo.X (p : Photo) := spoke p.t p.θ p.χ

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [Arenas] [Seed]
variable [Voyage] [Shot]

section
variable [UIdx]

/-- Seed launch map. -/
def κ := read (seam control)

/-- Pulse metric. -/
def pulse := launch control - arena.fill

/-- The macroscopic read interval. -/
def exposure := Icc (time 1) (time 2)

def roll := Icc (0.8*r0) (1.2*r0)

/-- Optical launch density integration interval. -/
def burst := Icc (-(r0 / 20)) (r0 / 20)

def lip (t : ℝ) (θ : V 3) := rim (slide control) t θ

def allowance (v : ℝ) := m ^ (0.8:ℝ) + m / (m + |v|)

namespace Photo

def U (p : Photo) := lip p.t p.θ - p.χ

def W (p : Photo) := m + |p.U|

def ε (p : Photo) := allowance p.U

/-- Reference image in launch. -/
def Y (p : Photo) := tx p.t ((p.t - p.U) • p.θ)

/-- Actual image in launch. -/
def Z (p : Photo) := κ p.X

/-- Comparison image through the alignment map. -/
def A (p : Photo) := stand.map p.X

end Photo

/-- Small scales for the comparison.

* `grain` absorbs the small smooth prices including inverse powers of M losses.
* Spatial displacements (chart and image) will cost `smudge`.
* Error in first screen comparison (seed vs pulse at actual image) will cost
  `ε * blur`, tiny even in budget `strap`.
* Then there are weaker errors to replace the image.
-/
def grain := m ^ (0.9:ℝ)
def smudge := M ^ (0.25:ℝ)
def blur := M ^ (0.1:ℝ)

end

structure Direction (t : Hy ℝ) (θ : Hy (V 3)) : Prop where
  play : Playing control
  time : Ev (t ∈ exposure)
  unit : Ev (rad θ = 1)

structure Negative (p : Hy Photo) : Prop extends Direction p.t p.θ where
  radius : Ev (p.χ ∈ roll)

attribute [local price_def] grain smudge blur

-- Fixed assumptions for these internal lemmas.

set_option linter.unusedSectionVars false
variable [RM.Primitive]
  [Sparse] [StageOK] [Match] [Basic] [Ribbon] [PortAPI] [Fitup]
  [StandsAPI] [ArenaAPI] [DeckBase] [DeckPrice] [LightBase]
  [Theory] [Canvas.EmptyAPI] [Screen.API]

variable {p : Hy Photo}

lemma grain_to_blur : grain ≲[strap] blur := by price []

lemma little : smudge ≺[strap] blur := by price [MSmall]

lemma blur_tiny : blur ≺[strap] 1 := by price [MSmall]

lemma grain_cash : m ≺[rope] grain := by price [mSmall]

lemma rates (p : Hy Photo) :
    Ev (0 < m ∧ p.W = m + |p.U| ∧ p.ε = m ^ (0.8:ℝ) + m/p.W) :=
  .of_forall ⟨m_pos, rfl, rfl⟩

lemma ε_cap (p : Hy Photo) : p.ε ≲[coin] 1 := by price [rates p]

lemma grain_low (p : Hy Photo) : grain ≺[rope] p.ε := by price [rates p, mSmall]

lemma absorbs (p : Hy Photo) : grain ≺[strap] blur * p.ε := by
  price [grain_low p, strapRope, MPay]

lemma edge_size : edgeTime ≲[coin] smudge := by
  have : Years.alpha ≤ 1/2 := by unfold Years.alpha; price []
  unfold edgeTime Years.N
  price [this]

lemma snug [UIdx] : exposure ⊆ Ioo (time (-1)) (time 6) :=
  Icc_subset_Ioo (time_mono (by norm_num)) (time_mono (by norm_num))

lemma snug_span [UIdx] : exposure ⊆ Strip.span :=
  Icc_subset_Icc (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num))

lemma roll_collar [UIdx] : roll ⊆ collar :=
  Icc_subset_Icc (by linarith only [r0_pos]) (by linarith only [r0_pos])

namespace Direction
variable {t : Hy ℝ} {θ : Hy (V 3)} (h : Direction t θ)
include h

lemma folds : Folds control := Ribbon.folds h.play

lemma unit_cost {b : Budget} : ‖θ‖ ≲[b] 1 := by
  aprice [h.unit, show Ev (‖θ‖ ≤ rad θ) from .of_forall (norm_le_rad _)]

lemma frame_time : Ev (r0 ≤ t ∧ t ≤ r0 + 2*r2) :=
  h.time.mono fun ht => ⟨le_trans (by unfold Strip.time; linarith only [r2_pos]) ht.1, ht.2⟩

lemma slide_fee : slide control t θ ≲[rope] m := by
  have hs : ‖slide control t θ‖ ≲[rope] m := (h.folds.slip t θ).val
  aprice [hs]

lemma shift : t - lip t θ ≲[coin] smudge := by
  have he : Ev (t - lip t θ = edgeTime + slide control t θ) :=
    .of_forall (by intro; unfold lip rim; ring)
  price [he, edge_size, h.slide_fee, MPay, mSmall]

lemma radius_close : Ev (|lip t θ - r0| ≤ r0/100) := by
  have hn : Ev (|t - lip t θ| ≤ r0/200 ∧ 2*r2 ≤ r0/200) := by
    price [h.shift, r0Pay, MSmall, coinStrap]
  filter_upwards [hn, h.frame_time] with i hn ht
  rw [abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp hn.1
  constructor <;> linarith only [hl, hu, ht.1, ht.2, hn.2, r0_pos]

end Direction

/-! ## Prices furnished by the strip -/

namespace Negative
variable (h : Negative p)
include h

lemma χ_pos : Ev (0 < p.χ) :=
  h.radius.mono fun h => by linarith only [h.1, r0_pos]

lemma χ_dist : Ev (ρ p.X = p.χ) :=
  (h.unit.and h.χ_pos).mono fun z => spoke_rad z.1 z.2.le p.t

lemma χ_mid : Ev (p.χ < π/4) := by price [h.radius.right, Real.pi_pos]

lemma spanX : Ev (p.X ∈ plate span) :=
  ((h.time.and h.χ_dist).and h.χ_mid).mono fun z =>
    ⟨snug_span z.1.1, z.1.2.trans_le (z.2.le.trans (by linarith only [Real.pi_pos]))⟩

lemma sampleX : Sample p.X :=
  sample (h.spanX.mono fun h => matFabric last (spanMat h))

lemma port : Ev (Strip.Window control) :=
  (PortAPI.window.and h.play.mem).mono fun z => z.1 _ z.2

lemma smooth_map : Ev (ContDiff ℝ ∞ κ) :=
  h.port.mono fun h => contDiff_iff_contDiffAt.mpr fun _ => cd_read (h.smooth _)

lemma smooth_A : Ev (ContDiffAt ℝ ∞ stand.map p.X) :=
  h.sampleX.good.mono fun h => h.near_map.self_of_nhds

lemma fitup :
    Ev (jnorm 1 (κ - stand.map) p.X ≤ grain ∧
      |Launch.u p.Z - p.U| ≤ r2 ^ (0.8:ℝ) * p.W ∧
      ∀ v : V 3, p.θ ⬝ᵥ v = 0 → ‖v‖ ≤ 1 →
        ‖fderiv ℝ (fderiv ℝ (κ - stand.map)) p.X up (vecT 0 v)‖ ≤
        M ^ (0.2:ℝ) * p.ε) := by
  filter_upwards [Fitup.estimates, h.play.mem, h.time, h.unit, h.radius] with i hf hq ht hu hr
  obtain ⟨h₁, h₂, h₃⟩ := hf control hq p.t ht p.θ hu p.χ hr
  refine ⟨h₁, h₂, fun v hv hn => (h₃ v hv hn).trans ?_⟩
  unfold Photo.ε allowance
  rw [add_comm]
  rfl

lemma twins : JetAt coin 1 grain (κ - stand.map) p.X :=
  .of_bound (.refl _) (((h.smooth_map.and h.smooth_A).and h.fitup).mono fun z =>
    ⟨(z.1.1.contDiffAt.sub z.1.2).of_le (by decide), z.2.1⟩)

lemma move : JetAt coin 1 smudge (κ - id) p.X :=
  ((h.twins.mono (show grain ≲[coin] smudge by price [])).add
    (h.sampleX.map_fee.mono (by price []) 1)).congr
      (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma A_cost : ‖p.A - p.X‖ ≲[coin] smudge :=
  h.sampleX.map_fee.val.trans (by price [])

lemma Z_cost : ‖p.Z - p.X‖ ≲[coin] smudge :=
  h.move.val

lemma Y_cost : ‖p.Y - p.X‖ ≲[coin] smudge := by
  have hv : AllJetAt coin 1 (fun _ : ℝ => vecT 0 p.θ) 0 :=
    ((AllJetAt.zero (F := ℝ)).prodMk (.const h.toDirection.unit_cost)).map joinT
  have he : Ev (p.Y - p.X = (p.t - lip p.t p.θ) • vecT 0 p.θ) :=
    .of_forall (by
      intro
      have hm : p.Y = spoke p.t p.θ (p.t - p.U) := by
        funext i
        cases i using Fin.cases <;> simp [Photo.Y, spoke, vecT_succ]
      rw [hm, Photo.X, spoke_diff, Photo.U]
      congr 1
      ring)
  have he' := he.mono fun e => (congrArg (‖·‖) e).trans (norm_smul ..)
  aprice [he', h.toDirection.shift, hv.val]

lemma launch_radius : Ev (0 < p.t - p.U) := by
  have hd : Ev (|p.t - lip p.t p.θ| < p.χ) := by
    price [h.toDirection.shift, h.radius.left, r0Pay, coinStrap, MSmall]
  filter_upwards [hd] with i hd
  unfold Photo.U
  linarith only [(abs_lt.mp hd).1]

lemma uY : Ev (Launch.u p.Y = p.U) :=
  (h.launch_radius.and h.unit).mono fun z => by
    rw [Launch.u, Photo.Y, tx_zero, sp_tx, rad_smul, z.2, abs_of_pos z.1, mul_one, sub_sub_cancel]

end Negative

/-- Launch or yard points near our photo location. -/
structure PatchAt (p : Hy Photo) (x : Hy (V 4)) : Prop where
  neg : Negative p
  cost : ‖x - p.X‖ ≲[coin] smudge

/-- ... also near in retarded parameter, relative to pulse width. -/
structure Tracks (p : Hy Photo) (x : Hy (V 4)) : Prop extends PatchAt p x where
  ret : Ev (|Launch.u x - p.U| ≤ p.W / 2)

namespace Negative
variable (h : Negative p)
include h

lemma here : PatchAt p p.X :=
  ⟨h, by simp; aprice []⟩

lemma align : PatchAt p p.A :=
  ⟨h, h.A_cost⟩

lemma tracksY : Tracks p p.Y :=
  ⟨⟨h, h.Y_cost⟩, by aprice [h.uY, rates p]⟩

lemma tracksZ : Tracks p p.Z :=
  ⟨⟨h, h.Z_cost⟩, by price [h.fitup.right.left, rates p]⟩

end Negative

namespace PatchAt
variable {x : Hy (V 4)} (h : PatchAt p x)
include h

lemma thru {y z : Hy (V 4)} (hy : PatchAt p y) (hz : Ev (z ∈ segment ℝ x y)) :
    PatchAt p z := by
  have he : Ev (‖z-p.X‖ ≤ max ‖x-p.X‖ ‖y-p.X‖) :=
    hz.mono fun hz => (by
      simp only [←dist_eq_norm]
      exact (convex_closedBall ..).segment_subset
        (Metric.mem_closedBall.mpr (le_max_left ..))
        (Metric.mem_closedBall.mpr (le_max_right ..)) hz)
  exact ⟨h.neg, by aprice [he, h.cost, hy.cost]⟩

lemma tight : Ev (‖x - p.X‖ ≤ r2) := by price [h.cost, coinStrap, MSmall, r2Pay]

lemma annulus : Ev (ρ x ∈ collar) := by
  filter_upwards [h.tight, h.neg.χ_dist, h.neg.radius,
    show Ev (r2 < r0/100) by price []] with i h he hr hs
  have hd := abs_le.mp (ρ_sub x p.X)
  rw [he] at hd
  constructor <;> linarith only [hr.1, hr.2, h, hd.1, hd.2, hs, r0_pos]

lemma inner : Ev (ρ x < π/2) := by price [h.annulus.right, Real.pi_pos]

lemma sample : Sample x := by
  filter_upwards [h.tight, h.neg.time, h.inner] with i h ht hi
  have hd := abs_le.mp ((eye_le _).trans h)
  change -r2 ≤ x 0 - p.t ∧ _ at hd
  have h₂ : x 0 - p.t ≤ r2 := hd.2
  unfold exposure time at ht
  refine ⟨?_, hi.le⟩
  unfold easel time
  constructor <;> linarith only [ht.1, ht.2, hd.1, h₂, r2_pos]

lemma short : Ev (x ∈ Align.short) :=
  (deck_light h.sample.deck).mono fun z => ⟨z.1.trans (by linarith only [r0_pos]), z.2⟩

lemma launch_here : Launch.Here coin x :=
  ⟨(h.sample.deck.and Launch.deck_subset).mono (fun z => z.2 z.1), r0Pay⟩

lemma fill_fee : AllJetAt coin 1 arena.fill x :=
  h.sample.empty_fee.fitAfter
    (((ArenaAPI.alignment .cap).fill_close h.short).mono_budget (Budget.base_le coin)
      |>.mono (by price []))

lemma pulse_con : Launch.Con coin grain pulse x := by
  have he : Ev (light (Launch.amp control) =ᶠ[𝓝 x] 0) := by
    filter_upwards [LightBase.inner, deck_light h.sample.deck, h.annulus] with i hi hx ha
    exact hi _ _ hx (ha.2.trans (by linarith only [r0_pos]))
  refine ((DeckPrice.price (h.neg.play.mem.and h.sample.deck)).mono
    (by price [h.neg.play.slack_fee, grain_cash])).congr ?_
  refine he.mono fun h => h.mono fun _ e => ?_
  rw [Pi.sub_apply, e, Pi.zero_apply, sub_zero, pulse]

lemma pulse_size : ‖pulse x‖ ≲[coin] grain :=
  h.pulse_con.val

lemma pulse_cd : Ev (ContDiffAt ℝ ∞ pulse x) := by
  filter_upwards [DeckBase.valid, h.neg.play.mem, h.sample.deck, h.short,
    (ArenaAPI.alignment .cap).fill_basic] with i hv hc hx hs hf
  exact (hv _ hc x hx).near_cd.self_of_nhds.sub (hf _ hs).near_cd.self_of_nhds

/-- Far ring off pulse (on launch deck). -/
lemma pulse_far (ha : 1 ≲[coin] |Launch.u x|) :
    AllJetAt coin grain pulse x :=
  h.pulse_con.ordinary h.launch_here
    ⟨h.launch_here.w_bound, by
      aprice [ha, show Ev (|Launch.u x| ≤ w x) from .of_forall (abs_u_le_w _)]⟩

end PatchAt

namespace Tracks
variable {x : Hy (V 4)} (h : Tracks p x)
include h

lemma wide : p.W ≲[coin] Launch.w x := by
  have he : Ev (p.W ≤ 4*Launch.w x) := by
    filter_upwards [h.ret, (rates p)] with i h r
    have h' := abs_sub_le p.U (Launch.u x) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at h'
    linarith only [h, h', r.2.1, abs_u_le_w x, m_le_w x]
  aprice [he, rates p]

lemma d_pulse : Launch.Con coin p.ε (fderiv ℝ pulse) x := by
  by_cases hcore : Ev (|Launch.u x| ≤ r1^2)
  · have hc : Launch.Con coin m pulse x :=
      DeckPrice.strip (h.neg.play.mem.and (h.toPatchAt.sample.deck.and hcore))
    exact (hc.fderiv h.toPatchAt.launch_here).mono (by price [rates p, h.wide])
  · have hw : 1 ≲[coin] w x := by
      have hv : Ev (r1^2 ≤ w x) :=
        (ev_not.mpr hcore).mono fun h => (le_of_not_ge h).trans (abs_u_le_w _)
      price [hv, r1Pay]
    exact (h.toPatchAt.pulse_con.fderiv h.toPatchAt.launch_here).mono
      (by price [hw, grain_low p])

end Tracks

lemma Negative.ref_d_far (h : Negative p) (hout : Ev (p.U ∉ burst)) :
    ‖fderiv ℝ pulse p.Y‖ ≲[coin] grain := by
  refine (h.tracksY.toPatchAt.pulse_far ?_).fderiv.val
  have hu : Ev (r0/20 < |Launch.u p.Y|) :=
    (hout.and h.uY).mono fun z => by rw [z.2]; exact lt_of_not_ge (z.1 <| abs_le.mp ·)
  price [hu, r0Pay]

/-! ## Interpolating the image in retarded coordinates

The path is traversed in an interval of size `grainTime`, and along
this accelerated path the pulse gradient still has its conormal price.
-/

section
variable [UIdx]

def grainTime := r2 ^ (0.7:ℝ)

/-- Cross from reference to image. -/
def sidePath (p : Photo) (s : ℝ) :=
  space p.Y + (s / grainTime) • (space p.Z - space p.Y)

def slotPath (p : Photo) (s : ℝ) :=
  p.U + (s / grainTime) * (Launch.u p.Z - p.U)

def expose (p : Photo) (s : ℝ) :=
  vecT (slotPath p s + rad (sidePath p s)) (sidePath p s)

lemma join_bound (a : ℝ) (v : V 3) :
    ‖joinT (a, v)‖ ≤ ‖joinT‖ * max |a| ‖v‖ :=
  joinT.le_opNorm _

lemma u_expose (p : Photo) (s : ℝ) : Launch.u (expose p s) = slotPath p s := by
  change expose p s 0 - rad (space (expose p s)) = _
  rw [expose, vecT_zero, space_vecT, add_sub_cancel_right]

lemma vec_all (x : V 4) : vecT (Launch.u x + rad (space x)) (space x) = x := by
  change vecT (x 0 - rad (space x) + _) _ = _
  rw [sub_add_cancel]
  funext i
  cases i using Fin.cases
  · rfl
  · rw [vecT_succ]; rfl

end

attribute [local price_def] grainTime

lemma forward : Ev (0 < grainTime) := by price []

namespace Negative
variable (h : Negative p)
include h

lemma ports : Ev (expose p 0 = p.Y ∧ expose p grainTime = p.Z) :=
  (h.uY.and forward).mono fun z => by
    simp only [expose, slotPath, sidePath, ←z.1, zero_div, zero_mul, zero_smul, add_zero,
      div_self z.2.ne', one_mul, one_smul, add_sub_cancel, vec_all, and_self]

lemma crossing : ‖p.Z - p.Y‖ ≲[coin] smudge := by
  have he : Ev (‖p.Z - p.Y‖ ≤ ‖p.Z-p.X‖ + ‖p.Y-p.X‖) :=
    .of_forall (by intro; rw [norm_sub_rev p.Y p.X]; exact norm_sub_le_norm_sub_add_norm_sub ..)
  aprice [he, h.Z_cost, h.Y_cost]

lemma side_cost : ‖space p.Z - space p.Y‖ ≲[coin] smudge := by
  have he : Ev (‖space p.Z - space p.Y‖ ≤ ‖p.Z-p.Y‖) := .of_forall (side_le (p.Z-p.Y))
  aprice [he, h.crossing]

lemma slot_cost : Launch.u p.Z - p.U ≲[coin] smudge := by
  have he : Ev (|Launch.u p.Z - p.U| ≤ 3*‖p.Z-p.Y‖) :=
    h.uY.mono fun e => by
      have h₁ := eye_le (p.Z-p.Y)
      rw [Pi.sub_apply] at h₁
      rw [←e, Launch.u, Launch.u, sub_sub_sub_comm]
      exact (abs_sub ..).trans ((add_le_add h₁ (ρ_sub _ _)).trans (by linarith only))
  aprice [he, h.crossing]

variable {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 grainTime))
include hs

lemma path_tracks : Tracks p (expose p s) := by
  have hu : slotPath p s - p.U ≲[coin] smudge := by
    simp only [slotPath, add_sub_cancel_left]
    aprice [hs.left, hs.right, forward, h.slot_cost]
  have hv : ‖sidePath p s - space p.Y‖ ≲[coin] smudge := by
    simp only [sidePath, add_sub_cancel_left, norm_smul]
    aprice [hs.left, hs.right, forward, h.side_cost]
  have he : Ev (‖expose p s-p.X‖ ≤ ‖joinT‖ *
      max |(slotPath p s - p.U) + (rad (sidePath p s) - rad (space p.Y))|
        ‖sidePath p s - space p.Y‖ + ‖p.Y-p.X‖) :=
    h.uY.mono fun e => by
      refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add ?_ le_rfl)
      have eq : expose p s-p.Y = joinT ((slotPath p s - p.U) + (rad (sidePath p s) -
          rad (space p.Y)), sidePath p s - space p.Y) := by
        rw [sub_add_sub_comm, ←e]
        change _ = joinT ((slotPath p s + rad (sidePath p s), sidePath p s) -
          (Launch.u p.Y + rad (space p.Y), space p.Y))
        rw [map_sub]
        exact congrArg (_ - ·) (vec_all _).symm
      rw [eq]
      exact join_bound ..
  have hr : Ev (|rad (sidePath p s) - rad (space p.Y)| ≤
      √3*‖sidePath p s - space p.Y‖) :=
    .of_forall (by
      intro
      exact (abs_rad_sub_rad_le ..).trans (by simpa using rad_le (sidePath p s - space p.Y)))
  refine ⟨⟨h, by aprice [hu, hv, he, hr, h.Y_cost]⟩, ?_⟩
  filter_upwards [hs, forward, h.tracksZ.ret] with i hs ht hr
  rw [u_expose, slotPath, add_sub_cancel_left, abs_mul, abs_of_nonneg (div_nonneg hs.1 ht.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ht).mpr hs.2)).trans hr

lemma slot_fee : AllJetAt coin p.W (slotPath p) s := by
  have hj := (AllJetAt.id (show ‖s‖ ≲[coin] 1 by price [hs.left, hs.right])).fitMod
    (.const (show ‖grainTime⁻¹ * (Launch.u p.Z - p.U)‖ ≲[coin] p.W by
      price [h.fitup.right.left, rates p]))
  exact ((AllJetAt.const (show ‖p.U‖ ≲[coin] p.W by price [rates p])).add hj).fitAll fun _ => by
    rw [slotPath, div_eq_mul_inv, mul_assoc]
    rfl

lemma path_fee : AllJetAt coin 1 (expose p) s := by
  have ht := h.path_tracks hs
  have hy := h.tracksY.toPatchAt
  have hw := ht.wide.trans ht.toPatchAt.launch_here.w_bound
  have hyd : Ev (‖space p.Y‖ ≤ ρ p.Y) := .of_forall (norm_le_rad _)
  have hd : AllJetAt coin 1 (sidePath p) s := by
    have hs' := AllJetAt.id (show ‖s‖ ≲[coin] 1 by price [hs.left, hs.right])
    have hn : ‖grainTime⁻¹ • (space p.Z - space p.Y)‖ ≲[coin] 1 := by
      simp only [norm_smul]; price [h.side_cost]
    exact ((AllJetAt.const (c := space p.Y) (by price [hyd, hy.annulus.right])).add
      (hs'.fitMod (.const hn))).fitAll fun _ => by rw [sidePath, div_eq_mul_inv, mul_smul]
  have hr : Ev (rad (sidePath p s) ∈ collar) :=
    ht.toPatchAt.annulus.mono fun h => by rwa [ρ, expose, space_vecT] at h
  have he : rad (sidePath p s) ≐[coin] 1 := by price [hr.left, hr.right, r0Pay]
  exact ((((h.slot_fee hs).mono hw).add (hd.comp_left (fun _ => radJet he.2 he.1))).prodMk
    hd).map joinT

lemma path_d : AllJetAt coin p.ε (fderiv ℝ pulse ∘ expose p) s :=
  (h.path_tracks hs).d_pulse.comp (h.path_fee hs) (.of_forall rfl) fun _ =>
    ((h.slot_fee hs).mono (h.path_tracks hs).wide).fitAll (u_expose p)

omit hs

lemma swap_d :
    ‖fderiv ℝ pulse p.Z - fderiv ℝ pulse p.Y‖ ≲[coin] p.ε * grainTime := by
  have hz : AllJetAt coin grainTime (fun _ : ℝ => grainTime - (0 : ℝ)) 0 :=
    .const (by aprice [])
  have hh := hz.comp_sub (.const (by price [])) .zero fun _ hs =>
    h.path_d ((hs.and forward).mono fun z => by
      have hs' := z.1
      rw [segment_symm, segment_eq_Icc z.2.le] at hs'
      exact hs')
  exact .trans (.of_ev_eq (h.ports.mono fun z => by rw [←z.2, ←z.1]; rfl)) hh.val

end Negative

end

/-! ## Screen panel and rotation -/

open Matrix

section

def hook : Mat 4 3 := Matrix.of fun i j => if i = j.succ then 1 else 0

def panel (θ : V 3) := hook * scrProj θ

def crop (θ : V 3) (B : Mat 3 3) :=
  B - (B.trace / 2) • scrProj θ

lemma crop_screen (θ : V 3) (g : Mat 4 4) :
    crop θ (pull g (panel θ)) = scrTF θ g := by
  have he : pull g hook = g.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [pull, Matrix.mul_apply, hook]
  have hp : (scrProj θ)ᵀ = scrProj θ := by
    rw [scrProj, transpose_sub, transpose_one, transpose_vecMulVec]
  rw [panel, pull_mul, he, pull, hp]
  rfl

lemma panel_vec (θ v : V 3) :
    panel θ *ᵥ v = vecT 0 (scrProj θ *ᵥ v) := by
  rw [panel, ←mulVec_mulVec]
  generalize scrProj θ *ᵥ v = w
  funext i
  cases i using Fin.cases <;>
    simp [mulVec, dotProduct, hook, vecT_succ, Ne.symm (Fin.succ_ne_zero _)]

lemma crop_smul (θ : V 3) (r : ℝ) (B : Mat 3 3) :
    crop θ (r • B) = r • crop θ B := by
  rw [crop, crop, smul_sub, smul_smul, trace_smul, smul_eq_mul, mul_div_assoc]

lemma trace_spin {O : Mat 3 3} (ho : Oᵀ * O = 1) (B : Mat 3 3) :
    (pull B O).trace = B.trace := by
  rw [pull, trace_mul_cycle, mul_eq_one_comm.mp ho, Matrix.one_mul]

lemma sq_trace (B : Mat 3 3) : scrSq B = (B * Bᵀ).trace := by
  simp [scrSq, trace, Matrix.mul_apply, sq]

lemma sq_spin {O : Mat 3 3} (ho : Oᵀ * O = 1) (B : Mat 3 3) :
    scrSq (pull B O) = scrSq B := by
  have he : pull B O * (pull B O)ᵀ = pull (B*Bᵀ) O := by
    simp only [pull, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [←Matrix.mul_assoc O, mul_eq_one_comm.mp ho, Matrix.one_mul]
  rw [sq_trace, sq_trace, he, trace_spin ho]

lemma sq_smul (r : ℝ) (B : Mat 3 3) : scrSq (r • B) = r ^ 2 * scrSq B := by
  simp [scrSq, mul_pow, Finset.mul_sum]

variable {θ : V 3} {O : Mat 3 3}

lemma screen_transverse (h : rad θ = 1) (v : V 3) :
    θ ⬝ᵥ (scrProj θ *ᵥ v) = 0 := by
  rw [scrProj, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, rad_eq_one.mp h, smul_eq_mul, mul_one, sub_self]

lemma commute_proj (ho : Oᵀ * O = 1) (hu : O *ᵥ θ = θ) :
    scrProj θ * O = O * scrProj θ := by
  have hv : θ ᵥ* O = θ := by
    rw [←mulVec_transpose]
    exact (congrArg (Oᵀ *ᵥ ·) hu.symm).trans (by rw [mulVec_mulVec, ho, one_mulVec])
  rw [scrProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    vecMulVec_mul, mul_vecMulVec, hv, hu]

lemma crop_spin (ho : Oᵀ * O = 1) (hu : O *ᵥ θ = θ) (B : Mat 3 3) :
    crop θ (pull B O) = pull (crop θ B) O := by
  have hp : pull (scrProj θ) O = scrProj θ := by
    rw [pull, Matrix.mul_assoc, commute_proj ho hu, ←Matrix.mul_assoc, ho, Matrix.one_mul]
  rw [crop, crop, trace_spin ho, sub_pull, smul_pull, hp]

lemma screen_polar_sq (x : V 4) (hd : dir (space x) = θ) (h : rad θ = 1) (g : Mat 4 4) :
    scrSq (scrTF θ (pull g (ESU.expJac x))) =
      Real.sinc (ρ x) ^ 4 * scrSq (scrTF θ g) := by
  let O := S3.rotate (S3.exp ((1/2:ℝ) • space x))
  have ho : Oᵀ * O = 1 := S3.rotate_transpose_mul _
  have hu : O *ᵥ θ = θ := hd ▸ S3.rotate_exp_dir _ _
  have he : ESU.expJac x * panel θ = Real.sinc (ρ x) • (panel θ * O) := by
    apply ext_of_mulVec_single
    intro i
    rw [smul_mulVec, ←mulVec_mulVec, ←mulVec_mulVec, panel_vec, panel_vec,
      mulVec_mulVec, commute_proj ho hu, ←mulVec_mulVec,
      ESU.expJac_eq, ESU.spatialBlock_mulVec_vecT, S3.expJac_ortho
        (by rw [hd];exact screen_transverse h _)]
    funext j
    cases j using Fin.cases
    · simp
    · simp [vecT_succ, O, ρ]
  rw [←crop_screen, ←pull_mul, he, pull_smul, pull_mul, crop_smul, crop_spin ho hu,
    crop_screen, sq_smul, sq_spin ho, ←pow_mul]

end

/-! ## Film prices at order zero and one -/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b c : Budget} {A B : Hy ℝ} {a d : Hy E} {y : Hy F}

lemma toContinuous [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}
    (hl : IsBilinearMap ℝ L) :
    ∃ Q : E →L[ℝ] F →L[ℝ] G, L = fun x y => Q x y :=
  ⟨(LinearMap.toContinuousLinearMap.toLinearMap.comp hl.toLinearMap).toContinuousLinearMap, rfl⟩

def Shade (b : Budget) (A : Hy ℝ) (a : Hy E) : Prop := ‖a‖ ≲[b] A

namespace Shade

set_option linter.unusedSectionVars false

lemma val (h : Shade b A a) : ‖a‖ ≲[b] A := h

lemma mono (h : Shade b A a) (hm : A ≲[b] B) : Shade b B a := h.val.trans hm

lemma widen (h : Shade b A a) (hc : b ≤ c) : Shade c A a := by
  unfold Shade; aprice [h.val, hc]

lemma cash (h : Shade b A a) (hm : A ≺[b] B) : Shade c B a := by
  unfold Shade; aprice [h.val, hm]

lemma congr (h : Shade b A a) (e : Ev (d = a)) : Shade b A d :=
  (Budget.Bound.of_ev_eq (e.mono fun e => congrArg (‖·‖) e)).trans h.val

lemma eq (h : Shade b A a) (e : ∀ [UIdx], d = a) : Shade b A d := h.congr (.of_forall e)

lemma const (d : E) : Shade b 1 d := Budget.Bound.const _

lemma add (ha : Shade b A a) (hd : Shade b A d) : Shade b A (a+d) := by
  unfold Shade
  aprice [ha.val, hd.val, show Ev (‖a+d‖ ≤ ‖a‖ + ‖d‖) from .of_forall (norm_add_le ..)]

lemma neg (ha : Shade b A a) : Shade b A (-a) := by simpa [Shade] using ha.val

lemma sub (ha : Shade b A a) (hd : Shade b A d) : Shade b A (a-d) := by
  simp only [sub_eq_add_neg]
  exact ha.add hd.neg

lemma after (ha : Shade b A a) (hd : Shade b A (d-a)) : Shade b A d :=
  (hd.add ha).eq (sub_add_cancel ..).symm

lemma swap (ha : Shade b A (a-d)) : Shade b A (d-a) :=
  ha.neg.eq (neg_sub ..).symm

lemma link {e : Hy E} (ha : Shade b A (a-d)) (hd : Shade b A (d-e)) : Shade b A (a-e) :=
  (ha.add hd).eq (sub_add_sub_cancel ..).symm

lemma flat (ha : Shade b A a) : JetAt b 1 A (fun _ : ℝ => a) 0 := .const ha.val

lemma linear [FiniteDimensional ℝ E] {L : E → F} (ha : Shade b A a)
    (hl : IsLinearMap ℝ L) : Shade b A (L a) :=
  (ha.flat.map (hl.mk' _).toContinuousLinearMap).val

lemma bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}
    (ha : Shade b A a) (hy : Shade b B y) (hl : IsBilinearMap ℝ L) : Shade b (A*B) (L a y) := by
  obtain ⟨Q, rfl⟩ := toContinuous hl
  exact (ha.flat.bilinear Q hy.flat (.const _)).val

lemma call {L : Hy (E →L[ℝ] F)} (hl : Shade b A L) (ha : Shade b B a) :
    Shade b (A*B) (L a) :=
  (hl.flat.clm_apply ha.flat (.const _)).val

lemma apply {L : Hy (E →L[ℝ] F)} (hl : Shade b A L) (ha : Shade b 1 a) :
    Shade b A (L a) := (hl.call ha).mono (by aprice [])

lemma scale {r : Hy ℝ} (hr : Shade b A r) (ha : Shade b 1 a) :
    Shade b A (r • a) := by
  unfold Shade; simp only [norm_smul]; aprice [hr.val, ha.val]

end Shade

/-- Price of a temporal jet (order one). -/
def Striplet (b : Budget) (A : Hy ℝ) (f : Hy (ℝ → E)) :=
  JetAt b 1 A f 0

lemma Shade.line (ha : Shade b A a) : Striplet b A (fun _ => a) :=
  ha.flat

namespace Striplet
variable {f g : Hy (ℝ → E)}

lemma jet (h : Striplet b A f) : JetAt b 1 A f 0 := h

lemma mono (h : Striplet b A f) (hm : A ≲[b] B) : Striplet b B f := h.jet.mono hm

lemma widen (h : Striplet b A f) (hc : b ≤ c) : Striplet c A f := h.jet.mono_budget hc

lemma congr (h : Striplet b A f) (e : Ev (g =ᶠ[𝓝 0] f)) : Striplet b A g := h.jet.congr e

lemma at_all (h : Striplet b A f) (e : ∀ [UIdx], ∀ t, g t = f t) : Striplet b A g :=
  h.congr (.of_forall (.of_forall e))

lemma val (h : Striplet b A f) : Shade b A (f 0) := h.jet.val

lemma der (h : Striplet b A f) : Shade b A (deriv f 0) :=
  show Shade b A (fderiv ℝ f 0 1) from
    Shade.apply (JetAt.fderiv (k := 0) h.jet).val (.const _)

lemma of_der (hv : Shade b A (f 0)) (ha : Shade b A a)
    (hs : Ev (ContDiffAt ℝ ∞ f 0 ∧ HasDerivAt f a 0)) : Striplet b A f := by
  have hd : ‖fderiv ℝ f 0‖ ≲[b] A :=
    .trans (.of_ev_eq (hs.mono fun h => by rw [←norm_deriv_eq_norm_fderiv, h.2.deriv])) ha.val
  refine JetAt.of_hasFDerivAt
    (.of_order_zero (hs.mono fun h => h.1.fderiv_right (by decide)) hd) hv.val ?_
  exact hs.mono fun h => ((h.1.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually
    (by decide)).mono fun _ hd => (hd.differentiableAt (by decide)).hasFDerivAt

lemma add (h : Striplet b A f) (g' : Striplet b A g) : Striplet b A (f+g) := h.jet.add g'.jet

lemma neg (h : Striplet b A f) : Striplet b A (-f) := h.jet.neg

lemma sub (h : Striplet b A f) (g' : Striplet b A g) : Striplet b A (f-g) := h.jet.sub g'.jet

lemma after (h : Striplet b A f) (hd : Striplet b A (g-f)) : Striplet b A g :=
  (hd.add h).at_all fun _ => (sub_add_cancel ..).symm

lemma link {q : Hy (ℝ → E)} (h : Striplet b A (f-g)) (hd : Striplet b A (g-q)) :
    Striplet b A (f-q) :=
  (h.add hd).at_all fun _ => (sub_add_sub_cancel ..).symm

lemma linear [FiniteDimensional ℝ E] {L : E → F} (h : Striplet b A f)
    (hl : IsLinearMap ℝ L) : Striplet b A (L ∘ f) :=
  h.jet.map (hl.mk' _).toContinuousLinearMap

lemma bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : Hy (ℝ → F)} {L : E → F → G}
    (h : Striplet b A f) (g' : Striplet b B g) (hl : IsBilinearMap ℝ L) :
    Striplet b (A*B) (fun t => L (f t) (g t)) := by
  obtain ⟨Q, rfl⟩ := toContinuous hl
  exact h.jet.bilinear Q g'.jet (.const _)

lemma scale {r : Hy (ℝ → ℝ)} (hr : Striplet b A r) (h : Striplet b 1 f) :
    Striplet b A (fun t => r t • f t) :=
  (hr.jet.smul h.jet (.const _)).mono (by aprice [])

lemma shade {r : Hy (ℝ → ℝ)} (hr : Striplet b 1 r) (h : Striplet b A f) :
    Striplet b A (fun t => r t • f t) :=
  (hr.jet.smul h.jet (.const _)).mono (by aprice [])

end Striplet
end

section
variable {b : Budget} {A B : Hy ℝ} {m' n l : ℕ}

lemma mul_bilinear (m n l : ℕ) : IsBilinearMap ℝ (fun P : Mat m n => fun Q : Mat n l => P*Q) :=
  ⟨Matrix.add_mul, fun _ _ _ => Matrix.smul_mul .., Matrix.mul_add, fun _ _ _ => Matrix.mul_smul ..⟩

lemma transpose_linear (m n : ℕ) : IsLinearMap ℝ (fun P : Mat m n => Pᵀ) :=
  ⟨Matrix.transpose_add, Matrix.transpose_smul⟩

namespace Striplet
variable {P Q : Hy (ℝ → Mat m' n)} {R : Hy (ℝ → Mat n l)} {g : Hy (ℝ → Mat m' m')}

lemma tr (h : Striplet b A P) : Striplet b A (fun t => (P t)ᵀ) :=
  h.linear (transpose_linear ..)

lemma mm (h : Striplet b A P) (g' : Striplet b B R) : Striplet b (A*B) (fun t => P t * R t) :=
  h.bilinear g' (mul_bilinear ..)

lemma pull_fee (hg : Striplet b A g) (hp : Striplet b 1 P) :
    Striplet b A (fun t => pull (g t) (P t)) :=
  ((hp.tr.mm hg).mm hp).mono (by aprice [])

lemma pull_gap (hg : Striplet b A g) (hp : Striplet b 1 P) (hq : Striplet b 1 Q)
    (hd : Striplet b B (P-Q)) :
    Striplet b (A*B) (fun t => pull (g t) (P t) - pull (g t) (Q t)) :=
  ((((hd.tr.mm hg).mm hp).mono (by aprice [])).add
    (((hq.tr.mm hg).mm hd).mono (by aprice []))).at_all fun _ => by
      simp only [pull, Pi.sub_apply, Pi.add_apply, transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel

end Striplet

namespace Shade
variable {P : Hy (Mat m' n)} {R : Hy (Mat n l)} {g : Hy (Mat m' m')}

lemma tr (h : Shade b A P) : Shade b A Pᵀ := h.linear (transpose_linear ..)

lemma mm (h : Shade b A P) (g' : Shade b B R) : Shade b (A*B) (P*R) :=
  h.bilinear g' (mul_bilinear ..)

lemma mm1 (h : Shade b A P) (g' : Shade b 1 R) : Shade b A (P*R) :=
  (h.mm g').mono (by aprice [])

lemma mm0 (h : Shade b 1 P) (g' : Shade b A R) : Shade b A (P*R) :=
  (h.mm g').mono (by aprice [])

lemma pull_fee (hg : Shade b A g) (hp : Shade b 1 P) : Shade b A (pull g P) :=
  (hg.line.pull_fee hp.line).val

variable {θ : Hy (V 3)} {B₁ B₂ : Hy (Mat 3 3)} {D : Hy (Mat 4 4)}

lemma proj_fee (h : Shade b 1 θ) : Shade b 1 (scrProj θ) := by
  have he : IsBilinearMap ℝ (fun v w : V 3 => vecMulVec v w) := by
    constructor <;> intros <;> ext i j <;> simp [vecMulVec_apply] <;> ring
  exact (const _).sub ((h.bilinear h he).mono (by aprice []))

lemma panel_fee (h : Shade b 1 θ) : Shade b 1 (panel θ) :=
  (const _).mm1 h.proj_fee

lemma trace_fee (h : Shade b A B₁) : Shade b A B₁.trace :=
  h.linear ⟨trace_add, fun _ _ => trace_smul ..⟩

lemma crop_fee (h : Shade b 1 θ) (hf : Shade b A B₁) : Shade b A (crop θ B₁) :=
  hf.sub (.scale (by unfold Shade; aprice [hf.trace_fee.val]) h.proj_fee)

lemma screen_fee (h : Shade b 1 θ) (hf : Shade b A D) : Shade b A (scrTF θ D) :=
  (h.crop_fee (hf.pull_fee h.panel_fee)).eq (crop_screen ..).symm

lemma sq_fee (h : Shade b A B₁) : Shade b (A*A) (scrSq B₁) :=
  (h.mm h.tr).trace_fee.eq (sq_trace _)

lemma sq_gap (h : Shade b A B₁) (g : Shade b A B₂) (hd : Shade b B (B₁-B₂)) :
    Shade b (A*B) (scrSq B₁ - scrSq B₂) :=
  ((h.mm hd.tr).add ((hd.mm g.tr).mono (by aprice []))).trace_fee.eq (by
    intro
    rw [sq_trace, sq_trace, ←trace_sub, transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
      sub_add_sub_cancel])

end Shade

lemma crop_sub (θ : V 3) (P Q : Mat 3 3) : crop θ (P-Q) = crop θ P - crop θ Q := by
  rw [crop, crop, crop, trace_sub, sub_div, sub_smul]
  abel

lemma screen_sub (θ : V 3) (P Q : Mat 4 4) : scrTF θ (P-Q) = scrTF θ P - scrTF θ Q := by
  rw [←crop_screen, ←crop_screen, ←crop_screen, sub_pull, crop_sub]

end

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {A : Hy ℝ} {x y : Hy E} {p : E} {f : E → F}

lemma Shade.near (hx : Shade b A (x-p)) (hA : A ≺[b] 1) : Ultra.Near (𝓝 p) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  change Ev (dist x p < ε)
  simp only [dist_eq_norm]
  aprice [hx.val, hA, he]

lemma Shade.lip (hx : Shade b A (x-y)) (hf : ContDiffAt ℝ ∞ f p)
    (h : Ultra.Near (𝓝 p) x) (hy : Ultra.Near (𝓝 p) y) :
    Shade b A (f x - f y) := by
  obtain ⟨K, t, ht, hl⟩ := (hf.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
  have he : Ev (dist (f x) (f y) ≤ K * dist x y) :=
    ((h.mem ht).and (hy.mem ht)).mono fun z => hl.dist_le_mul _ z.1 _ z.2
  simp only [dist_eq_norm] at he
  unfold Shade
  aprice [he, hx.val]

end

/-! ## Near the empty screen -/

section

variable [Screen.API]
variable {S : Hy (Mat 4 4)} {θ : Hy (V 3)} {v : V 3} {z : Hy ℝ} {b : Budget} {A B : Hy ℝ}

/-- Compared to a reading on the fixed Cartesian frame. -/
lemma tf_fee {D : Hy (Mat 4 4)} (hd : Shade b B D)
    (hs : Shade b A (S-1)) (ha : A ≺[b] 1) (hu : Ultra.Near (𝓝 v) θ) :
    Shade b (A*B) (Screen.tf S θ D - scrTF θ D) := by
  let d : Hy (Mat 4 4) := ‖D‖⁻¹ • D
  have he : Ev (‖D‖ • d = D) := .of_forall (by
    intro
    by_cases h : D = 0
    · rw [h, norm_zero, zero_smul]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _)
  have hb : Ev (‖d‖ ≤ 1) := by
    simp only [d, norm_smul]
    aprice []
  obtain ⟨y, hy⟩ := exists_near_of_norm_le hb
  have hx : Shade b A ((S, θ, d) - (1, θ, d)) := by
    simpa [Shade, Prod.norm_def] using hs.val
  have hf : Shade b A (Screen.tf S θ d - Screen.tf 1 θ d) :=
    hx.lip (Screen.API.tf_smooth (Screen.API.regular_one v) y)
      ((hs.near ha).prodMk (hu.prodMk hy))
      ((Ultra.Near.const _).prodMk (hu.prodMk hy))
  have hc : Ev (Screen.tf S θ D - scrTF θ D = ‖D‖ • (Screen.tf S θ d - Screen.tf 1 θ d)) :=
    he.mono fun e => by
      rw [smul_sub, ←(Screen.API.tf_lin ..).map_smul, ←(Screen.API.tf_lin ..).map_smul,
        e, Screen.API.tf_one]
  refine Shade.congr ?_ hc
  simp only [Shade, norm_smul]
  aprice [hf.val, hd.val]

lemma weight_center (θ : V 3) : Screen.weightAt 1 1 θ = 2/bias := by
  have h := Screen.API.weight_one (S3.exp 0) θ
  simpa [Screen.weight, S3.z_exp] using h

lemma weight_fee (hs : Shade b A (S-1)) (ha : A ≺[b] 1) (hu : Ultra.Near (𝓝 v) θ)
    (hz : Shade b A (z-1)) :
    Ev (Screen.regular S θ ∧ 0 < Screen.weightAt z S θ) ∧
      Shade b A ((Screen.weightAt z S θ)⁻¹ - bias/2) := by
  have hr := (hs.near ha).prodMk hu
  have ht := (hz.near ha).prodMk hr
  have hp := Screen.API.regular_one v
  have hf := Screen.API.weightAt_smooth hp 1
  have he : 0 < Screen.weightAt 1 1 v := by
    rw [weight_center]
    exact div_pos (by norm_num) bias_pos
  refine ⟨(hr.open Screen.API.regular_open hp).and ((ht.map_nhds hf.continuousAt).ev_pos he), ?_⟩
  have hd : Shade b A ((z, S, θ) - (1, 1, θ)) := by
    simp [Shade, Prod.norm_def]
    aprice [hs.val, hz.val]
  refine (hd.lip (hf.inv he.ne') ht
    ((Ultra.Near.const _).prodMk ((Ultra.Near.const _).prodMk hu))).eq ?_
  intro
  simp only [Pi.inv_apply, weight_center, inv_div]

end

/-! ## Launch side of the photo -/

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [Arenas] [Seed]
variable [Voyage] [Shot]

section
variable [UIdx]

/-- The raw metric time gradient of the pulse. -/
def raw := pd 0 pulse

/-- Reference launch reading. -/
def Photo.ref (p : Photo) := scrTF p.θ (raw p.Y)

/-- Through actual image. -/
def Photo.real (p : Photo) := scrTF p.θ (raw p.Z)

omit [Stage] [Wave.Puffer] [Yard] [Stands] [Motives] [Seed] in
lemma raw_eq (x : V 4) : raw x = fderiv ℝ pulse x up := by
  have he : up = Pi.single 0 1 := by
    funext i
    cases i using Fin.cases <;> simp [up, vecT_succ]
  rw [he]
  rfl

end

-- Fixed assumptions for these internal lemmas.

set_option linter.unusedSectionVars false
variable [RM.Primitive]
  [Sparse] [StageOK] [Match] [Basic] [Ribbon] [PortAPI] [Fitup]
  [StandsAPI] [ArenaAPI] [DeckBase] [DeckPrice] [LightBase]
  [Theory] [Canvas.EmptyAPI] [Screen.API]
attribute [local price_def] grain smudge blur grainTime

namespace Negative
variable {p : Hy Photo} (h : Negative p)
include h

lemma θ_shade {b : Budget} : Shade b 1 p.θ := h.toDirection.unit_cost

lemma θ_near : ∃ v, Ultra.Near (𝓝 v) p.θ :=
  exists_near_of_norm_le (h.unit.mono fun e => (norm_le_rad _).trans e.le)

lemma rawZ : Shade coin p.ε (raw p.Z) := by
  have hd : Shade coin p.ε (fderiv ℝ pulse p.Z) := h.tracksZ.d_pulse.val
  exact (hd.apply (.const up)).eq (raw_eq _)

lemma rawY : Shade coin p.ε (raw p.Y) := by
  have hd : Shade coin p.ε (fderiv ℝ pulse p.Y) := h.tracksY.d_pulse.val
  exact (hd.apply (.const up)).eq (raw_eq _)

lemma real_fee : Shade coin p.ε p.real :=
  h.θ_shade.screen_fee h.rawZ

lemma ref_fee : Shade coin p.ε p.ref :=
  h.θ_shade.screen_fee h.rawY

lemma ref_far (hout : Ev (p.U ∉ burst)) : Shade coin grain p.ref :=
  h.θ_shade.screen_fee
    ((Shade.apply (h.ref_d_far hout) (.const up)).eq (raw_eq _))

lemma ref_swap : Shade coin (p.ε * grainTime) (p.real - p.ref) :=
  (h.θ_shade.screen_fee (Shade.apply h.swap_d (.const up))).eq (by
    intro
    rw [Photo.real, Photo.ref, raw_eq, raw_eq, _root_.sub_apply, screen_sub])

end Negative
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Fitting.Instamatic
