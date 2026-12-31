module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Estimates.GeometricEstimatesViaInterpolation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Addendum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Plate.Receipt
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.Analysis.AsymptoticField.DifferentiatedBounds
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus


open OAI.Analysis AsymptoticField Flow
open PlanarIsometry
open SeparatedParameters PotentialTheory.BiotSavart
open OAI.LinearAlgebra.CrossProduct OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped StandardScale NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ReferenceMotion

open HarmonicTransfer (FarApart)
open Cadence Ports JoinedLayer BufferedCylinder Material AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise FastCol Topology

/-!
## Read from the first RT session

* Leading field tiny, exterior variation decays, through parking:
  use crisp pieces on the actual winding.
* Positive work reserve on weight support across the whole day.
  This uses the RT excursion payout applied to particles and their
  tangents from parking. Before parking and after `tEnd` the gesture
  vanishes; in particular we get the result for **all** virtual
  paths, not just the one physically played.
-/

section
open HarmonicTransfer Metric

namespace Week

variable [Scale] [p : Params]

variable {t : 𝓡} {x : AsymptoticVector3} {i : ℕ}

lemma end_hours : tEnd ∈ hours :=
  Icc_subset_hours ⟨by norm_num [tEnd], (show tEnd ≤ 1 by norm_num [tEnd]).trans Slot.one_lt_last.le⟩

open Plate Day

section
wvariable Tock

lemma rt_time (ht : t ∈ Icc Page.launch tEnd) : t ∈ rtStage :=
  HyperfiniteJoining.Icc_subset_stage (Tock.launch ▸ ht)

wvariable FromRT Plate.OnScreen

lemma rt_match (ht : t ∈ rtStage) (h : t ∈ (LaunchDepth.Track.screen t1) 0) :
    LocalAgreement (play 0).layer (Tale.layer Final.season) t :=
  (scope_agrees OnScreen.actual.2 ⟨h, Tock.rt ht⟩).and (FromRT.shows.agrees ht)
    |>.mono fun _ e => e.1.trans e.2

end

section
wvariable Days

lemma launch_screen : Page.launch ∈ (LaunchDepth.Track.screen t1) 0 := by
  rw [Days.enter]
  exact launch_path (Nat.zero_le _)

lemma screen_rt (ht : t ∈ Icc Page.launch tEnd) : t ∈ (LaunchDepth.Track.screen t1) 0 ∩ Page.day :=
  Days.actual ⟨hours_ord.out launch_screen.1 end_hours ht, ht.1⟩

wvariable Dates GridOK

lemma launch_park : Page.launch < park := launch_page.trans_lt (Dates.launch_lt le_rfl)

lemma excursion_rt : Icc park tEnd ⊆ Icc Page.launch tEnd :=
  Icc_subset_Icc launch_park.le le_rfl

lemma excursion_common (hi : i ≤ t1.m) (ht : t ∈ Icc park tEnd) : t ∈ common i :=
  post_park hi (screen_rt (excursion_rt ht)).1.1 ht.1

lemma excursion_screen (hi : i ≤ t1.m) : Icc park tEnd ⊆ (LaunchDepth.Track.screen t1) i :=
  fun _ ht => (Days.card hi).common_subset (excursion_common hi ht)

section
wvariable Plate.OnScreen

abbrev parcel (i : ℕ) (x : AsymptoticVector3) (t : 𝓡) := y i (t, x)
abbrev field (i) := (play i).layer.current (play i).ambient

wvariable Tock FromRT

lemma excursion_base (hi : i ≤ t1.m) (ht : t ∈ Icc park tEnd) :
    (play i).layer.base t = (Tale.layer Final.season).base t :=
  (today_common hi (excursion_common hi ht)).agree.base.trans
    (FromRT.shows.agrees (rt_time (excursion_rt ht))).base

lemma excursion_field (hi : i ≤ t1.m) (ht : t ∈ Icc park tEnd) :
    field i t = (Tale.layer Final.season).current command t :=
  (today_common hi (excursion_common hi ht)).current.trans
    (FromRT.shows.flow (rt_time (excursion_rt ht)))

wvariable FarmLaw

lemma excursion_traj (hi : i ≤ t1.m) (hx : x ∈ work) :
    CTraj ((Tale.layer Final.season).current command) (parcel i x) (Icc park tEnd) := by
  have h := stroke (OnScreen.steps hi)
    (LaunchDepth.Track.open_screen t1 i).isOpen farm_region.isOpen hx
  exact (h.mono (excursion_screen hi)).congr_field fun _ ht => congrFun (excursion_field hi ht).symm _

end

/-! ### Crisp estimates -/

wvariable SeasonSet BufferedCylinder.Pieces Depth₁ DayOK FarApart

open BufferedCylinder.Deep

lemma crisp (ht : t ∈ Icc Page.launch park) :
    ∃ I i, Crisp (Tale.layer Final.season) command I i ∧ t ∈ I ∧
      d₁ 0 t ≤ draw i * Real.exp (p.S 270) := by
  have depth_eq (i) : R₁ i = Deep.draw i := by
    rw [R₁, ← Deep.draw_sq, Real.sqrt_sq (Deep.draw_pos _).le]
  have c := Pieces.whole SeasonSet.valid
  rw [launch_page] at ht
  rcases Deep.cover (HyperfiniteJoining.Icc_subset_stage ht) with h|⟨i, hi, h⟩
  · refine ⟨_, _, c.first, h, ?_⟩
    exact (Depth₁.line.ceiling (Nat.zero_le _) t).trans ((depth_eq _).trans_le
      (le_mul_of_one_le_right (draw_pos _).le (by tfast)))
  · refine ⟨_, _, c.next hi, h, ?_⟩
    have hi' : i < t1.m := hi
    apply (Depth₁.line.suffixBand (Nat.zero_le _) hi'.le
      (thicken_mono (by tfast) Icc_subset_Ici_self h)).trans
    rw [Depth₁.gear.step hi', depth_eq]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt GridOK.timed₁.mesh).trans
      (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, by tfast⟩)) (draw_pos _).le

wvariable Tock FromRT Plate.OnScreen

lemma exterior : Plate.Exterior where
  leading t ht x := by
    dsimp only
    have h : t ∈ Icc Page.launch tEnd := ⟨ht.1, ht.2.trans Dates.park_lt.le⟩
    obtain ⟨I, i, c, g, d⟩ := crisp ht
    have s : size i ≤ Real.exp (-p.B 240) / d₁ 0 t := by
      unfold size
      trop [d, draw_pos i, Depth₁.line.one_le (Nat.zero_le _) t]
    rw [(rt_match (rt_time h) (screen_rt h).1).base]
    have v : size i ^ 2 ≤ size i := by
      unfold size
      trop [one_le_draw i]
    exact ⟨(c.vel _ g x).trans (v.trans s), (c.jac _ g x).trans s⟩
  first_variation t ht x hx := by
    have h : t ∈ Icc Page.launch tEnd := ⟨ht.1, ht.2.trans Dates.park_lt.le⟩
    obtain ⟨I, i, c, g, d⟩ := crisp ht
    apply ((c.far1.jet _ g _ hx).mono ?_).congr
    · have n := (HyperfiniteJoining.isOpen_stage.inter
        (LaunchDepth.Track.open_screen t1 0).isOpen).mem_nhds
        (show t ∈ _ from ⟨rt_time h, (screen_rt h).1⟩)
      exact eventually_of_mem (prod_mem_nhds n univ_mem) fun _ e =>
        congrFun (rt_match e.1.1 e.1.2).b1 _
    · change reachCost i ≤ rough / d₁ 0 t
      trop [d, draw_pos i, Depth₁.line.one_le (Nat.zero_le _) t]

end

/-! ### The gesture and its primitive -/

wvariable FarApart AppointmentOK

lemma gesture_zero (ht : t ∈ front) : gesture t = 0 :=
  neg_eq_zero.mpr (AppointmentOK.dip_front (Fringe.weaken ht (by tfast)))

wvariable SignalOK Dates GridOK Days Plate.OnScreen FarmLaw
wvariable Payout Tock SeasonSet FromRT
wvariable Recorded Program.Excursions

lemma effort : Plate.Work where
  gamma t := by
    rw [Recorded.gamma, Program.Excursions.gamma, gesture, Pi.neg_apply, mul_neg,
      ← sub_eq_add_neg, mul_comm]
  reg := SignalOK.dip_regular.neg
  width t := (SignalOK.dip_jet t).neg.mono_set (closedBall_subset_closedBall (by tfast))
  zero := fun _ => gesture_zero
  paid {i} hi t _ x ha := by
    have hx := Farm.garden.band_mono (s := 9) (by norm_num) (FarmLaw.bands.weight_support ha)
    have sub := excursion_screen hi
    have live (s) (hs : s ∈ Icc park tEnd) :
        ((Tale.layer Final.season).base s).a (parcel i x s) ≠ 0 := by
      have w : ((play i).layer.base s).a (parcel i x s) = Farm.garden.a x :=
        ((OnScreen.steps hi).snap _ (sub hs)).weight _ hx
      rw [← excursion_base hi hs, w]; exact ha
    let L s := (play i).D (s, x)
    have len (s) (hs : s ∈ Icc park tEnd) :
        L s = clen (((Tale.layer Final.season).base s).W (parcel i x s)) := by
      unfold L
      rw [Playhead.D, (OnScreen.steps hi).string_eq (sub hs) hx, excursion_base hi hs]
    have start : t1.start i ≤ park :=
      (LaunchLabels.laws.start_lt hi).le.trans (Dates.gate_le hi)
    have g := earn SeasonSet.valid _ _ (excursion_traj hi hx) live len start t
    have rate (s) : dirDerivWithin univ 1 gesture s = -dirDerivWithin univ 1 Signal.dip s :=
      (SignalOK.dip_regular.regAt univ_mem).cdr.dirDerivWithin_neg _
    simp only [workUp, rate, neg_mul, neg_neg]
    exact ⟨g.1, fun h => le_trans (by tfast)
      (AsymptoticField.norm_mono (cpowN_pos _).le (g.2 h))⟩

end Week

public theorem task :
    WStep (FarApart Dates DayOK AppointmentOK GridOK Days
      Depth₁ Plate.OnScreen FarmLaw Tock SeasonSet FromRT
      BufferedCylinder.Pieces Payout Recorded Program.Excursions SignalOK)
      (Plate.Exterior : Plate.Work) := by
  filter_upwards
  intros
  exact ⟨Week.exterior, Week.effort⟩

end

open MovingDomain

local notation "ST" => 𝓡 × AsymptoticVector3

/-!
## Sharp estimates

Trim the frame price through `cut`, using the stage itinerary until
parking, and then a short-duration RT stability estimate. The spin
is tiny: pull back tiny vorticity from parking. This pays for curl
through `cut`, even against the sharper prices.
-/

namespace Estimates

open Plate Day Week

variable [Scale] [p : Params]

abbrev trimFrame := Real.exp (p.S 210)

variable {i : ℕ} {t : 𝓡} {x : AsymptoticVector3}

section
wvariable Dates GridOK Days OnScreen Tock FromRT Story FarmLaw

lemma sweep (hi : i ≤ t1.m) (hx : x ∈ work) (v) :
    CTraj (clin ((Tale.layer Final.season).current command) (Week.parcel i x))
      (fun t => MovingDomain.frame (y i) (t, x) *ᵥ v) (Icc park tEnd) := by
  let b := (Tale.layer Final.season).current command
  have ch : CFlowChart b (fun t x => y i (t, x)) (Icc park tEnd) work := by
    refine RegOn.chart ?_ ((OnScreen.steps hi).reg.mono (prod_mono (excursion_screen hi) .rfl))
      farm_region.isOpen (fun _ hx => (excursion_traj hi hx).deriv)
    have sub : Icc park tEnd ⊆ Page.day := fun _ ht => (screen_rt (excursion_rt ht)).2
    exact (Story.passage.reg.mono (prod_mono sub .rfl)).congr fun _ hz =>
      congrFun (FromRT.shows.flow (rt_time (excursion_rt hz.1))).symm _
  simp only [MovingDomain.frame, jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
  exact ch.jacobian ordConnected_Icc hx v

end

wvariable Depth₁ OnScreen

lemma winding_sharp (hi : i ≤ t1.m) (ht : t ∈ stage i) (hx : x ∈ LaunchLabels.Address.disk) :
    ‖Geo.fb (y i) (d₁ i t) (t, x)‖ ≤ small :=
  stage_fb (deep_pos hi t) ((OnScreen.front.each hi).ready t ht x hx)

wvariable Days

lemma park_ready (hi : i ≤ t1.m) (hx : x ∈ work) :
    ‖MovingDomain.frame (y i) (park, x)‖ ≤ small := by
  have h := winding_sharp hi (park_stage hi) (work_disk hx)
  rwa [Geo.fb, depth_after hi ((Days.card hi).stage_subset (park_stage hi)).1 le_rfl,
    Geo.bar_one] at h

wvariable FarApart Dates GridOK Tock SeasonSet FromRT BufferedCylinder.Early PaidOK

section
wvariable FarmLaw Story

lemma after_sharp (hi : i ≤ t1.m) (ht : t ∈ Icc park cut) (hx : x ∈ work) :
    ‖Geo.fb (y i) (d₁ i t) (t, x)‖ ≤ trimFrame := by
  have sub : uIcc park t ⊆ Icc park cut := uIcc_subset_Icc
    ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have all := sub.trans (Icc_subset_Icc le_rfl PaidOK.before.le)
  have stable := (Early.last SeasonSet.valid).stable sub ((excursion_traj hi hx).mono all)
    (((OnScreen.steps hi).cage _ (excursion_screen hi (all left_mem_uIcc)) x hx).trans (by tfast))
  rw [depth_after hi (excursion_screen hi (all right_mem_uIcc)).1 ht.1, Geo.fb, Geo.bar_one]
  apply norm_matrix_le_iff_asymptoticUnitVec.mpr
  intro j
  have col := norm_matrix_le_iff_asymptoticUnitVec.mp (park_ready hi hx) j
  exact (stable.bound park left_mem_uIcc t right_mem_uIcc _
    ((sweep hi hx (asymptoticUnitVec j)).mono all)).trans ((mul_le_mul_of_nonneg_left col
      (Real.exp_pos _).le).trans (by tfast))

end

wvariable Turns YardLaws

lemma tiny_spin (x) : ‖spin x‖ ≤ Real.exp (-p.B 241) := by
  by_cases hx : x ∈ work
  · have hi := Nat.zero_le t1.m
    have hp : park ∈ Icc park tEnd := ⟨le_rfl, Dates.park_lt.le⟩
    have hz : (park, x) ∈ (LaunchDepth.Track.screen t1) 0 ×ˢ work := ⟨excursion_screen hi hp, hx⟩
    let F := MovingDomain.frame (y 0) (park, x)
    have det : F.det = 1 := (Turns.screen hi).move.vol _ hz
    have w : ‖F *ᵥ spin x‖ ≤ dn (-1e-22) := by
      have e := ((Turns.screen hi).skew _ hz).1
      rw [excursion_base hi hp] at e
      exact e ▸ Early.omega SeasonSet.valid _
        ⟨(Dates.launch_lt le_rfl).le, (PaidOK.after.trans PaidOK.cut).le⟩ _
    have g : 1 ≤ ‖F.det‖ := by rw [det, norm_one]
    exact (norm_le_mulVec g (park_ready hi hx) (spin x)).trans (by trop [w])
  · have e : Farm.garden.b x = 0 := of_not_not fun h =>
      hx (Farm.garden.band_mono (s := 9) (by norm_num) (YardLaws.bands.profile_support h))
    rw [spin, e, zero_smul, norm_zero]
    exact (Real.exp_pos _).le

lemma spin_le_one (x) : ‖spin x‖ ≤ 1 := (tiny_spin x).trans (by tfast)

lemma trim {S} (h : Turn i S) {z : ST} (hz : z ∈ S) {d} (hd : 0 < d)
    (f : ‖Geo.fb (y i) d z‖ ≤ trimFrame) :
    (play i).Trim d z where
  frame := f.trans (by tfast)
  inverse := (Geo.inv_sq_le ((Geo.det_bar ..).trans (h.move.vol _ hz)) f).trans (by tfast)
  skew := (skew_bound h hz hd f).trans (by trop [tiny_spin z.2, hd])

lemma disk (hi : i ≤ t1.m) (ht : t ∈ stage i) (hx : x ∈ LaunchLabels.Address.disk) :
    (play i).Trim (d₁ i t) (t, x) :=
  trim (Turns.disk hi) ⟨ht, hx⟩ (deep_pos hi t) ((winding_sharp hi ht hx).trans (by tfast))

wvariable FarmLaw Story

lemma sharper : Plate.Sharp where
  disk hi _ ht _ hx := disk hi ht hx
  through hi t ht hcut _ hx := by
    rcases le_total t park with hp | hp
    · exact disk hi ⟨ht.2, Or.inl hp⟩ (work_disk hx)
    exact trim (Turns.screen hi) ⟨ht, hx⟩ (deep_pos hi t)
      (after_sharp hi ⟨hp, hcut⟩ hx)

end Estimates

/-!
## Length and stress

The string (image of the label spin) has length on the inverse-depth
scale thanks to the frame estimates; on yard fibers, we have a jet at
the price of its intrinsic length, after narrowing. To estimate its
actual rate use the strain. This gives the remaining stress prices.
-/

section
variable [Scale]

namespace Playhead.Duo

variable [Params] {z : ST} {d A B : ℝ}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

omit [ModelVectorSpace E E₀] in
lemma mono {f : ST → E} (j : Duo d f z A) (le : A ≤ B) :
    Duo d f z B :=
  ⟨j.1.mono le, j.2.mono le⟩

lemma smul {f : ST → 𝓡} {g : ST → E} (j : Duo d f z A) (k : Duo d g z B) :
    Duo d (fun u => f u • g u) z (A * B) := by
  refine ⟨j.1.smul k.1, ?_⟩
  refine (((j.2.smul k.1).add (j.1.smul k.2)).mono (max_self _).le).congr ?_
  filter_upwards [j.1.reg.eventually, k.1.reg.eventually] with _ jf kg
  exact jf.cdr.dirDerivWithin_smul kg.cdr _

lemma outer {f g : ST → AsymptoticVector3} (j : Duo d f z A) (k : Duo d g z B) :
    Duo d (fun u => Matrix.vecMulVec (f u) (g u)) z (A * B) := by
  refine ⟨j.1.vecMulVec k.1, ?_⟩
  refine (((j.2.vecMulVec k.1).add (j.1.vecMulVec k.2)).mono (max_self _).le).congr ?_
  filter_upwards [j.1.reg.eventually, k.1.reg.eventually] with _ jf kg
  exact jf.cdr.dirDerivWithin_vecMulVec kg.cdr _

lemma norm_jet {f : ST → AsymptoticVector3} (j : Duo d f z A)
    (k : JetBound (cone z.1 d) f z ‖f z‖) (h : f z ≠ 0) :
    Duo d (fun u => clen (f u)) z A := by
  have q := k.clen h le_rfl
  refine ⟨q.mono j.1.norm, ?_⟩
  refine (((k.dot j.2).div q (clen_pos.mpr h).ne' (norm_clen _).ge).mono ?_).congr ?_
  · simp [mul_div_cancel_left₀, norm_ne_zero_iff.mpr h]
  filter_upwards [k.reg.eventually, k.reg.diff.continuousAt.eventually_ne h] with u r hn
  rw [MovingDomain.dot, (regularAt_clen hn).cdr.dirDerivWithin_after r.cdr, dirDerivWithin_clen hn]

lemma reciprocal {f : ST → 𝓡} (j : Duo d f z A)
    (k : JetBound (cone z.1 d) f z ‖f z‖) (h : f z ≠ 0) :
    Duo d (fun u => (f u)⁻¹) z (A / ‖f z‖^2) := by
  have hp := norm_pos_iff.mpr h
  refine ⟨(k.inv h le_rfl).mono (by trop [hp, j.1.norm]), ?_⟩
  refine (j.2.div (k.pow 2) (pow_ne_zero _ h) (norm_pow _ _).ge).neg.congr ?_
  filter_upwards [k.reg.eventually, k.reg.diff.continuousAt.eventually_ne h] with _ r hn
  exact r.cdr.dirDerivWithin_inv hn _

lemma neg {f : ST → E} (j : Duo d f z A) :
    Duo d (fun u => -f u) z A :=
  ⟨j.1.neg, j.2.neg.congr (j.1.reg.eventually.mono fun _ r => r.cdr.dirDerivWithin_neg _)⟩

end Playhead.Duo

namespace Estimates

open Plate Metric

variable {z : ST} {P : Playhead}

open Matrix in
lemma string_dot (r : RegularAt P.y z) (de : (MovingDomain.frame P.y z).det ≠ 0) :
    MovingDomain.dot P.string z = Geo.strain P.y z *ᵥ P.string z := by
  let s := fun z : ST => O2.spin z.2
  have j : RegularAt s z := RegularAt.id.snd.clm _
  have zero : dirDerivWithin univ (1, 0) s z = 0 :=
    (j.dirDerivWithin_left _).symm.trans (dirDerivWithin_const (O2.spin z.2) _)
  change dirDerivWithin univ (1, 0) (fun u => MovingDomain.frame P.y u *ᵥ s u) z =
    _ *ᵥ (MovingDomain.frame P.y z *ᵥ s z)
  rw [r.frame.cdr.dirDerivWithin_mulVec j.cdr, zero, mulVec_zero,
    add_zero, MovingDomain.dirDerivWithin_frame r, mulVec_mulVec,
    Geo.strain, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr de), mul_one]

open Matrix in
lemma string_eq (P : Playhead) (d) (z : ST) :
    P.string z = (Geo.rod d)⁻¹ • (Geo.fb P.y d z *ᵥ O2.spin z.2) := by
  rw [Geo.fb, Geo.bar, ← mulVec_mulVec]
  have v : Geo.scale d *ᵥ O2.spin z.2 = Geo.rod d • O2.spin z.2 := by
    ext j
    rw [Geo.scale, mulVec_diagonal]
    fin_cases j <;> simp
  rw [v, mulVec_smul, inv_smul_smul₀ (Geo.rod_ne _)]
  rfl

variable [p : Params] [FarApart]

private lemma expand (t : 𝓡) {d} (hd : 0 < d) :
    ∀ v ∈ cone t d, Geo.rod (cost 294) • v ∈ wide (reach t) d := by
  change ∀ v ∈ fan (reach t) d (cost 295), _
  intro v hv
  exact fan_scale (reach_pos t) hd (by rw [Geo.norm_rod (cost_pos _)]; tfast) hv

open Playhead (Duo)

section
wvariable Work

omit [FarApart] in
private lemma gamma (t : 𝓡) :
    JetBound (closedBall 0 small⁻¹) Page.gamma t 1 := by
  rw [show Page.gamma = _ from funext Work.gamma]
  exact ((JetBound.const 1).add ((JetBound.const Program.Percent.frac).mul
    (Work.width t))).mono (by trop [Program.Percent.bound])

wvariable YardLaws

private lemma factor {d} (dp : 0 < d) {t} (ht : t ∈ hours) (x) :
    Duo d (fun u => Page.gamma u.1 * Farm.garden.a u.2 ^ 2) (t, x) (cost 294) := by
  have j : JetBound (wide 1 d) (fun u => Page.gamma u.1 * Farm.garden.a u.2 ^ 2)
      (t, x) (1 * fieldCost ^ 2) := by
    exact ((gamma _).comp_fst (fun _ hv => mem_closedBall_zero_iff.mpr (hv.1.trans (by tfast)))).mul
      (((YardLaws.bands.weight.jet _).comp_snd
        (fun _ hv => mem_closedBall_zero_iff.mpr (hv.2.1.trans (by tfast)))).pow 2)
  have s : cone t d ⊆ wide 1 d :=
    (cone_sub t dp).trans (fun _ hv =>
      ⟨hv.1.trans (div_le_div_of_nonneg_right (reach_le_one ht) (cost_pos _).le), hv.2⟩)
  exact ⟨(j.mono_set s).mono (by tfast),
    ((fan_time one_pos dp (cost_pos _) j).mono_set s).mono (by tfast)⟩

end

wvariable Calendar Depth₁ YardLaws Days FarmLaw OnScreen Turns

variable {a : ℝ} {i : ℕ} {t : 𝓡} {x : AsymptoticVector3}
  (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ha : a < 9) (hx : x ∈ yard a)
include hi ht ha hx

lemma string_lower :
    (cost 281)⁻¹ / d₁ i t ≤ ‖(play i).string (t, x)‖ := by
  let z := (t, x)
  have m := yard_band ha hx
  have de := (Turns.screen hi).move.vol z ⟨ht, m⟩
  have v : fieldCost⁻¹ ≤ d₁ i t * cost 280.5 ^ 2 * ‖(play i).string z‖ :=
    (YardLaws.bands.axis x m).trans
      (norm_le_inv_mulVec (inv_mul_of_det_one de) (inverse hi ht ha hx) _)
  trop [v, deep_pos hi t]

lemma string_wide :
    JetBound (wide (reach t) (d₁ i t)) (play i).string (t, x) (cost 281 / d₁ i t) := by
  have j : JetBound (wide (reach t) (d₁ i t)) (fun u => u.2) (t, x) fieldCost := by
    refine (positiveOrderJetBound_snd ?_
      (fun _ v => v.2.1.trans (by tfast))).cjet (YardLaws.size ha hx)
    exact norm_zero.trans_le (Real.exp_pos _).le
  have m := panel hi ht ha
  refine (((JetBound.const (Geo.rod (d₁ i t))⁻¹).smul
    ((m.frame_jet (center hx)).mulVec (CJet.spin j))).mono ?_).congr
      (Eventually.of_forall (string_eq _ _))
  rw [norm_inv, Geo.norm_rod m.dp]
  trop [m.dp]

lemma string_jet : JetBound (cone t (d₁ i t)) (play i).string (t, x) ‖(play i).string (t, x)‖ :=
  have dp := deep_pos hi t
  have s := (string_wide hi ht ha hx).toOffset.shrink (Geo.rod_ne _)
    (cone_sub t dp) (expand t dp)
  (s.mono (le_trans (by rw [Geo.norm_rod (cost_pos _)]; trop [dp])
    (string_lower hi ht ha hx))).cjet le_rfl

lemma string_duo :
    Duo (d₁ i t) (play i).string (t, x) (cost 294 / d₁ i t) := by
  have m := panel hi ht ha
  have j := (string_wide hi ht ha hx).mono_set (cone_sub t m.dp)
  refine ⟨j.mono (by trop [m.dp]), ?_⟩
  refine ((((m.strain_jet (center hx)).mono_set (cone_sub t m.dp)).mulVec j).mono
    (by trop [m.dp])).congr ?_
  filter_upwards [m.region.mem_nhds (center hx)] with u hu
  exact string_dot (m.pos hu).reg ((Turns.screen hi).move.det _ (block_sub hi ht ha hu))

lemma length_duo :
    Duo (d₁ i t) (play i).D (t, x) (cost 294 / d₁ i t) :=
  (string_duo hi ht ha hx).norm_jet (string_jet hi ht ha hx)
    (string_ne hi ⟨ht, yard_band ha hx⟩)

lemma reciprocal_duo :
    Duo (d₁ i t) (fun z => ((play i).D z)⁻¹) (t, x) (cost 294.5 * d₁ i t) := by
  have m : (t, x) ∈ (LaunchDepth.Track.screen t1) i ×ˢ work := ⟨ht, yard_band ha hx⟩
  have e : ‖(play i).D (t, x)‖ = ‖(play i).string (t, x)‖ := norm_clen _
  refine ((length_duo hi ht ha hx).reciprocal ?_ (length_pos hi m).ne').mono ?_
  · rw [e]
    exact (string_jet hi ht ha hx).clen (string_ne hi m) le_rfl
  · rw [e]
    trop [deep_pos hi t, string_lower hi ht ha hx]

lemma axis_duo :
    Duo (d₁ i t) (play i).axis (t, x) (cost 294.7) :=
  ((reciprocal_duo hi ht ha hx).smul (string_duo hi ht ha hx)).mono
    (by trop [deep_pos hi t])

wvariable Work

lemma length : (play i).Length (d₁ i t) (t, x) := by
  have dp := deep_pos hi t
  have l := length_duo hi ht ha hx
  have ajet := axis_duo hi ht ha hx
  exact {
    length := l.mono (by trop [dp])
    positive := length_pos hi ⟨ht, yard_band ha hx⟩
    reciprocal := (reciprocal_duo hi ht ha hx).mono (by trop [dp])
    axis := ajet.mono (by tfast)
    string := (string_duo hi ht ha hx).mono (by trop [dp])
    stress := (((factor dp ht.1 x).smul l).neg.smul (ajet.outer ajet)).mono (by trop [dp]) }

end Estimates
end

/-!
## Receipt

Read the pose off our fixed-width panel around a given time slice. This
also immediately gives the fares on the smaller rays. Through the whole
day, the pose (both components) has controlled jets after normalizing
columns; spatial comparisons are just single-step estimates in these units.
-/

namespace Estimates

open Plate

variable [Scale]

/-! ### Algebra -/

variable {B d : ℝ} {M : AsymptoticMatrix3}

lemma third (hd : 0 < d) (h : ‖Geo.bar d M‖ ≤ B) :
    ‖M *ᵥ asymptoticUnitVec 2‖ ≤ B * d^2 :=
  (bar_le hd).mp h 2

lemma bill (hd : 0 < d) (h : ‖Geo.bar d M‖ ≤ B) (Y : ℝ) :
    LeadingFrame.Bill d (LeadingFrame.rise Y d) B B M where
  hor i hi := by
    simpa [fee, hi, div_eq_mul_inv] using (bar_le hd).mp h i
  ver := (third hd h).trans (by trop [hd, h, show d^3 ≤ LeadingFrame.rise Y d from le_max_left ..])

lemma shape (hd : 0 < d) (det : M.det = 1) (h : ‖Geo.bar d M‖ ≤ B) (Y : ℝ) :
    LeadingFrame.Shape d (LeadingFrame.rise Y d) B B M := by
  have vol : (M *ᵥ asymptoticUnitVec 2) ⬝ᵥ
    ((M *ᵥ asymptoticUnitVec 0) ⨯₃ (M *ᵥ asymptoticUnitVec 1)) = 1 := by
    rw [mulVec_triple, det]
    simp [asymptoticUnitVec, cross_apply]
  refine ⟨bill hd h Y, ?_⟩
  have a := norm_dotProduct_le (M *ᵥ asymptoticUnitVec 2)
    ((M *ᵥ asymptoticUnitVec 0) ⨯₃ (M *ᵥ asymptoticUnitVec 1))
  rw [vol, norm_one] at a
  trop [a, third hd h, hd]

/-! ### Prices valid on the block -/

variable [p : Params]

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
wvariable YardLaws

structure Price (t : 𝓡) (d : ℝ) (f : ST → E) (C : ℝ) : Prop where
  reg : RegularOn f (block t 8)
  jet : ∀ z ∈ block t 8, JetBound (wide (reach t) d) f z C

variable [ModelVectorSpace E E₀] {t : 𝓡} {f : ST → E} {C : ℝ} {x : AsymptoticVector3}

omit [ModelVectorSpace E E₀] in
lemma Price.congr (h : Price t d f C) {g} (e : EqOn g f (block t 8)) :
    Price t d g C :=
  ⟨h.reg.congr e, fun _ hz => (h.jet _ hz).congr (eventually_of_mem ((region _ _).mem_nhds hz) e)⟩

variable [FarApart]

lemma Price.diff (h : Price t d f C) (hd : 0 < d) (hx : x ∈ yard 8) {y}
    (hy : y - x ∈ Geo.box d (Real.exp (-p.B 380))) :
    ‖f (t, y) - f (t, x)‖ ≤ C / cost 370 := by
  have time : ‖(0 : 𝓡)‖ ≤ reach t / cost 293 := by
    rw [norm_zero]; exact (div_pos (reach_pos _) (cost_pos _)).le
  let v : ST := (0, y-x)
  have cv : Geo.rod (cost 370) • v ∈ wide (reach t) d :=
    ⟨by simpa [v] using time, Geo.box_mono hd (by rw [Geo.norm_rod (cost_pos _)]; tfast)
      (Geo.smul_box _ hy)⟩
  have seg (u : 𝓡) (hu : u ∈ Icc 0 1) : (t, x) + u • v ∈ block t 8 :=
    shift (center hx) (wide_stable (reach_pos _) hd ((norm_mono hu.1 hu.2).trans_eq norm_one)
      ⟨time, Geo.box_mono hd (by tfast) hy⟩)
  have a := h.reg.step (region _ _) seg
    (fun u hu => ((h.jet _ (seg u hu)).dirDerivWithin_of_smul_mem (Geo.rod_ne _) cv).norm)
  rwa [show (t, x) + v = (t, y) from Prod.ext (add_zero _) (add_sub_cancel _ _),
    Geo.norm_rod (cost_pos _)] at a

variable [FiniteDimensional 𝓡 E]

lemma Price.fare (h : Price t d f C) (hd : 0 < d) (hx : x ∈ yard 8)
    {v} (hv : v ∈ fan (reach t) d tag) :
    Fare (fun u => f ((t, x) + u • v)) C := by
  have a : v ∈ wide (reach t) d := fan_mono (reach_pos _) hd (cost_pos _) (by tfast) hv
  have g (u) (hu : u ∈ MovingDomain.slit) := shift (center hx)
    (wide_stable (reach_pos _) hd (MovingDomain.norm_le_of_slit hu) a)
  refine MovingDomain.fare_of_cjet h.reg (region _ _) g (fun _ hu => h.jet _ (g _ hu))
    ((Geo.norm_rod (cost_pos 299)).trans_gt (by tfast)) ?_
  exact fan_scale (reach_pos t) hd (by rw [Geo.norm_rod (cost_pos _)]; tfast) hv

lemma Price.time (h : Price t d f C) (hd : 0 < d) (hx : x ∈ yard 8)
    {w : 𝓡} (hw : ‖w‖ ≤ reach t / tag) :
    Fare (fun u => f (t+u*w, x)) C :=
  (h.fare hd hx (v := (w, 0)) ⟨hw, Geo.zero_box hd (by tfast)⟩).congr fun u _ => by
    beta_reduce
    rw [show (t, x) + u • (w, 0) = (t+u*w, x) from Prod.ext rfl (by simp)]

lemma Price.slice (h : Price t d f C) (hd : 0 < d) (hc : 0 ≤ C)
    {s : MovingDomain.Sheet AsymptoticVector3} (mem : s.dom ⊆ yard 8)
    (dir : ∀ x ∈ s.dom, s.dir x ⊆ Geo.box d tag⁻¹) :
    MovingDomain.HasLineExtensionBound s (fun x => f (t, x)) := by
  refine (LineExtensionBound.mk' hc ((h.reg.comp ((RegularOn.const t).prod .id)
    (fun _ hx => center (mem hx))).ni) ?_).filed
  intro x v r
  have zero := Geo.zero_box hd (show 0 ≤ tag⁻¹ by tfast)
  have vv : (0, v) ∈ fan (reach t) d tag :=
    ⟨(norm_zero.trans_le (div_pos (reach_pos _) (cost_pos _)).le),
     r.dir.elim (fun h => dir x r.mem h) fun e => e.symm ▸ zero⟩
  refine (h.fare hd (mem r.mem) vv).congr fun u _ => ?_
  beta_reduce
  rw [show (t, x) + u • (0, v) = (t, x + u • v) from Prod.ext (by simp) rfl]

end

/-! ### The pose -/

wvariable Day Hall Farm Plate
variable {i : ℕ} (hi : i ≤ t1.m)
include hi

abbrev path (i : ℕ) (x : AsymptoticVector3) : LeadingFrame.Path := fun t => pose i (t, x)

section
wvariable SpinLaw

lemma static {x} (hx : x ∈ yard 8) :
    LeadingFrame.Static (LaunchDepth.Track.screen t1 i) (path i x) (spin x) := by
  intro t ht
  exact CrossMatrix.axial_mul_eq _ _ (SpinLaw.skew hi _ ⟨ht, yard8_band hx⟩)

end

wvariable Turns

lemma pose_reg : RegularOn (pose i) (LaunchDepth.Track.screen t1 i ×ˢ work) :=
  have m := (Turns.screen hi).move
  have r := m.reg.frame m.isOpen
  r.prod (r.timeDot m.isOpen)

lemma runs {x} (hx : x ∈ yard 8) {S} (h : S ⊆ (LaunchDepth.Track.screen t1) i) :
    LeadingFrame.Runs S (path i x) where
  reg := (pose_reg hi).comp (RegularOn.id.prod (.const x)) fun _ ht => ⟨h ht, yard8_band hx⟩
  det _ ht := (Turns.screen hi).move.vol _ ⟨h ht, yard8_band hx⟩
  deriv t ht := ((Turns.screen hi).move.regAt
    (show (t, x) ∈ _ from ⟨h ht, yard8_band hx⟩)).frame.hasDerivAt_dot

wvariable FarApart Calendar Depth₁ YardLaws Days FarmLaw OnScreen

variable {t : 𝓡} (ht : t ∈ (LaunchDepth.Track.screen t1) i)
include ht

local notation "D" => d₁ i t

lemma bar_price :
    Price t D (fun z => Geo.bar D (pose i z).1) (cost 280.5) :=
  have m := panel hi ht (show (8 : ℝ) < 9 by norm_num)
  ⟨m.reg_fb, fun _ => m.frame_jet⟩

lemma bar_rate_price :
    Price t D (fun z => Geo.bar D (pose i z).2) (cost 293.1) :=
  have m := panel hi ht (show (8 : ℝ) < 9 by norm_num)
  have a : Price t D (Geo.fb (MovingDomain.dot (y i)) D) (cost 293.1) :=
    ⟨Geo.reg_fb (m.reg.timeDot m.region) m.region _, fun _ => m.speed_frame⟩
  a.congr (fun _ hz => congrArg (Geo.bar _) (MovingDomain.dot_frame (m.pos hz).reg))

lemma strain_price :
    Price t D (fun z => LeadingFrame.A (pose i z)) (cost 293.5) :=
  have m := panel hi ht (show (8 : ℝ) < 9 by norm_num)
  have a : Price t D (Geo.strain (y i)) (cost 293.5) :=
    ⟨Geo.reg_strain m.reg m.region (fun _ hz => by rw [m.det _ hz]; exact one_ne_zero),
      fun _ => m.strain_jet⟩
  a.congr (fun _ hz => congrArg (· * _) (MovingDomain.dot_frame (m.pos hz).reg))

lemma pose_price : Price t D (pose i) (cost 294 * D^2) where
  reg := (pose_reg hi).mono (block_sub hi ht (by norm_num))
  jet z hz := by
    have k : JetBound (wide (reach t) D) (fun _ => (Geo.scale D)⁻¹) z (D^2) :=
      (JetBound.const _).mono (Geo.inv_sq_le (Geo.det_scale _)
        (Geo.norm_scale_le (Depth₁.line.one_le hi t)))
    refine (((((bar_price hi ht).jet _ hz).matMul k).prod
      (((bar_rate_price hi ht).jet _ hz).matMul k)).mono
        (max_le (mul_le_mul_of_nonneg_right (by tfast) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (by tfast) (sq_nonneg _)))).congr ?_
    exact Eventually.of_forall fun _ => Prod.ext (Geo.bar_unscale ..).symm
      (Geo.bar_unscale ..).symm

lemma watch (hd : D = 1) {x} (hx : x ∈ yard 8) (j) :
    JetBound (cone t 1) (Geo.dh j (pose i)) (t, x) tag := by
  have m := panel hi ht (show (8 : ℝ) < 9 by norm_num)
  rw [← hd]
  exact ((space_fee m.space ((pose_price hi ht).jet _ (center hx)) j).mono
    (by rw [hd]; tfast)).mono_set (cone_sub t m.dp)

lemma neighbors {x y} (hx : x ∈ yard 8) (hy : y - x ∈ Geo.box D (Real.exp (-p.B 380))) :
    LeadingFrame.Neighbors .base D (pose i (t, x)) (pose i (t, y)) := by
  have dp := deep_pos hi t
  have g (M N) : Geo.bar D (M-N) = Geo.bar D M - Geo.bar D N := sub_mul ..
  refine ⟨bill dp ?_ _, bill dp ?_ _⟩
  · rw [g]
    exact ((bar_price hi ht).diff dp hx hy).trans (by tfast)
  · rw [g]
    exact ((bar_rate_price hi ht).diff dp hx hy).trans (by tfast)

local notation "charge" => LeadingFrame.Source.base.fee

lemma air {x} (hx : x ∈ yard 8) {w : 𝓡} (hw : ‖w‖ ≤ reach t / tag) :
    LeadingFrame.Air (LeadingFrame.ray (path i x) t w) charge where
  filed := ((pose_price hi ht).time (deep_pos hi t) hx hw).fst.filed
  strain := ((strain_price hi ht).time (deep_pos hi t) hx hw).mono (by tfast)

wvariable SpinLaw

omit hi ht in
lemma collect : Plate.Receipt where
  pose_reg hi := pose_reg hi
  receipt {i} hi x hx s h v :=
    have g := runs hi hx h
    { g with
      shape t ht := shape (deep_pos hi t) (g.det t ht)
        (((bar_price hi (h ht)).jet _ (center hx)).norm.trans (by tfast)) _
      day _ ht _ hw := air hi (h ht) hx (v _ ht _ hw) }
  static hi _ hx := static hi hx
  neighbors hi _ ht _ hx _ hy := neighbors hi ht hx hy
  jet hi t ht _ hx := (((pose_price hi ht).jet _ (center hx)).mono_set
    (cone_sub t (deep_pos hi t))).mono (mul_le_mul_of_nonneg_right (by tfast) (sq_nonneg _))
  watch hi _ ht hd _ := watch hi ht hd
  filed hi t ht _ := (pose_price hi ht).slice (deep_pos hi t)
    (mul_nonneg (cost_pos _).le (sq_nonneg _))

end Estimates

open Estimates

public theorem status [NearlyInternal.ColKernelTheory] [Geo.CollarTheory] :
    WStep (FarApart Dates GridOK Calendar Story Days Depth₁
      Tock SeasonSet FromRT BufferedCylinder.Early PaidOK
      FarmLaw YardLaws Plate.OnScreen Plate.Turns Plate.SpinLaw Plate.Work)
      (Plate.Charges Plate.Sharp Plate.Room : Plate.Receipt) := by
  filter_upwards
  intros
  exact ⟨{
    slice hi ha _ ht := Estimates.slice spin_le_one hi ht ha
    length hi ha _ ht _ hx := Estimates.length hi ht ha hx
    credit hi ha _ ht _ hx := Estimates.credit hi ht ha hx
  }, sharper, room, Estimates.collect⟩

end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
