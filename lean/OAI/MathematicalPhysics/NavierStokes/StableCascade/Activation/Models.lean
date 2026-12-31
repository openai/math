module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CastSchedule
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Octave
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Floodlight
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Passport
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Main.Phrasing
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Spacetime.Screen
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Diff


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.Activation

open Analysis.AsymptoticField Set Filter
open PhysicalCascade ReturnCalibration Main LayerGeneration StableCascade ChamberPackets Spacetime
open Cage Cadence
open scoped FastCol FastVector ContDiff

set_option autoImplicit false

open Coupon RankOneShear Guard
open scoped Matrix Topology
open Downbeat (mark)

@[expose] public section
variable [Scale] [p : Params]

/-- The two exact fees we need. (Smaller index: more precision.) -/
def Grade.target : Grade → ℚ
  | .ideal => 970
  | .trial => 972

abbrev Grade.fee (f : Grade) := error f.target
abbrev Grade.budget (f : Grade) := error (f.target - 0.4)

end

namespace Cohort

@[expose] public section
variable [Scale] [p : Params]

section
wvariable Coins

/-- When to use this fee. -/
def Road (f : Grade) (x : Address) : Prop :=
  Ready x ∧ (f = .ideal → x = origin)

end

wvariable Downbeat Coupon

section
open VX
wvariable BufferedCylinder.Day View ReelClock Theater Relay.Helm Marker

/-- Dates to use in the exposure. -/
class Dates : Prop where
  handoff : mark = View.S.f
  entry : lifetime = ReelClock.span
  showtime : lifetime = Theater.scene.showtime.span
  day : lifetime ⊆ Guard.dSpan
  low : (0.18 : 𝓡) < mark
  early : mark < BufferedCylinder.Day.launch
  edge : ∀ t, Fringe ReturnCalibration.edge Marker.level t → mark < t

end

/-- Choose a model (ticket below: `Reserved`). -/
class Poster where
  spark : Code → Entry.Spark

wvariable Poster
open Poster

section
wvariable Cast.Schedule

class Reserved : Prop where
  ticket (c) : ∃ k, Cast.Feature c (spark c) k

end

/-- Model momentum. -/
def ink (c : Code) : RankOneShear.Field3 := (spark c).π
def dotted (c : Code) : RankOneShear.Field3 := fun t => ccurl univ (ink c t)

wvariable View Basin Cloud AmbientField.TrajectoryColumnBounds Guard.Rooms

/-- Launch indication, including the ramp.
Through handoff the sources live in the unit ball (which our probes clear). -/
structure Indication (u v : RankOneShear.Field3) : Prop where
  support : RankOneShear.Home View.S.I 1 u
  cold {t} : t ≤ View.S.s → v t = 0
  warm {t} : t ∈ View.S.I → ∃ χ : 𝓡,
    ‖χ‖ ≤ 1 ∧ (χ = 1 ∨ (error 940)⁻¹ ≤ ‖View.S.R t‖) ∧
      v t = χ • RankOneShear.selfVel u t

abbrev speed : RankOneShear.Field3 := Cloud.H + Basin.wind

/-- Momentum from launch, and its equation after handoff. -/
class Aim : Prop where
  start : Indication Basin.ω forecast
  dawn (c) : Indication (dotted c) (estimate c)
  value : EqOn forecast Basin.wind lifetime
  dot (c) : EqOn (estimate c) (RankOneShear.selfVel (dotted c)) lifetime
  momentum (c) : RegularOn (Function.uncurry (ink c)) (lifetime ×ˢ univ)
  home (c) : RankOneShear.Home lifetime 1 (ink c)
  jet (c) {t} : t ∈ lifetime → ∀ y,
    JetBound (Metric.closedBall 0 (tier 930)⁻¹) (ink c t) y (tier 930)
  core (c) {t y} : t ∈ lifetime → Rooms.d t y = 0 →
    Basin.ω t y = 0 ∧ ink c t y = 0
  eqn (c) {t} : t ∈ phase → ∀ y,
    dirDerivWithin univ 1 (fun s => ink c s y) t + dirDerivWithin univ (speed t y) (ink c t) y +
      (jacobianWithin univ (speed t) y)ᵀ *ᵥ ink c t y =
        ((AmbientField.TrajectoryColumnBounds.panel c).wind t y + RankOneShear.selfVel (dotted c) t y) ⨯₃ Basin.ω t y

/-- Comparison in real costs. After handoff, through endpoint. -/
structure Compare (f : Grade) (c : Code) (z : RankOneShear.Stage) : Prop where
  eddy : RankOneShear.Small lifetime (z.ω - Basin.ω) f.budget
  wind : RankOneShear.Small lifetime (RankOneShear.selfVel z.ω - Basin.wind) f.budget
  response : RankOneShear.Small lifetime
    (RankOneShear.selfVel z.η - RankOneShear.selfVel (dotted c)) f.budget

wvariable Marker Coins Return.Baseline Width

/-- Evolution in the indicated pair of atmospheres. -/
structure Sky (x : Address) (c : Code) (z : RankOneShear.Stage) : Prop where
  H : z.H = (AmbientField.TrajectoryColumnBounds.trial x.1).wind
  h : z.h = (AmbientField.TrajectoryColumnBounds.turn c).wind
  evolves : RankOneShear.Evolves phase (tier 620) viscosity z

/-- Interior estimate, from real costs. -/
class Interiors : Prop where
  illuminate {f x c z} : Road f x → Sky x c z → Shield lifetime z → Compare f c z →
    Sharp dial Marker.level (RankOneShear.selfVel z.ω - forecast) f.fee ∧
    Sharp dial Marker.level (RankOneShear.selfVel z.η - estimate c) f.fee

end

/-! ## Models in real time -/

public theorem datesStep :
    WStep (HarmonicTransfer.FarApart
      ReelClock.Scheduled Inventory.Backs Slots Downbeat.Stamp
      View.Scene Octave GridOK)
      (: Dates) := by
  filter_upwards
  intros
  have enter : Downbeat.mark = ReelClock.ent :=
    Downbeat.Stamp.mark_eq.trans ReelClock.Scheduled.entrance.symm
  have life : lifetime = ReelClock.span := by
    rw [lifetime, enter, ← Slots.finish]
  refine
    { handoff := Downbeat.Stamp.mark_eq.trans View.Scene.f.symm
      entry := life
      showtime := life.trans Inventory.Backs.span_eq.symm
      day := life.symm ▸ Slots.span_d
      low := ?_
      early := enter.trans_lt Slots.entering
      edge := ?_ }
  · rw [Downbeat.Stamp.mark_eq]
    exact (lt_trans (by norm_num) GridOK.launch₂).trans
      (GridOK.timed₂.laws.launch_lt GridOK.f.lt.le)
  · intro t ht
    apply ht.lower
    · rw [Octave.level, Downbeat.Stamp.mark_eq]
      exact left_lt_add_div_two.mpr
        (GridOK.timed₂.laws.gate_lt GridOK.fv GridOK.v.lt.le)
    have e (x y : 𝓡) : (x + y) / 2 - x = (y - x) / 2 := by ring
    rw [Octave.level, Downbeat.Stamp.mark_eq, e,
      norm_div, GridOK.timed₂.laws.norm_gate GridOK.fv GridOK.v.lt.le,
      GridOK.timed₂.speed]
    tfast

open FinalInsertion.Gallery

section
wvariable HarmonicTransfer.FarApart View.Scene GridOK Routes

lemma ramp {t} (ht : t ∈ View.S.I) :
    SupplementaryPaths.light₂ 0 t = 1 ∨ (error 940)⁻¹ ≤ ‖View.S.R t‖ := by
  rcases le_total (t2.gate 0 + SupplementaryPaths.lag) t with h | h
  · exact .inl (SupplementaryPaths.lighting₂.full GridOK.timed₂ (Nat.zero_le _) h)
  right
  have site : (LaunchDepth.Track.site t2) 0 t = 0 :=
    Nat.eq_zero_of_le_zero (Routes.routes₂.site_to le_rfl
      ⟨_, sub_le_iff_le_add.mpr h,
        by rw [sub_sub_cancel]; exact SupplementaryPaths.lag_collar⟩)
  have low := (View.Scene.clock ht).2
  rw [site, GridOK.top₂] at low
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (_ : ℝ))]
  exact le_trans (by tfast) (low.trans
    (mul_le_mul_of_nonneg_left GridOK.timed₂.mesh (norm_nonneg _)))

end

public theorem aimStep [NearlyInternal.ColKernelTheory] :
    WStep (Cast.Schedule HarmonicTransfer.FarApart View.Scene GridOK Routes Inventory.Passage
      Flame Recalled StageSet ReelClock.Scheduled Dates Display Forecast Security
      Inventory.OK LiveSound)
      (Poster Reserved : Aim) := by
  filter_upwards
  intros
  choose spark k h using Cast.Schedule.feature
  let poster : Poster := ⟨spark⟩
  have F (c) : Cast.Feature c (Poster.spark c) (k c) := h c
  refine ⟨poster, ⟨fun c => ⟨_, F c⟩⟩, ?_⟩
  have home (c) : RankOneShear.Home (LaunchDepth.Track.screen t2 0) 1 (ink c) :=
    fun _ ht _ hx => by_contra fun g => hx.not_ge ((F c).support ht g)
  have reply (c) {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) :
      RankOneShear.selfVel (dotted c) t = NearlyInternal.cLeray (ink c t) :=
    NearlyInternal.KernelAPI.Newton.cBs_ccurl (𝕜 := ℝ) ((F c).reg.comp ((RegularOn.const t).prod .id)
      (fun _ h => ⟨ht, h⟩)) ((home c).compact ht)

  -- Up to handoff: ramped signals.
  have inside : View.S.I ⊆ (LaunchDepth.Track.screen t2) 0 := stove_show
  have launch {u v : RankOneShear.Field3} (home : RankOneShear.Home View.S.I 1 u)
      (cold : ∀ t, t ≤ t2.launch → v t = 0)
      (light : ∀ t ∈ View.S.I, v t = SupplementaryPaths.light₂ 0 t • RankOneShear.selfVel u t) :
      Indication u v :=
    ⟨home, fun l => cold _ (View.Scene.s ▸ l), fun ht =>
      ⟨_, ((SupplementaryPaths.lighting₂.mild _).jet _).norm, ramp ht, light _ ht⟩⟩
  have fire : RankOneShear.Home View.S.I 1 Basin.ω := by
    rw [← Flame.same]
    intro t ht y hy
    by_contra h
    have k := Inventory.Passage.burns.near t ht (subset_tsupport _ h)
    rw [View.Scene.zone] at k
    have k' := interior_subset k
    exact hy.not_ge k'
  have dawn (c) : Indication (dotted c) (estimate c) := by
    refine launch ((home c).shrink inside).rot (fun _ l => (Cast.Schedule.cold l).2 c) ?_
    intro t ht
    rw [reply c (inside ht)]
    exact (F c).emission (inside ht)

  -- After handoff: Eulerian response.
  have showtime := Dates.showtime.subset
  have sc : lifetime ⊆ (LaunchDepth.Track.screen t2) 0 := Dates.entry.subset.trans chamber_show
  refine
    { start := launch fire (fun _ l => (Cast.Schedule.cold l).1)
        (fun _ ht => Recalled.ramp (inside ht))
      dawn := dawn
      value := fun t ht => Recalled.late
        (StageSet.interval ▸ Inventory.OK.inside (Dates.entry.subset ht))
      dot := fun c _ ht => ((F c).late (showtime ht)).trans (reply c (sc ht)).symm
      momentum := fun c => (F c).reg.mono (prod_mono sc Subset.rfl)
      home := fun c => (home c).shrink sc
      jet := fun c _ ht => (F c).jet (showtime ht)
      core := ?_
      eqn := ?_ }
  · intro c t y ht d
    have r := Dates.entry.subset ht
    have no : y ∉ MovingDomain.freeze action t '' FinalInsertion.arena := by
      rintro ⟨x, hx, rfl⟩
      have g := (Display.place r (StageSet.arena_eq.symm.subset hx)).inside (Dates.day ht)
      exact (show ¬ (0.9999 : 𝓡) ≤ 0 by norm_num) (g.2.trans d.le)
    exact ⟨by_contra fun g => no (LiveSound.cover (sc ht) g),
      by_contra fun g => no ((F c).places (sc ht) g)⟩
  · intro c t ht y
    have l := Ioo_subset_Icc_self ht
    rw [reply c (sc l), add_comm ((AmbientField.TrajectoryColumnBounds.panel c).wind t y)]
    have r := Dates.entry.subset l
    have g := (F c).eqn (showtime l) (speed t) (fun x hx =>
      ((LiveSound.rides (sc l) hx).trans
        ((Display.place r (StageSet.arena_eq.symm.subset hx)).adapt (Dates.day l))).symm)
      ((AmbientField.TrajectoryColumnBounds.panel c).wind t) (.inr rfl) y
    rw [Flame.same] at g
    exact g

/-! ## Authorizing windows

One §RY strip for any aperture request, fitting wholly in the
post-handoff phase. Including the shear condition.
-/

section
wvariable Cloud Basin Downbeat Coupon

structure Permit (f : Grade) (w : RankOneShear.Window) : Prop where
  space : w.R = tier 620
  width : w.width ∈ dial.width w.center
  phase : w.J ⊆ phase
  price : w.P = tier 998
  visc : w.ν = viscosity
  budget : w.E = f.budget
  final : w.P ^ 10000 * w.E ≤ f.fee
  shear : RankOneShear.NilGeometry w.J w.C (Cloud.H + Basin.wind) (w.R ^ 1000000)⁻¹

end

section
open Ports Slot

section
wvariable HarmonicTransfer.FarApart Verge

lemma beam_margin {d : Dial} (hd : d.OK) {t} (ht : t ∈ beam Marker.level) :
    t ∈ hours ∧ Fringe edge Marker.level t ∧
    ∀ y, d.clock.same t y → y < Slot.last := by
  have before {k} (hk : k ≤ suffixLevel) (mem : t ∈ hours)
      (gap : Fringe 1 (Slot.psi^[k] t) 0.5) (y) (hy : d.clock.same t y) : y < Slot.last := by
    have g := hd.same_before hk mem hy (by norm_num) gap
    have h : Slot.psi^[k] y < 1 := g.upper (by norm_num) (by norm_num)
    exact (Slot.psi_iter_lt.mp (h.trans Slot.one_lt_last)).trans_eq (Slot.phi_iter_last _)
  rcases ht with h | ⟨u, hu, rfl⟩
  · exact ⟨h.1.1, h.2, before depth_le_suffix h.1.1 h.1.2⟩
  refine ⟨phi_hours hu.1, .le (Verge.range.2.trans (half_lt_phi hu.1).le),
    before le_rfl (phi_hours hu.1) ?_⟩
  rw [suffixLevel, Function.iterate_succ_apply, Slot.psi_phi]
  exact hu.2

end

section
wvariable Dates HarmonicTransfer.FarApart

lemma margin_extension {d : Dial} (hd : d.OK) (w : RankOneShear.Window)
    (center : w.center ∈ hours)
    (hw : w.width ∈ d.width w.center)
    (fringe : Fringe edge Marker.level w.center)
    (early : ∀ y, d.clock.same w.center y → y < Slot.last)
    (small : ‖w.width‖ < edge)
    (past : ‖w.C * w.r ^ 4‖ < edge) :
    w.J ⊆ phase := by
  have safe {y} (hy : ‖y - w.center‖ < edge) : Downbeat.mark < y :=
    Dates.edge _ (fringe.trans (.ball' hy))
  rintro y (h | ⟨z, hz, rfl⟩)
  · exact ⟨(safe (by simpa only [norm_sub_rev _ w.center, sub_sub_cancel] using past)).trans_le h.1,
      h.2.trans_lt (early _ (hd.clock.refl center))⟩
  · have size : ‖w.tick z - w.center‖ ≤ ‖w.width‖ := by
      rw [Strip.tick, add_sub_cancel_left, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (MovingDomain.norm_le_of_slit hz)
    exact ⟨safe (size.trans_lt small), early _ (size.trans (hd.norm_le hw))⟩

end

variable [p : Params]
wvariable HarmonicTransfer.FarApart Dates Rigidity
  FinalInsertion.Footage FinalInsertion.Quiescent Voucher Verge

lemma authorize (f : Grade) (s : RankOneShear.Strip) (mem : s.center ∈ beam Marker.level)
    (width : s.width ∈ dial.width s.center) :
    ∃ w : RankOneShear.Window, w.toStrip = s ∧ Permit f w := by
  have d := Voucher.dial_ok
  obtain ⟨hc, fringe, early⟩ := beam_margin d mem
  obtain ⟨C, pos, size, low, cut⟩ :=
    FinalInsertion.Leader.Slit.choose
      (show FinalInsertion.dial.OK from FinalInsertion.Footage.dial ▸ d) s hc
      (by rw [FinalInsertion.Footage.dial] at width; exact width)
  have small : ‖C‖ ≤ (tier 690)⁻¹ := cut.small.trans (by tfast)
  have width_small := (norm_le_norm_of_abs_le_abs (size.trans (le_abs_self _))).trans small
  let w : RankOneShear.Window :=
    { s with
      r := cpowN (p.B 620)
      r_pos := by tfast
      r_big := by tfast
      C := C
      C_pos := pos
      width_le := size
      C_small := small.trans (by tfast)
      P := tier 998
      P_big := (inv_anti₀ (Real.exp_pos _) low).trans (by tfast)
      E := f.budget
      E_pos := Real.exp_pos _
      E_small := by cases f <;> tfast
      ν := viscosity
      ν_pos := by tfast
      ν_small := by cases f <;> tfast }
  have time := margin_extension d w hc width fringe early (width_small.trans_lt (by tfast))
    (by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right small (norm_nonneg _)).trans_lt (by tfast))
  refine ⟨w, rfl, ?_⟩
  refine ⟨by tfast, width, time, rfl, rfl, rfl, ?_, ?_⟩
  · change tier 998 ^ 10000 * f.budget ≤ f.fee
    cases f <;> tfast
  intro a b hab y hy
  have through : w.J ⊆ ReelClock.span := by
    rw [← Dates.entry]; exact time.trans Ioo_subset_Icc_self
  obtain ⟨M, shear, bound⟩ := Rigidity.nil through (C := C)
    (small.trans (by tfast)) (FinalInsertion.Quiescent.lurch _ _ cut) hab hy
  exact ⟨M, shear, fun t ht => (bound t ht).trans (by tfast)⟩

end

/-! ## Interior prices

* Ideal Euler and tangent vorticity equations.
* Price estimates on the window, for these pilots.
* Price estimates for the pair.
* Floodlight test.
-/

section
open scoped Matrix.Norms.Elementwise
variable [Scale]

/-- Curl of the linearized momentum equation. The gradient correction for
covector transport drops out. -/
lemma tangent {I} {t} (ht : t ∈ I) {m : RankOneShear.Field3} (r : RankOneShear.Smooth I m)
    (u F : AsymptoticVector3 → AsymptoticVector3) (hu : ∀ x, RegularAt u x)
    (eqn : ∀ x, dirDerivWithin univ 1 (fun s => m s x) t + dirDerivWithin univ (u x) (m t) x +
      (jacobianWithin univ u x)ᵀ *ᵥ m t x = F x) :
    RankOneShear.dt (RankOneShear.rot m) t = ccurl univ
      (fun x => u x ⨯₃ RankOneShear.rot m t x + F x) := by
  let g x := m t x ⬝ᵥ u x
  have cg x : cgrad univ g x =
      (jacobianWithin univ (m t) x)ᵀ *ᵥ u x + (jacobianWithin univ u x)ᵀ *ᵥ m t x := by
    funext i
    exact ((r.sliceAt ht x).dirDerivWithin_dotProduct (hu x) (asymptoticUnitVec i)).trans
      (congrArg (_ + ·) (dotProduct_comm ..))
  have e : (fun x => u x ⨯₃ RankOneShear.rot m t x + F x) =
      (fun x => RankOneShear.dt m t x + cgrad univ g x) := by
    funext x
    rw [RankOneShear.rot, ← cross_anticomm, cross_ccurl,
      Matrix.sub_mulVec, jacobianWithin_mulVec, cg, ← eqn,
      (r.cdt ht x).eqn]
    abel
  rw [e]
  funext x
  have rg := (r.sliceAt ht x).dot (hu x)
  rw [(r.dt.sliceAt ht x).ccurl_add rg.cgrad, rg.ccurl_cgrad, add_zero]
  change _ = axial (RankOneShear.jac (RankOneShear.dt m) t x)
  rw [RankOneShear.jac_dt r ht, ← (r.rot.cdt ht x).eqn]
  exact ((r.jac.cdt ht x).clm Lin.ax.clm).eqn

/-- Restrict evolution to a strip. -/
lemma restrict {I J} {R} {ν} {z} (h : RankOneShear.Evolves I R ν z)
    (k : J ⊆ I) : RankOneShear.Evolves J R ν z where
  H := h.H.mono k
  «ω» := h.ω.mono k
  h := h.h.mono k
  η := h.η.mono k
  H_home := h.H_home.shrink k
  ω_home := h.ω_home.shrink k
  h_home := h.h_home.shrink k
  η_home := h.η_home.shrink k
  ω_compact := h.ω_compact.shrink k
  η_compact := h.η_compact.shrink k
  H_sol _ ht := h.H_sol (k ht)
  ω_sol _ ht := h.ω_sol (k ht)
  h_sol _ ht := h.h_sol (k ht)
  η_sol _ ht := h.η_sol (k ht)
  eqn _ ht := h.eqn (k ht)
  tangent _ ht := h.tangent (k ht)

end

open AmbientField.TrajectoryColumnBounds

section
wvariable Coupon
variable {A : AmbientField.Print} {e : ℝ}

lemma print_band [HarmonicTransfer.FarApart] (h : A.Bill dial e) :
    RankOneShear.Band Guard.dSpan (tier 620) A.wind :=
  Band.mono (R := AmbientField.printWidth)
    (fun _ ht => ⟨_, h.spatial ht⟩) (by tfast) (by tfast)

lemma print_small (h : A.Bill dial e) :
    RankOneShear.Small Guard.dSpan A.wind (Real.exp e) :=
  fun _ ht x => (h.spatial ht x).norm

lemma print_home [HarmonicTransfer.FarApart] (I)
    (h : A.Bill dial e) : RankOneShear.Home I (tier 620) A.wind :=
  (h.home.shrink (subset_univ I)).mono (by tfast)

lemma print_smooth (I) (h : A.Bill dial e) : RankOneShear.Smooth I A.wind :=
  ⟨univ, isOpen_univ, subset_univ _, h.reg.mono (subset_univ _)⟩

end

section
wvariable Dates Coupon Basin Cloud
variable {f : Grade} {w : RankOneShear.Window}

lemma Permit.day (p : Permit f w) : w.J ⊆ Guard.dSpan :=
  p.phase.trans (Ioo_subset_Icc_self.trans Dates.day)

variable {A : AmbientField.Print} {B e : ℝ}

lemma Permit.priced (p : Permit f w) (h : A.Bill dial e)
    (le : Real.exp e ≤ B) : RankOneShear.Priced w.toStrip A.wind B := by
  have past := (sub_le_self w.center (mul_nonneg w.C_pos.le (pow_nonneg w.r_pos.le 4)))
  exact fun x => (h.priced w.toStrip (p.day (.inl ⟨past, le_rfl⟩))
    p.width (fun _ ht => p.day (.inr ht)) x).mono le

end

section
wvariable Basin Cloud Poster AmbientField.TrajectoryColumnBounds

def model (c : Code) : RankOneShear.Stage where
  H := Cloud.H
  «ω» := Basin.ω
  h := (panel c).wind
  η := dotted c

end

section
wvariable Aim

lemma steady (c) : RankOneShear.Smooth phase (ink c) :=
  ⟨phase, isOpen_Ioo, Subset.refl _, (Aim.momentum c).mono
    (prod_mono Ioo_subset_Icc_self Subset.rfl)⟩

wvariable Dates HarmonicTransfer.FarApart Prices Display Sail Winds

lemma pilot (c) : RankOneShear.Evolves phase (tier 620) 0 (model c) := by
  have e : phase ⊆ ReelClock.span := Ioo_subset_Icc_self.trans Dates.entry.subset
  have a := Prices.basis
  have b := Prices.sleeve c
  have sm := steady c
  have core := ((Aim.home c).shrink Ioo_subset_Icc_self).rot
  refine
    { H := print_smooth _ a
      «ω» := Display.smooth.mono e
      h := print_smooth _ b
      η := sm.rot
      H_home := print_home _ a
      ω_home := (Sail.home.shrink e).mono (by tfast)
      h_home := print_home _ b
      η_home := core.mono (by tfast)
      ω_compact := Display.compact.shrink e
      η_compact := core.through isOpen_Ioo
      H_sol := fun t _ => a.sol t
      ω_sol := fun _ ht => Sail.sol (e ht)
      h_sol := fun t _ => b.sol t
      η_sol := fun _ ht => funext fun x => (sm.sliceAt ht x).cdiv_ccurl
      eqn := fun _ ht => by rw [zero_smul, add_zero]; exact Sail.eqn (e ht)
      tangent := ?_ }
  intro t ht
  rw [zero_smul, add_zero]
  refine tangent ht sm (speed t) (fun x => (model c).v t x ⨯₃ Basin.ω t x) ?_ ?_
  · exact fun x => ((print_smooth _ a).sliceAt ht x).add ((Winds.reg (e ht)).regAt univ_mem)
  · exact Aim.eqn c ht

lemma prepare {w f} (p : Permit f w) (c) : RankOneShear.Prepared w (model c) := by
  have l := p.phase.trans Ioo_subset_Icc_self
  have e := l.trans Dates.entry.subset
  have a := Prices.basis
  have b := Prices.sleeve c
  have h := (print_small a).shrink p.day
  have y : RankOneShear.Small w.J Basin.wind (Guard.large 299.9) :=
    fun _ ht => Winds.bound (e ht)
  have j : RankOneShear.Band w.J (tier 930) (ink c) :=
    fun _ ht => ⟨tier 930, by simpa [Metric.closedBall] using Aim.jet c (l ht)⟩
  have k : RankOneShear.Small w.J (ink c) (tier 930) :=
    fun _ ht x => (Aim.jet c (l ht) x).norm
  have r : RankOneShear.Band w.J (tier 877.3) Basin.ω :=
    fun _ ht => ⟨tier 877.3, by
      simpa [Metric.closedBall, Guard.micro, Real.exp_neg] using Sail.jet (e ht)⟩
  refine
    { toEvolves := p.space.symm ▸ restrict (pilot c) p.phase
      shear := p.shear
      u_size := (h.add y).mono (by rw [p.space]; tfast)
      H_size := h.mono (by rw [p.space]; tfast)
      h_size := ((print_small b).shrink p.day).mono (by rw [p.price]; tfast)
      η_size := (k.rot ((steady c).mono p.phase) j (by tfast)).mono (by rw [p.price]; tfast)
      H_price := p.priced a (by rw [p.space]; tfast)
      h_price := p.priced b (by rw [p.price]; tfast)
      H_band := p.space.symm ▸ (print_band a).shrink p.day
      h_band := p.space.symm ▸ (print_band b).shrink p.day
      ω_band := r.mono (by tfast) (by rw [p.price]; tfast)
      η_band := (j.rot (by tfast)).mono (by tfast) (by rw [p.price]; tfast) }

end

section
wvariable HarmonicTransfer.FarApart Dates Aim Airspace.Lane

lemma clearance (c) : Shield lifetime (model c) := by
  intro t ht y hy x hx
  have g : ∀ᶠ z in 𝓝 x, Basin.ω t z = 0 ∧ ink c t z = 0 := by
    have b : x ∈ Metric.ball y (Guard.micro 267) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hx.trans_lt (by tfast)
    filter_upwards [Metric.isOpen_ball.mem_nhds b] with z hz
    exact Aim.core c ht (((Airspace.Lane.watch hy).mobile
      (Metric.ball_subset_closedBall hz)).2 (Dates.day ht))
  have no : ink c t =ᶠ[𝓝 x] fun _ => 0 := g.mono (fun _ h => h.2)
  exact ⟨g.self_of_nhds.1, (ccurl_congr no).trans (ccurl_const ..)⟩

end

section
wvariable Dates Coupon Basin Cloud

lemma Permit.audited {f w} (p : Permit f w) {A : AmbientField.Print} {e}
    (h : A.Bill dial e) (le : Real.exp e ≤ f.budget) :
    RankOneShear.Small w.J A.wind w.E ∧ RankOneShear.Priced w.toStrip A.wind w.E := by
  rw [p.budget]
  exact ⟨((print_small h).shrink p.day).mono le, p.priced h le⟩

wvariable Coins Prices HarmonicTransfer.FarApart Poster

lemma Permit.matches_model {f x c z w} (p : Permit f w)
    (road : Road f x) (a : Sky x c z) (d : Compare f c z) :
    RankOneShear.Matches w z (model c) := by
  have primal :
      RankOneShear.Small w.J (z.H - (model c).H) w.E ∧
      RankOneShear.Priced w.toStrip (z.H - (model c).H) w.E := by
    rw [a.H, show (trial x.1).wind - (model c).H = (trial x.1 - AmbientField.home).wind from rfl]
    cases f with
    | trial => exact p.audited (Prices.drop road.1.pack) (by tfast)
    | ideal =>
      rw [road.2 rfl]
      exact p.audited Prices.sharp (by tfast)
  have var := p.audited (Prices.saving c) (by cases f <;> tfast)
  have l := p.phase.trans Ioo_subset_Icc_self
  exact
    { toEvolves := by rw [p.space, p.visc]; exact restrict a.evolves p.phase
      H_error := primal.1
      h_error := by rw [a.h]; exact var.1
      H_price := primal.2
      h_price := by rw [a.h]; exact var.2
      H_band := by
        rw [a.H, p.space]; exact (print_band (Prices.arm road.1.pack)).shrink p.day
      h_band := by
        rw [a.h, p.space]; exact (print_band (Prices.tangent c)).shrink p.day
      ω_error := by rw [p.budget]; exact d.eddy.shrink l
      η_error := by rw [p.budget]; exact d.response.shrink (fun _ h => l (.inr h)) }

end

open Ports

/-- On-beam interior pricing from slit theory. -/
public theorem interiorsStep [NearlyInternal.ColKernelTheory] :
    WStep (Aim Dates Prices Coins Display Sail Winds Airspace.Lane HarmonicTransfer.FarApart
      Rigidity FinalInsertion.Footage FinalInsertion.Quiescent Voucher Verge)
      (: Interiors) := by
  filter_upwards
  intros
  constructor
  intro f x c z road run clear check
  apply Lighting.lit Voucher.dial_ok
  intro s mem width
  obtain ⟨w, e, p⟩ := authorize f s mem width
  have l : w.I ⊆ lifetime := fun _ ht => Ioo_subset_Icc_self (p.phase (.inr ht))
  exact ⟨w, z, model c, e,
    { r := p.space
      budget := p.final
      prep := prepare p c
      match_strip := p.matches_model road run check
      clearance := ⟨fun t h => clear t (l h),
        fun t h => clearance c t (l h)⟩
      value := fun _ h => congrArg (_ - ·) (Aim.value (l h))
      dot := fun _ h => congrArg (_ - ·) (Aim.dot c (l h)) }⟩

end StableCascade.Activation.Cohort

end

end OAI.MathematicalPhysics.NavierStokes
