module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Concierge.Rooms
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.WideAngularSheet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Wage
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Rates


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.VorticityClearance.Concierge
open Analysis.AsymptoticField MovingDomain Set Cadence PressureFeedback PressureFeedback
open BufferedCylinder (Day Hall Signal AppointmentOK SignalOK)
open Playbill
open scoped FastCol FastMatrix FastVJet Matrix Matrix.Norms.Elementwise

/-!
## Inheriting EP credentials

No final geometry premiums required here — banner compatibility, the full
pre-seal coin and the identity of the trajectory/resident all
follow directly from EP (yaw included).
-/

section

variable [Scale] [Params] [Material.Farm]

section
open SupplementaryPaths
wvariable FarApart GridOK BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK

/-- Match the fade in clearance to the beam in EP at launch index 0.
Where the shutter is nonzero one is in the actual room, so the two physical
velocity fields are defined in the same way. -/
public lemma fade (Y : SupplementaryPaths.Motion) :
    EqOn (RP.fade Y (MovingDomain.dot Y)) (beam house Y (light₁ 0)) Ports.hours := by
  intro t ht
  funext x
  change Signal.shutter t • MovingDomain.glowAt
    (MovingDomain.fibre (RP.space J) t) (MovingDomain.freeze Y t)
    (MovingDomain.freeze (MovingDomain.dot Y) t) x =
      Signal.shutter t • aura house Y t x
  by_cases h : Signal.shutter t = 0
  · rw [h, zero_smul, zero_smul]
  have m : t ∈ J := ⟨ht, lighting₁.path GridOK.timed₁.laws (Nat.zero_le _) h⟩
  rw [show MovingDomain.fibre (RP.space J) t = house from MovingDomain.fibre_prod_of_mem m _]
  rfl

end

variable [RP.BannerID]

lemma warrant [RP.Ink] : Warrant RP.banner where
  toTicket := RP.Ink.facts.rx RP.Ink.stable
  width := RP.Ink.W
  yaw i := by rw [RP.Ink.surface.da]; exact norm_cpowN _
  cap j := by
    rw [RP.Ink.surface.dx]
    fin_cases j <;> exact norm_cpowN _

lemma width [FarApart] (h : Warrant RP.banner) {Z} (hz : waxX ≤ Z) :
    Width RP.banner (yard 8) Z := by
  rw [← h.width]
  refine ⟨hz, Subset.rfl, h.region, fun x hx v hv => h.thick x hx ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact hv.1.trans_le (by tfast)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [ReferenceMotion.Plate]
  [LaunchLabels.Address] [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]
variable [CoupledStages.StageGeometry] [GhostID] [FinalID] [Premiered]

lemma duoView [Semiplay] : DuoView FinalID.f :=
  Semiplay.duo Premiered.finale.toStaged

lemma coin [Semiplay] [RP.Ink] [FarApart] [Optics] :
    Coin RP.banner incumbent.mint (rate 488) := by
  have g := duoView
  refine ⟨fun σ => (g.ground σ).reg, fun σ x => ?_, fun σ => (g.ground σ).supp, g.holdsAt, ?_⟩
  · refine (((g.ground σ).jet x).mono_set ?_).mono (by tfast)
    exact fun _ hv => ⟨hv.1.trans (by tfast), hv.2.trans (by tfast)⟩
  have o := Optics.lens warrant.toTicket (width warrant le_rfl)
  have seed : Good RP.banner (yard 8) waxX (fun _ => FinalID.f.seed) := by
    refine o.book.base (g.base.reg.mono (subset_univ _)) (fun x _ => (g.base.jet x).mono_set ?_)
    exact fun v hv => ⟨(norm_hor_le v).trans hv.1, hv.2.trans (by tfast)⟩
  have t := g.loud.voices.tone warrant.ok
  exact (seed.add (warrant.good_of_nice t.toNice t.gated)).congr
    (fun σ x _ => congrFun (g.launch σ) x)

open Repinning SupplementaryPaths
wvariable FarApart GridOK BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK Theatre YardLaws

omit [RP.BannerID] in
lemma owner [HarmFrame] : incumbent.Incumbent := by
  constructor
  · intro σ
    have j := Premiered.finale.journey (PolarPhase.pAngles σ)
    rw [← GridOK.timed₁.laws.start_zero]
    exact ((j.tour (Nat.zero_le _)).congr (eqOn_refl _ _) j.wake.zero.symm (eqOn_refl _ _)).grow
      (yard_mono (by change (6.28 : ℝ) ≤ 7; norm_num))
      (YardLaws.margin (by norm_num) (by norm_num))
  · have a := Premiered.finale.resident (PolarPhase.pAngles 0)
    let Y := incumbent.Y 0
    have e : Same (RP.fade Y (MovingDomain.dot Y)) (beam house Y Signal.shutter) :=
      fun _ ht x _ => congrFun (fade Y ht) x
    have s := PortEnvironment.Launch.stepP
    refine ⟨a.cheap.restrict (Theatre.dial duo) s, a.pinned, e.visible a.visible, ?_⟩
    rw [Repinning.Balanced, emit_congr e]
    exact ⟨fun _ h => a.balanced.pin (s.pin h), a.balanced.2⟩

end

/-!
## Reading the incumbent

Common ingress/tool: geometry on the incumbent motion straight
from EP. The parallel comparison is a movement through *angles*;
to apply it we use periodicity on free angles of the final EP show.
-/

section
open PortEnvironment
variable [Scale] [p : Params]

open Ports Geo
open Playbill.FinalID

wvariable Geo.Final.Premium CoupledStages.StageGeometry

/-- Temporal geometry of the incumbent from EP (through the E yaw). -/
public lemma incumbent_passage :
    ∃ h < 1, ∀ σ, Geo.Final.Passage (incumbent.Y σ) 0 h := by
  obtain ⟨h, a, u⟩ := (Geo.Final.Premium.price (Nat.zero_le _)).passage
  refine ⟨h, a, fun σ => ?_⟩
  simpa only [incumbent, Geo.Final.pose, Show.sample_YP] using u σ

open Filter Topology

wvariable HarmonicTransfer.FarApart Depth₁ Premiered Semiplay

/-- Variation of the incumbent under joint spatial and angular shifts.
Compare at two points (label, offset). Their difference in angle (phase
plus offset) should be small modulo periods; we shift the second offset
to account for the periods. This gives locally the same pose, so even
the derivatives are unchanged. -/
public lemma incumbent_variation {t x y σ τ}
    (ht : t ∈ J) (hx : x ∈ house) (hy : y ∈ house)
    (move : y - x ∈ step (waxX * depthProfile t ^ 3))
    (turn : turned ((RP.banner.theta y + τ) - (RP.banner.theta x + σ))) :
    ‖incumbent.Y σ (t, x) - incumbent.Y τ (t, y)‖ ≤ (rate 390)⁻¹ / depthProfile t ∧
    Geo.Final.Close (depthProfile t) (reel (incumbent.Y σ) (t, x)) (reel (incumbent.Y τ) (t, y)) := by
  let F := f.YP 0
  have fg (ρ) : RP.banner.sect ρ F = incumbent.Y ρ := Show.sect_YP _ _ _
  obtain ⟨v, hv, k⟩ := turn
  let θ := RP.banner.theta x + σ
  let ρ := θ + v - RP.banner.theta y
  have thru := duoView
  have lt := Nat.zero_le nodeN
  have op : IsOpen (Playbill.floor 0) := (thru.seat_ok lt).open_dom
  have periodic : incumbent.Y τ =ᶠ[𝓝 (t, y)] incumbent.Y ρ := by
    rw [← fg, ← fg]
    obtain ⟨_, loan⟩ := thru.filed lt
    filter_upwards [op.mem_nhds ⟨ht, hy⟩] with p hp
    have ni : NearlyInternal (fun z => F (p.1, p.2, z)) :=
      loan.ni.comp (by fun_prop) (fun _ _ => hp)
    refine NonlinearStack.Banner.lattice_eq ni ((thru.tag lt).loops _ _ hp) ?_
    have g : RP.banner.theta p.2 + τ - (RP.banner.theta p.2 + ρ) =
        RP.banner.theta y + τ - θ - v := by unfold ρ; abel
    intro j
    rw [← Pi.sub_apply, g]; exact k _

  -- For this representative we can apply the variation estimate without periods.
  rw [periodic.eq_of_nhds, reel_congr periodic, ← fg, ← fg]
  have price : Geo.Final.Price F 0 := Geo.Final.Premium.price (Nat.zero_le _)
  have within : Geo.Final.Within (depthProfile t) x y θ (RP.banner.theta y + ρ) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · trop [move.1]
    · trop [move.2, Depth₁.line.one_le (Nat.zero_le _) t]
    · rw [show RP.banner.theta y + ρ - θ = v from (by unfold ρ; abel)]
      simpa only [angularRate, Geo.Final.bp, neg_mul, Real.exp_neg]
        using (show ‖v‖ < angularRate⁻¹ from hv)
  have bill := price.variation t ht x hx y hy _ _ within
  rw [taken, taken, show Geo.Final.pose = _ from Semiplay.theta.symm,
    show θ - RP.banner.theta x = σ from add_sub_cancel_left .., add_sub_cancel_left] at bill
  exact bill

end

/-!
## Kinematics through the day

Draw directly on the paid-forward geometry of the Final show (through E yaw).
Rates need only weakening; in particular, the rose inverse bound
comes cheaply by normalizing the columns first. For the sharp relative
estimate one can cite the sector condition.
-/

section

open Geo
variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]

lemma one [Depth₁] (t) : 1 ≤ depthProfile t := Depth₁.line.one_le (Nat.zero_le _) _

lemma pos [Depth₁] (t) : 0 < depthProfile t := zero_lt_one.trans_le (one t)

/-! ### Through a section -/

wvariable Geo.Final.Premium CoupledStages.StageGeometry

section
variable [FarApart]

lemma each [Depth₁] [Return.Baseline] [ReferenceMotion.Plate.Clear]
    (σ) : LegacyAt (incumbent.Y σ) := by
  obtain ⟨h, hh, p⟩ := incumbent_passage
  have a := p σ
  have b {t w} (ht : t ∈ J) (hw : w ∈ RP.D.width t) := a.width t ht w hw
  refine {
    safe := ?_
    pos := fun _ ht x hx _ hw => ((b ht hw).pos_vel x hx).1.mono (by tfast)
    vel := fun _ ht x hx _ hw => ((b ht hw).pos_vel x hx).2.mono (by tfast)
    adj := fun i t ht x hx _ hw =>
      (Solver.bar_fee (pos t)).mp (((b ht hw).arcs x hx).both.fst.mono (by tfast)) i
    adjVel := fun i t ht x hx _ hw =>
      (Solver.bar_fee (pos t)).mp (((b ht hw).arcs x hx).both.snd.mono (by tfast)) i
    curl := fun _ ht x hx _ hw => (b ht hw).vortex_size x hx
    prop := fun s hs t ht e x hx => by
      rw [mul_div_assoc]; exact (a.prop s hs t ht e x hx).1
    relative := ?_
    pairs := fun _ ht x hx y hy _ hw => (b ht hw).keel x hx y hy
  }
  · intro t ht x hx
    have e := (a.slice t ht).yard_images 8 le_rfl
    obtain ⟨y, hy, f⟩ := e.subset (mem_image_of_mem _ hx)
    dsimp [MovingDomain.freeze] at f
    rw [← f]
    exact ReferenceMotion.Plate.Clear.label (Nat.zero_le _) t ht y (yard_band (by norm_num) hy)
  · intro t ht x hx w hw
    refine ((((b ht hw).arcs x hx).sector.relative hh.le).mono (by tfast)).congr ?_
    intro z _
    simp only [zero_mul, add_zero, bar₂, reel, bar_ratio]

lemma grad (σ) :
    Hourly (MovingDomain.jacY (incumbent.Y σ) (MovingDomain.dot (incumbent.Y σ)))
      (fun _ => rate 466) := by
  obtain ⟨_, _, p⟩ := incumbent_passage
  have a := p σ
  intro t ht x hx w hw
  exact (((a.width t ht w hw).arcs x hx).grad.mono (by tfast)).congr
    (fun _ _ => (bar_ratio (depthProfile t) _ _).symm)

lemma inverse [Depth₁] (σ) {t} (ht : t ∈ J) {x} (hx : x ∈ yard 8)
    (vol : (MovingDomain.frame (incumbent.Y σ) (t, x)).det = 1) :
    ‖(MovingDomain.frame (incumbent.Y σ) (t, x))⁻¹‖ ≤ rate 366 * depthProfile t := by
  obtain ⟨_, _, p⟩ := incumbent_passage
  have a := p σ
  have f := ((a.slice t ht).frame x hx).norm
  rw [mul_comm (rate 366)]
  apply norm_inv_of_bar (one t)
  exact (inv_sq_le ((det_bar _ _).trans vol) ((norm_fst_le _).trans f)).trans (by tfast)

end

wvariable FarApart Depth₁ Premiered Semiplay RP.Ink Theatre ReferenceMotion.Plate.Clear

lemma legacy (a : incumbent.Incumbent)
    (hf : Fresh RP.banner journal incumbent.Y) : Legacy RP.banner incumbent.Y where
  each := each
  fresh := hf
  move {t x y σ τ} ht hx hy m r := by
    obtain ⟨v, c⟩ := incumbent_variation ht hx hy m r
    constructor
    · rw [norm_sub_rev, mul_inv, ← div_eq_mul_inv]
      exact v
    let F := MovingDomain.frame (incumbent.Y σ) (t, x)
    let G := MovingDomain.frame (incumbent.Y τ) (t, y)
    have u : F.det = 1 := (a.run σ).euler.move.vol _ ⟨ht, hx⟩
    change ‖G * F⁻¹‖ ≤ _
    rw [← sub_add_cancel G F, add_mul, Matrix.mul_nonsing_inv F (by simp [u])]
    exact um_add (c.relative.trans (by tfast)) (by simp)
  oscillation t ht x hx i σ τ h := by
    have e : Agree (PolarPhase.EP.pNode i.castSucc) (PolarPhase.pAngles σ) (PolarPhase.pAngles τ) :=
      Agree.atYaw (fun _ => rfl) fun k hk => h k (by rw [RP.Ink.surface.slot]; exact hk)
    have b := ((Premiered.finale.peel (Nat.zero_le _) _ _ _ e t ht).pos x hx 0
      ((Theatre.clock duo 0).zero ht)).bound MovingDomain.zero_mem_slit
    rw [length, RP.Ink.surface.ell]
    rw [zero_mul, add_zero] at b
    exact b.trans (by
      rw [div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by tfast) (norm_nonneg _)) (pos t).le)

end

/-!
## Through the incumbent's journal

Import the turn on P angles from yaw.
The journal is a little too sharp vertically (at low
depths) to ask for a general development
of sections via the aperture calculus; this is no impediment to
following the turn or differentiating through it.
-/

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Launch (Strip)

section
variable [Scale] [Params]

/-! ### Derivative of a fresh reel -/

wvariable FarApart Depth₁

omit [FarApart] in
lemma low {r : ℝ} (hr : 0 ≤ r) (t) : r ≤ r * depthProfile t ^ 3 :=
  le_mul_of_one_le_right hr (one_le_pow₀ (one t))

lemma band_lo (t) : H ≤ band t :=
  le_trans (by tfast) (low (Real.exp_pos _).le t)

section
wvariable Theatre

lemma same {t s} (ht : t ∈ J) (hs : RP.D.clock.same t s) : depthProfile s = depthProfile t :=
  Depth₁.line.nearby (Nat.zero_le _)
    (hs.trans_lt ((Theatre.span Strip ht.1).trans (by tfast)))

wvariable RP.Ink

lemma proj : Optical.Projector RP.banner journal where
  ticket := warrant.toTicket
  ledger := Theatre.cubic Strip (Nat.zero_le _) (by tfast) (by tfast)
  sub := by rw [warrant.width]; exact fun _ hp => ⟨trivial, hp.2⟩
  narrow t _ _ hv :=
    ((StressInverse.cap_le (Real.exp_pos _) (band_lo t)).mp hv).1.trans (by tfast)

lemma velFresh {Y : Film} (h : Fresh RP.banner journal Y) :
    Fresh RP.banner journal (fun σ => MovingDomain.dot (Y σ)) :=
  proj.deriv h _

lemma frameFresh {Y : Film} (h : Fresh RP.banner journal Y) :
    Fresh RP.banner journal (fun σ => MovingDomain.frame (Y σ)) :=
  frame_fresh proj.ledger.open_dom (proj.reg h) (proj.deriv h)

end

/-! ### Reading from yaw -/

section
wvariable Premiered Semiplay RP.Ink GridOK Theatre

lemma inherited : Fresh RP.banner journal incumbent.Y := by
  have e : roll RP.banner incumbent.Y = FinalID.f.YP 0 := by
    simpa only [Show.sect_YP, incumbent] using roll_sect RP.banner (FinalID.f.YP 0)
  refine ⟨by rw [e]; exact duoView.tag (Nat.zero_le _), ?_⟩
  rw [e, RP.Ink.surface.da]
  apply (duoView.filed (Nat.zero_le _)).restrict
  apply turn_sub
  · exact Subset.rfl
  · exact fun _ _ => PortEnvironment.Launch.stepP.width (Theatre.dial duo) _
  exact fun _ _ _ hv => (StressInverse.cap_mono_both (Real.exp_pos _)
    (low (Real.exp_pos _).le _) (band_lo _)
    (by tfast) (mul_le_mul_of_nonneg_right (by tfast) (pow_nonneg (pos _).le _)) _).trans_lt hv

end

/-! ### Vertical premium through the day -/

lemma narrow {t Z} (hz : waxX * depthProfile t ^ 3 ≤ Z) {v} (hv : ‖StressInverse.cap H Z v‖ < 1) :
    ‖StressInverse.cap H (band t) v‖ < 1 := by
  have lo : band t ≤ waxX * depthProfile t ^ 3 :=
    mul_le_mul_of_nonneg_right (by tfast) (pow_nonneg (pos t).le _)
  exact (StressInverse.cap_mono (Real.exp_pos _) (band_lo t) (lo.trans hz) v).trans_lt hv

wvariable GridOK

-- The rate to record universally covers the vertical geometric rate even
-- at peak depth. And the geometric rate always covers the journal band,
-- so freshness at that rate follows from the sharper journal (`narrow`).
lemma z_hi (t) : waxX * depthProfile t ^ 3 ≤ RP.rough :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos t).le (Atlas.d₁_max t) _)
    (Real.exp_pos _).le) (by tfast)

wvariable Theatre RP.Ink

lemma albumOK [Recorder] : Recording RP.banner album :=
  Recorder.record
    { ticket := warrant.toTicket
      yaw := warrant.yaw
      clock := Theatre.clock Strip _
      width := fun t _ => width warrant (low (Real.exp_pos _).le t)
      same := fun ht hs => congrArg (fun x => waxX * x ^ 3) (same ht hs)
      upper := ⟨_, fun t _ => z_hi t⟩ }

/-! ### Acceptance, including the velocity gradient on the turn -/

wvariable BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK YardLaws
  ReferenceMotion.Plate.Clear Premiered Semiplay Geo.Final.Premium

lemma accepted [HarmFrame] [Optics] : Accepted where
  warrant := warrant
  owner := owner
  coin := coin
  legacy := legacy owner inherited
  jacobian := by
    let F := fun σ => MovingDomain.jacY (incumbent.Y σ) (MovingDomain.dot (incumbent.Y σ))
    have g : Fresh RP.banner journal F := by
      have inv := (frameFresh inherited).mat_inv (fun σ => (owner.run σ).euler.move.vol)
      unfold F MovingDomain.jacY
      spool [frameFresh (velFresh inherited), inv]
    refine ⟨g.tag, ?_⟩
    apply (g.improve proj.turn (Real.exp_pos _).le (fun σ _ hp => grad σ _ hp.1 _ hp.2)).restrict
    apply turn_sub
    · exact Subset.rfl
    · exact fun _ _ => Subset.rfl
    exact fun _ _ _ => narrow (z_hi _)

end

/-!
## The incumbent at the hotel

Acceptance pays for the whole stay: all geometry of the unmoved
(from clearance's point of view) day.
-/

section
wvariable FarApart Depth₁ Accepted Theatre

/-! ### The still geometry -/

variable {Z : ℝ}

section
wvariable Geo.Final.Premium

lemma rig (t) (ht : t ∈ J) (hz : waxX * depthProfile t ^ 3 ≤ Z)
    (w : Width RP.banner (yard 8) Z) :
    Rigged RP.banner (yard 8) Z (still incumbent.Y t) := by
  have l := Accepted.legacy
  have m σ := (Accepted.owner.run σ).euler.move
  have sub := Accepted.warrant.width
  left
  refine fun x hx => ⟨_, depthProfile t, _, hx, Subset.rfl, w.move, fun _ => eqOn_refl ..,
    ⟨one t, ?_, ?_, ?_, ?_⟩, fun _ _ hy h => (h hy).elim, l.oscillation t ht x hx⟩
  · intro σ
    rw [sub, ← MovingDomain.fibre_prod_of_mem ht (yard 8)]
    exact (m σ).slice t
  · intro σ x hx j hj
    have a := ((l.each σ).adj j).bound (Theatre.clock Strip 0) ht (sub.le hx)
    simp only [lengthOf, ite_eq_right hj] at a
    rw [div_eq_mul_inv]
    exact a.trans (mul_le_mul_of_nonneg_right (by tfast) (inv_nonneg.mpr (pos t).le))
  · exact fun σ _ hx => inverse σ ht (sub.le hx) ((m σ).vol _ ⟨ht, sub.le hx⟩)
  · refine fun hx hy h _ => l.move ht (sub.le hx) (sub.le hy)
      ⟨h.1, h.2.trans_le (inv_anti₀ ?_ hz)⟩
    exact mul_pos (Real.exp_pos _) (pow_pos (pos t) _)

end

/-! ### Book for the day -/

wvariable GridOK Calendar YardLaws Geo.Final.Premium
  BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK

lemma booking (hz : slim ≤ Z) :
    FullGuest lodge incumbent.Y Signal.shutter Z := by
  have u (t) := (z_hi t).trans ((show RP.rough ≤ slim by tfast).trans hz)
  have w := width Accepted.warrant ((show waxX ≤ slim by tfast).trans hz)
  have l := Accepted.legacy
  exact {
    dial := Theatre.dial Strip
    clock := Theatre.clock Strip 0
    times := inter_subset_left
    ord := Atlas.ord_J
    warrant := Accepted.warrant
    width := w
    inset := YardLaws.margin (by norm_num) (by norm_num)
    side := w.region.isOpen.sdiff (YardLaws.isClopen 7).isClosed

    fresh := l.fresh.mono Subset.rfl (fun _ _ => Subset.rfl) fun _ _ _ => narrow (u _)
    move := fun σ => (Accepted.owner.run σ).euler.move
    vortex := fun σ => (Accepted.owner.run σ).euler.inside
    pos := fun σ _ hp _ hw => ((l.each σ).pos _ hp.1 _ hp.2 _ hw).mono (by tfast)
    vel := fun σ _ hp _ hw => ((l.each σ).vel _ hp.1 _ hp.2 _ hw).mono (by tfast)
    safe := fun σ _ hp => (l.each σ).safe _ hp.1 _ hp.2
    shutter := SupplementaryPaths.lighting₁.shutter (Theatre.dial Strip)
      GridOK.timed₁.laws Calendar.one (Nat.zero_le _)
    pairs := fun σ => (l.each σ).pairs
    rig := fun t ht => rig t ht (u t) w
  }

variable [Recorder] [RP.Ink]

lemma book [Optics] : Booking where
  one := one
  top := Atlas.d₁_max
  same := same
  mount := Atlas.launch_depth
  anti := Depth₁.anti 0
  albumOK := albumOK
  position := Accepted.legacy.fresh.mono Subset.rfl (fun _ _ => Subset.rfl)
    fun _ _ _ => narrow le_rfl
  width hz := Optics.lens Accepted.warrant.toTicket (width Accepted.warrant hz)
  studio hz := (booking hz).studio
  spot h v := (booking le_rfl).spot h (fun _ hp => v _ hp.1 _ hp.2)

lemma hotel [NearlyInternal.ColKernelTheory] : Hotel where
  ready hz := (booking hz).ready
  keeps := (booking le_rfl).keeps
  frame := frameFresh Accepted.legacy.fresh
  rate := frameFresh (velFresh Accepted.legacy.fresh)

end

public theorem accept [NearlyInternal.ColKernelTheory] [HarmFrame] :
    WStep (FarApart GridOK Calendar Depth₁ YardLaws
        BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK ReferenceMotion.Plate.Clear
        RP.Ink Theatre Premiered Semiplay Geo.Final.Premium
        Optics Recorder)
      (Accepted Hotel : Booking) := by
  filter_upwards
  intros
  have := accepted
  exact ⟨accepted, hotel, book⟩

end PressureFeedback.VorticityClearance.Concierge

end OAI.MathematicalPhysics.NavierStokes
