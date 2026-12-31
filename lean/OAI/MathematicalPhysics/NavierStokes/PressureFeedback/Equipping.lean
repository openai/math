module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.Floor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.PhaseRuleAndSignalFeed
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Wearing colors

A horizontal direction that hears all the masters, through
the whole workspace and not just the lanes. (`loud`; only part
of the region exported.) Also the other Stagecraft requirements,
assuming matching dates and flux.
-/

namespace PressureFeedback.Relay.Helm

open Analysis.AsymptoticField Set PressureFeedback ChamberPackets
open NonlinearStack MovingDomain DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

open ChamberPackets.Cargo
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Master (Reed Law freq)

variable [Separated p]

private lemma radius {i j} [Law] (h : i < j) :
    ‖freq i‖ * exp (Deck.angleRate i) *
      fee 701 ≤ ‖freq j‖ := by
  rw [mul_assoc, mul_comm]
  unfold Deck.angleRate
  split
  · exact (mul_le_mul_of_nonneg_right (by trop []) (norm_nonneg _)).trans
      (Law.order.wide h ‹_›).le
  · exact (mul_le_mul_of_nonneg_right (by trop []) (norm_nonneg _)).trans
      (Law.order.gap h)

/-- Along axis: exact linear phase increments at separated frequencies. -/
private lemma loud [Law] {r : Reed} (hr : r.Ready) (x) : LoudAt r.phase x := by
  let d := cpowN (-Relay.horiz)
  have nd : ‖d‖ = exp (-Relay.horiz) := norm_cpowN _
  let e := mk3 (d • r.axis (x 2)) 0
  have ev : e 2 = 0 := rfl
  refine ⟨e, (fun i => d * freq i), ⟨ev, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change ‖e‖ ≤ _
    rw [← nd]
    unfold e
    rw [norm_mk3, norm_smul]
    exact max_le (mul_le_of_le_one_right (norm_nonneg _) (hr.jet _).norm)
      (norm_zero.trans_le (norm_nonneg _))
  · exact fun _ => norm_zero.trans_le (Real.exp_pos _).le
  · intro t _
    funext i
    have h : (x + t • e) 2 = x 2 := by simp [ev]
    change _ = r.phase x i + t * (d * freq i)
    rw [Reed.phase, Reed.phase, h, map_add, map_smul,
      show hor e = d • r.axis (x 2) from hor_mk3 _ _,
      dotProduct_add, dotProduct_smul, dotProduct_smul, hr.unit]
    simp only [smul_eq_mul]
    ring
  · intro i
    rw [norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Law.order.lo i) (norm_nonneg _))
    rw [nd]
    trop []
  · intro i j h
    rw [norm_mul, norm_mul, mul_assoc (‖d‖), mul_assoc (‖d‖)]
    exact mul_le_mul_of_nonneg_left (radius h) (norm_nonneg _)

private lemma prices {e : Ship} {g : Deck} (u : e.Ready g) (z) :
    g.delta z ∈ Icc ((fee 878 * Real.sqrt (fee 900))⁻¹) (fee 901) := by
  rcases z with ⟨t, x⟩
  have h := e.rise_range x t
  rw [u.delta t x]
  constructor
  · exact le_trans (by trop []) (Real.exp_le_exp.mpr (sub_le_sub_right h.1 _))
  · exact (Real.exp_le_exp.mpr (sub_le_sub_right h.2 _)).trans (by trop [])

variable [Law] [Helm]

theorem trim (u : ship.Ready deck) (a : Placement) {i j k} (depth) :
    let s : Scene := ⟨deck, a, i, j, k, ship.active, depth⟩
    i ≤ j → deck.start ≤ j → j < k → k ≤ deck.stop → ‖deck.stop - i‖ ≤ 1 →
      (∀ x ∈ deck.W, ∀ θ, a.η (x, θ) = ship.flux (x, θ)) →
      Stagecraft s := by
  have rim (x) (hx : x ∈ deck.W) : Metric.ball x (fee 811)⁻¹ ⊆ deck.W := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    simpa using u.rim x hx (y - x) (dirs_space (hy.le.trans (by trop [])) le_rfl (by separate))
  have good := Law.works _ u.reed
  obtain ⟨_, q⟩ := u.pose
  intro s enter start meet stop short curl
  exact {
    enter, start, meet, stop, short
    shortDeck := u.short
    space := u.space
    room := ⟨u.space.isOpen, fun x hx v hv => u.rim x hx v (hops_cap hv).1⟩
    rim := rim
    active := ⟨u.active.isOpen, fun x hx v hv => u.active x hx v (hops_cap hv).1⟩
    sub := u.active_core
    inlay := u.inset
    phase := show RegularOn deck.phase deck.W from
      u.phase.symm ▸ good.reg.mono (subset_univ _)
    phaseJet := by
      refine ⟨_, Real.exp_pos (-p.B 810.2), fee 836, fun x hx => ?_⟩
      change JetBound _ deck.phase _ _
      rw [u.phase]
      apply (good.jet (u.radius x hx)).mono_set
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      exact ⟨((norm_hor_le v).trans hv).trans (by trop []), (norm_le_pi_norm ..).trans hv⟩
    loud x _ := show LoudAt deck.phase x from u.phase.symm ▸ loud u.reed _
    spin t ht x hx θ v :=
      (q.flux (t, x, θ) ⟨deck.span_subset_sea _ ht, hx, trivial⟩ v).trans
        (congrArg (fun b => -crossProduct v b) (curl x hx θ).symm)
    delta z _ := prices u z
  }

end PressureFeedback.Relay.Helm

/-! ## Boarding -/

namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set Cadence NonlinearStack
open BufferedCylinder (Day Hall)
open LaunchLabels
open ChamberPackets VX Inventory Nominal
open Relay (Helm Watch)
open Relay.Helm Theater
open scoped FastCol Matrix Matrix.Norms.Elementwise
open Slot (last)

open ChamberPackets.Cast (Onscreen Release Runway Floor inside hall)
open Cast.Show (long)

section
open Tests

public theorem date : WStep (GridOK Fitted Matinee Cuts.OK Cuts.Gates Weight.Gates)
    (: PressureCalendar.Dates) := by
  filter_upwards
  intros
  refine ⟨Matinee.pivot.trans Cuts.Gates.v.symm, Matinee.enter.trans Cuts.Gates.i.symm,
    Fitted.start.trans_le ((GridOK.timed₂.laws.start_lt GridOK.v.lt.le).le.trans_eq
      Matinee.pivot.symm), fun t ht => ?_⟩
  have ti_nonneg : 0 ≤ ti := le_trans (by norm_num) (Cuts.OK.g.trans tg_lt_ti.le)
  have hm := moderate_right.of_le (ti_nonneg.trans ht.1) ht.2
  change Theater.depth _ ^ _ = _
  rw [Weight.Gates.depth ht.1 hm, Matinee.depth]

end

namespace Boarding

variable [Scale] [p : Params]

/-! ### Prefix, suffix and sea (open time collar) -/

section
wvariable GridOK Matinee Helm

theorem pre_show {t} (ht : t ∈ scene.prefixTime) : t ∈ showTime :=
  all_show ⟨launch_lt_F.le.trans (Matinee.enter.symm.trans_le ht.1),
    ht.2.trans (Matinee.pivot.trans_le V_lt_last.le)⟩

omit [GridOK] in
theorem pre_V {t} (ht : t ∈ scene.prefixTime) : t ∈ (LaunchDepth.Track.toGate t2) nodeV :=
  subset_thicken (Real.exp_pos _) (ht.2.trans_eq Matinee.pivot)

wvariable HarmonicTransfer.FarApart

omit [Helm] in
theorem before_meet {t} (lt : t < t2.gate nodeV)
    (gap : ‖t2.gate nodeV - t‖ = ‖t2.β‖) : t ≤ Theater.meet := by
  rw [Matinee.meet, Matinee.pivot, le_sub_comm]
  by_contra! h
  have m := norm_mono (sub_nonneg.mpr lt.le) h.le
  rw [gap, GridOK.timed₂.speed, norm_cpowN] at m
  exact not_le.mpr (by tfast) m

theorem enter_meet : scene.enter ≤ scene.meet :=
  Matinee.enter.trans_le (before_meet F_lt_V
    (GridOK.timed₂.laws.norm_gate GridOK.fv GridOK.v.lt.le))

end

section
wvariable GridOK Matinee Fitted Cast.Runway

theorem station_sea : IsOpen span ∧ ∃ b, deck.sea b ⊆ span := by
  have sea := long.final_sea
  rw [Cast.Show.station] at sea
  exact ⟨Cast.Leg.station.open_slot.isOpen, sea.exists⟩

wvariable Clear StageSet Inventory.OK

theorem covers : Cargo.Covers scene s arena y cart.station l := by
  have ready := OK.ready
  rw [StageSet.arena_eq, StageSet.interval] at ready
  obtain ⟨b, hb⟩ := long.era.2.exists
  refine ⟨⟨_, _, ready, b, fun _ h => (hb h).1⟩, ?_⟩
  rw [StageSet.screen]
  exact ⟨_, _, Clear.look.toLook, station_sea⟩

end

/-! ### Placing in deck phase -/

section
wvariable Cast.Onscreen

theorem sect (β) {X : Type} (f : Pt → X) : scene.g.sect β f = Cast.seat β f := by
  funext z
  rw [Relay.Deck.sect, Cast.Onscreen.phase]
  rfl

section
wvariable Handoff Filtered

theorem virtual : Cargo.Places scene.g scene.virtual cart.station := by
  refine ⟨0, fun t _ x _ β => ?_⟩
  rw [sect, sect, Cast.Onscreen.leaf, Cast.Onscreen.virtual]
  exact ⟨rfl, rfl⟩

wvariable Venue Sailing Master.Law GridOK HarmonicTransfer.FarApart Matinee Fitted

theorem dressed : Cargo.Dressed scene cart.station := by
  refine ⟨trim Sailing.ready _ _ enter_meet ?_ ?_ ?_ ?_ ?_, virtual⟩
  · exact Fitted.start.trans_le (before_meet (GridOK.timed₂.laws.start_lt GridOK.v.lt.le)
      (GridOK.timed₂.laws.norm_start GridOK.v.lt.le))
  · exact Matinee.meet.trans_lt (sub_lt_self _ (cpowN_pos _))
  · exact Matinee.pivot.trans_le (V_lt_last.le.trans_eq Fitted.stop.symm)
  · rw [Fitted.stop, Matinee.enter]
    have he := (all_show ⟨launch_lt_F.le, F_lt_V.le.trans V_lt_last.le⟩).1
    exact (Ports.norm_sub_le_reach _ |>.trans (Ports.reach_le_one he) :
      ‖t2.gate nodeF - Slot.last‖ ≤ 1).trans' (norm_sub_rev ..).le
  · intro x _ θ
    rw [Venue.flux]

end

wvariable Review

theorem curl (x β) : scene.actual.η (x, scene.g.phase x + β) = l.η (x, β) := by
  rw [Cast.Onscreen.phase, Cast.Onscreen.flux, Review.flux]

wvariable StageSet Zoned Drawn WindingPlacement.ArcOK Issued LongitudeLaw

theorem marked : Cargo.Marked scene s y l := by
  rw [StageSet.screen]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x _ β => curl x β⟩
  · intro x hx
    exact (Drawn.inner (Cast.Onscreen.W.subset hx)).le.trans (by norm_num)
  · rw [Cast.Onscreen.active]; exact fun h => Drawn.tight (Or.inl (h.trans (by norm_num)))
  · rw [Cast.Onscreen.active]; exact fun h => Drawn.tight (Or.inr (h.trans (by norm_num)))
  · exact fun h => Cast.Onscreen.lanes.symm.subset (Drawn.marker (h.trans (by norm_num)))
  · intro x h d hd
    have hx := Drawn.marker (h.trans (by norm_num))
    rw [Cast.Onscreen.phase, horizontal hx d hd.1, add_sub_cancel_left]
  · refine ⟨0, fun t _ x _ β => ?_⟩
    change scene.g.sect β _ _ = _ ∧ scene.g.sect β _ _ = _
    rw [sect, sect, Cast.Onscreen.actual, Cast.Onscreen.frame]
    exact ⟨rfl, rfl⟩

end

section
wvariable Matinee Cast.Onscreen Printed Fitted HarmonicTransfer.FarApart GridOK Cast.Runway

theorem seam : ∀ t ∈ scene.tailTime, VR.Seam scene.active arena cart.station y t := by
  intro t ht
  rw [Printed.y]
  have shrink : scene.active ⊆ WindingPlacement.active :=
    Cast.Onscreen.active.subset.trans inter_subset_right
  have gap {f x} (g : VR.Gap WindingPlacement.active f t x) : VR.Gap scene.active f t x :=
    g.mono fun _ h => ⟨fun b => h.1 (shrink b), h.2⟩
  intro x hx
  rcases Printed.paint.seam (Cast.span_subset long.overlap ht).1 x hx with h |
    ⟨g, x', hx', near, g', agree⟩
  · exact Or.inl h
  · exact Or.inr ⟨gap g, x', hx', near, gap g', agree⟩

end

section
wvariable Cast.Onscreen Venue Matinee Fitted Dancers Cast.Release GridOK Cast.Runway Cast.Floor

theorem caution : PressureCalendar.Caution := by
  obtain ⟨b, hb⟩ := station_sea.2
  refine ⟨fun t ht x hx θ => ?_, b, fun t ht x hx θ => ?_⟩
  · change ‖actual.Y _‖ ≤ 1
    rw [Venue.Y]
    exact Dancers.size (pre_show ht) (Cast.inside hx) _
  · rw [Cast.Onscreen.virtual]
    have safe := Cast.Release.safe .station le_rfl (t, x, θ) ⟨hb ht, Cast.hall hx, trivial⟩
    exact ⟨safe.here, fun h => safe.cavity (Or.inr h.1)⟩

end

/-! ### Prefix prices -/

wvariable HarmonicTransfer.FarApart

theorem ratio {d e : ℝ} (p₀ : 0 < e) (h : e ≤ d) {A B : AsymptoticMatrix3} (det : B.det = 1)
    (a : ‖Geo.bar d A‖ ≤ Cargo.fee 810) (b : ‖Geo.bar e B‖ ≤ Cargo.fee 810) :
    ‖A * B⁻¹‖ ≤ Cargo.fee 810.9 * (d / e)^2 := by
  have inv := Atlas.norm_inverse (A := Geo.bar e B) (by rw [Geo.det_bar, det, norm_one])
  refine (Atlas.cross_ratio (p₀.trans_le h) p₀ A B).trans ?_
  trop [inv, a, b, p₀, h]

wvariable GridOK Matinee Depth₂ Helm

theorem depth_bounds {t} (ht : t ∈ scene.prefixTime) :
    mainDepth t ∈ Icc (Cargo.fee 811) (Cargo.fee 871) := by
  have g := Depth₂.line true
  exact ⟨GridOK.v.lo.trans (g.toGate (Nat.zero_le _) GridOK.v.lt.le (pre_V ht)),
    (g.suffixBand (Nat.zero_le _) GridOK.f.lt.le
      (subset_thicken (Real.exp_pos _) (Matinee.enter.symm.trans_le ht.1))).trans
      (GridOK.f.hi.trans (by tfast))⟩

wvariable Venue Review Cast.Floor Cast.Onscreen Dancers Credits

theorem gear (m : Cargo.Marked scene s y l) : Cargo.Gear scene s y l := by
  have e : scene.depth = mainDepth := Matinee.depth
  refine ⟨m, fun t ht => e.symm ▸ depth_bounds ht, ?_, ?_⟩
  · intro t ht x hx θ
    let β := θ - deck.phase x
    have flux : actual.η (x, θ) = l.η (x, β) := by
      rw [← curl]
      change _ = actual.η (x, deck.phase x + (θ - deck.phase x))
      rw [add_sub_cancel]
    change ‖actual.F _ *ᵥ actual.η _‖ ≤ _
    rw [flux, Venue.F, e]
    refine (Credits.early (pre_show ht) (pre_V ht) (Cast.inside hx) β).trans ?_
    exact div_le_div_of_nonneg_right (by tfast)
      ((Real.exp_pos _).le.trans (depth_bounds ht).1)
  · intro t ht u hu x hx θ
    have hu' : u ∈ scene.prefixTime := ⟨hu.1, hu.2.trans ht.2⟩
    have act := Cast.Onscreen.active.subset hx
    change ‖actual.F _ * (actual.F _)⁻¹‖ ≤ _
    rw [Venue.F, Venue.F, e]
    exact ratio ((Real.exp_pos _).trans_le (depth_bounds ht).1) (Depth₂.anti 0 hu.2)
      ((Dancers.place (θ - deck.phase x)).vol (t, x) ⟨pre_show ht, Cast.inside hx⟩)
      (Credits.frame (pre_show hu') (pre_V hu') act _)
      (Credits.frame (pre_show ht) (pre_V ht) act _)

end Boarding

open Boarding

public theorem equip : WStep
    (HarmonicTransfer.FarApart GridOK Cast.Runway Depth₂ WindingPlacement.ArcOK Zoned Drawn
    Issued LongitudeLaw ReelClock.Scheduled Fitted
      Cast.Onscreen Cast.Floor Sailing Master.Law Clear Printed
    Review StageSet Inventory.OK Matinee Venue Dancers Credits Cast.Release)
    (PressureCalendar.Caution Inventory.Backs : Cargo.Equipped) := by
  filter_upwards
  intros
  exact ⟨caution,
    ⟨marked, Matinee.enter.trans ReelClock.Scheduled.entrance.symm,
      Fitted.stop.trans ReelClock.Scheduled.finish.symm⟩,
    ⟨_, _, _, _, _, dressed, gear marked, covers, seam⟩⟩

end PressureFeedback.FinalInsertion.Gallery

end OAI.MathematicalPhysics.NavierStokes
