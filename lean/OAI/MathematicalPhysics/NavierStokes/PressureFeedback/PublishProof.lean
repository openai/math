module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Persistent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Ride
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.GeneratingColorAlgebra

/-!
# Publishing K environment

The cleared atlas gives geometry on which to run K. We check
the Installer placement witnesses and request one desk with
solar sky and one augmented with a moon (a temporal color).
We also give splice information in RX terms.

Here the desks directly see the cleared pose, not the rough
one; but see `Packet.receipt`, applicable also to the rough pose
with its own widths (as used for crossing gaps).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField Set PressureFeedback PortEnvironment MovingDomain Ports
open VorticityClearance WindingPlacement
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

section
variable [Scale] [p : Params]

section
wvariable GridOK Calendar BufferedCylinder.Dates HarmonicTransfer.FarApart
  WindingPlacement.Interlude ReferenceMotion.Plate
  Material.Farm LaunchLabels.Address

/-- Generic K receipt at a supplied spatial width. -/
public lemma Packet.receipt {S Y ψ b} (g : Packet S nodeV Y ψ b) (m : MovingDomain.Move S Y)
    {cap : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (ok : (⟨Launch.K.clock, cap, S⟩ : MovingDomain.Ledger AsymptoticVector3).OK)
    (window : ∀ q ∈ S, ∃ X Z, Written Y q X Z ∧
      {v | ‖cap q.1 v‖ ≤ 1} ⊆ WindingPlacement.window X Z)
    (stable : ∀ t a b v, (t, a) ∈ S → (t, b) ∈ S → ‖cap t v‖ < 1 → Joint Y t a b v) :
    Receipt ⟨Launch.K.clock, cap, S⟩ Y breadth (big 356) (big 811.8) where
  ok := ok
  reg := m.reg
  det := m.vol
  pos := (Real.exp_pos _).le
  cost := by tfast
  small _ ht :=
    (mul_lt_mul_of_pos_left (Launch.K.dial_brief ht.1) (Real.exp_pos _)).trans (by tfast)
  span t _ := (Launch.K.dial_span t).trans
    (div_lt_div_of_pos_left (reach_pos _) (Real.exp_pos _) (by tfast))
  day _ _ _ e := congrArg (· / _) (Launch.K.dial_ok.same_reach e)
  catchJets := g.dawn.through
  filed := ⟨1, fun q hq =>
    let ⟨_, _, w, sub⟩ := window q hq
    (grid_freeze w.position).mono_set sub⟩
  bound q hq := (g.glass.size q hq).coarse.trans (by tfast)
  joint := stable

end

/-! ## The K bearing -/

namespace Publication

wvariable HarmonicTransfer.FarApart

lemma room_window {z} (hz : roof ≤ z) : Bearing.roomy ⊆ window fineX z := fun v h =>
  ⟨(norm_hor_le v).trans (h.1.trans (by tfast)), h.2.trans hz⟩

section
wvariable YardLaws

/-- Checking the Installer static reanchor. Used both ways. -/
lemma mkbox {ψ} (r : Near ψ) (onto : BijOn ψ (yard 8) (yard 8)) : Bearing.Box ψ where
  reg := r.reg
  onto := onto
  close x hx := (r.jet x hx).norm.trans (by tfast)
  vertical := r.axial
  shoulder x hx j hj := (r.shoulder x hx j hj).trans (by tfast)
  density x hx := (r.density x hx).trans_lt (by tfast)
  roomy := by
    refine ⟨max (boost (-0.008)) (big 280), fun x hx => ?_⟩
    have h : JetBound Bearing.roomy id x (big 280) :=
      JetBound.id (YardLaws.bands.bounded _ (yard_band (by norm_num) hx))
        (fun _ hv => hv.1.trans (by tfast))
    rw [← sub_add_cancel ψ id]
    exact ((r.jet x hx).mono_set (room_window (by tfast))).add h

end

wvariable GridOK

lemma cap_bound (t) : StressInverse.Tier.K.H ≤ Era.cap t := Launch.K.H_le t

lemma through_cap {t v} (hv : ‖Bearing.testCap t v‖ ≤ 1) :
    v ∈ window fineX (Era.cap t)⁻¹ :=
  have h := (StressInverse.cap_le (Real.exp_pos _) (cap_bound t)).mp hv
  have g : ‖v‖ ≤ (boost 0.979)⁻¹ := h.1
  ⟨(norm_hor_le _).trans (g.trans (by tfast)), h.2⟩

lemma strict_cap {t v} (hv : ‖Bearing.testCap t v‖ < 1) : v ∈ sunnyShift t :=
  have h := (StressInverse.cap_lt (Real.exp_pos _) (cap_bound t)).mp hv
  have g : ‖v‖ < (boost 0.979)⁻¹ := h.1
  ⟨g.le.trans (by tfast), h.2⟩

wvariable Material.Farm LaunchLabels.Address BufferedCylinder.Appointment

lemma after_J {q} (hq : q ∈ Launch.K.domain) (h : q.1 ∈ StressInverse.after Launch.K.activate) :
    q.1 ∈ J :=
  tail_J GridOK.actQ.lt.le (Launch.K.dom.mp hq).1.1 (suffixBand.mpr (snow_after h))

wvariable Depth₂ Premium Vanguard

lemma berth : Launch.K.Berth Cleared.vanguard Cleared.x where
  law := Vanguard.law 0
  cage := Vanguard.size 0
  core h _ v := yard_mono (by norm_num [Launch.inner]) (Vanguard.spark 0 _ h v).1
  tangent h := Vanguard.tangent 0 _ h
  close {q} h ha := by
    have j := after_J h ha
    apply ((Premium.raw 0).legacy.close q h j).trans
    rw [← depth_J nodeV_le j]
    trop [one_depth nodeV_le q.1]

wvariable Calendar BufferedCylinder.Dates Depth₁ YardLaws BufferedCylinder.Signal

lemma bearing : Bearing.K Cleared.vanguard anchor Cleared.x where
  toBerth := berth
  box :=
    have r := (Premium.raw 0).moor
    mkbox r.toNear r.onto
  reverse :=
    have r := (Premium.raw 0).moor
    mkbox r.nearUndo (r.onto.symm r.onto.invOn_invFunOn.symm)
  vortex q h := by
    apply ((Premium.raw 0).legacy.vortex q h).trans
    change _ ≤ Bearing.old / depth nodeV q.1
    trop [one_depth nodeV_le q.1]
  receipt := (Premium.raw 0).receipt berth.law.move (Launch.K.ok {Y := Cleared.vanguard})
    (fun q h => ⟨_, _, (Premium.sunny 0).ink q h, fun _ => through_cap⟩)
    (fun _ _ _ _ ha hb hv => (Premium.sunny 0).joint ha hb (strict_cap hv))
  dawn t ht d := by rw [Real.exp_neg]; exact (Premium.raw 0).dawn.low t ht d
  corridor q h ω := by
    have c := (Premium.raw 0).moor.anchor q h
      (.inr (.inl (Sloop.spark_lanes (Vanguard.spark 0 _ h ω))))
    exact ⟨c.1.trans (by tfast), c.2.trans (by tfast)⟩
  epochRoom := ⟨1, fun q h ha =>
    (grid_freeze (Premium.roomy 0 q h (after_J h ha)).position).mono_set (room_window le_rfl)⟩
  after q h t := by
    have tail := suffixBand.mpr (.le t)
    have j := tail_J GridOK.q.lt.le (Launch.K.dom.mp h).1.1 tail
    have c := (Premium.raw 0).moor.anchor q h (.inl j)
    have p := one_depth nodeV_le q.1
    have l := (depth_J nodeV_le j).trans_le ((tail_depth GridOK.q.lt.le tail).trans GridOK.q.hi)
    apply (norm_unbar p (anchored (rawPose 0) (Charts.raw 0) q)).trans
    trop [c.1, l, p]

end Publication

end

/-! ## Booking -/

public theorem publish :
    WStep (HarmonicTransfer.FarApart GridOK Calendar BufferedCylinder.Dates Depth₁ Depth₂
      Premium Vanguard YardLaws Bonded LightUp ServiceK)
      (FinalInsertion.InsertionBounds FinalInsertion.Settled : Publish) := by
  filter_upwards
  intros
  have l := Era.map.onset.trans Era.map.rise.1.le
  obtain ⟨c, a, b, w, m⟩ := Color.exists_dwell l Era.low 1
  have hc : Era.Moon c := ⟨a, b, w, m⟩
  let book : FinalInsertion.InsertionBounds := {
    base := Launch.K.desk (cargoK Cleared.vanguard anchor Solar.color (some c))
    spot := Solar.sky
    moon := c
  }
  have ss : FinalInsertion.Settled := ⟨rfl, rfl, LightUp.sun, hc⟩
  have both (dark) : (FinalInsertion.desk dark).World ∧
    Loaded Launch.K (FinalInsertion.desk dark) := by
    rw [FinalInsertion.station_eq]
    have h : ∀ b ∈ (if dark then some c else none), Era.Moon b := by
      cases dark <;> simp [hc]
    have e := ServiceK.served Bonded.cheap Publication.bearing
      LightUp.sun (LightUp.awake 0) h
    exact ⟨e.world, e.loaded⟩
  exact ⟨book, ss, ⟨Publication.bearing, rfl, rfl, fun d => (both d).1, fun d => (both d).2⟩⟩

end PressureFeedback.Atlas

/-! ## The K deployment across rear entry -/

namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain StressInverse Cadence Set Repinning PressureFeedback
open PortEnvironment.Launch Atlas
open BufferedCylinder (Dates)
open scoped FastCol

public theorem walkway :
    WStep (Publish FinalInsertion.Settled HarmonicTransfer.FarApart
      Itinerary GridOK Routes Calendar BufferedCylinder.Dates)
      (: Walkway) := by
  filter_upwards
  intros
  have e : table = _ := FinalInsertion.station_eq true
  have climate : table.Climate := (Publish.world true).toClimate
  have pier : table.pier = K.pin := (congrArg ProbeBudget.pier e).trans (K.pier _)
  have early : foyer.time ⊆ Iic table.pier := by
    rw [pier]
    exact fun _ h => ((Sloop.half_early h.2).trans K.pin_time.1).le
  have v := nodeV_le
  have inc := ((start_neck v).trans Sloop.neck_lt_launch).le
  exact {
    climate
    tier := FinalInsertion.desk_tier true
    y := Publish.y
    launch := FinalInsertion.desk_launch true
    times := FinalInsertion.desk_U true
    cover := (FinalInsertion.desk_U true).trans (Itinerary.cover v)
    start := ⟨start_screen v, subset_thicken (Real.exp_pos _) inc⟩
    seam₁ := ⟨J_screen v launch_J, subset_thicken (Real.exp_pos _) le_rfl⟩
    seam₂ := launch_J
    taper :=
      early.trans (Iic_subset_Iic.mpr (climate.timing.pier_act.le.trans table.act_le_start))
    foyer_eq h := by
      rw [e]
      exact (prefix_lot h.1 ((Sloop.half_early h.2).le.trans
        PortEnvironment.Era.before_rise)).1
    on_stage := by
      rw [e]
      exact fun h _ p => ⟨h, p.1, .inr p.2⟩
    on_stage_core := by
      rw [e]
      exact fun h _ p => ⟨h, p.1, .inr p.2⟩
    in_yard := by
      rw [e]
      exact fun p => p.2.1
    rate h := by
      rw [e]
      exact ite_eq_left (Routes.routes₂.suffix_anti GridOK.v.lt le_rfl (Itinerary.rear_suffix h))
    by_pier := early
    dial := by rw [e]; exact stepK
    fade := congrArg ProbeBudget.fade e
  }

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
