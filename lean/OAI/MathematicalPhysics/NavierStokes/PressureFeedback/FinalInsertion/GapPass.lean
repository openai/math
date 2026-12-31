module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Market
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FerryCross
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PublishProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EchoOfStationSolution
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.ReceiptProof


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack Cadence PortEnvironment VorticityClearance Motor
open MovingDomain
open Real (exp)
open scoped FastCol

namespace Gap
open scoped Matrix Matrix.Norms.Elementwise
-- Group private helpers in the application context.

/-! ## Station and sea -/

variable [Scale] [p : Params]

wvariable Settled

lemma span_eq : d.U = span := desk_U false

lemma launch_eq : d.launch = t2.start nodeV := desk_launch false

wvariable GridOK HarmonicTransfer.FarApart

lemma cap_eq (t) : (chart d).cap t = StressInverse.cap width Era.small := by
  change (desk false).L.cap (desk false).launch = _
  rw [desk_cap, desk_launch, Era.cap_onset]

wvariable Calendar HarmonicTransfer.BufferedCylinder.Dates Routes

lemma mark_eq : mark d = pen := by
  unfold d
  rw [station_eq]
  exact (Launch.era_lot le_rfl (Era.map.onset.trans Era.map.rise.1.le)).2.2

lemma era_eq : d.era = front := by
  unfold d
  rw [station_eq]
  exact Launch.era_start

wvariable HarmonicTransfer.BufferedCylinder.PaidOK

lemma arena_eq : d.omega = arena := by
  unfold d
  rw [station_eq, Launch.omega]

lemma sea_eq : sea d = span ×ˢ arena := by rw [sea, span_eq, arena_eq]

lemma ready [HarmonicTransfer.Return.Baseline] {x g} (h : Steering x g) : Ready d x g := by
  rw [Ready, span_eq, arena_eq, mark_eq]
  exact h

wvariable Atlas.Publish

omit [HarmonicTransfer.BufferedCylinder.Signal] [Settled] [GridOK]
  [HarmonicTransfer.FarApart] [Calendar] [HarmonicTransfer.BufferedCylinder.Dates]
  [Routes] [HarmonicTransfer.BufferedCylinder.PaidOK] in
lemma climate : d.Climate := (Atlas.Publish.world false).toClimate

omit [HarmonicTransfer.BufferedCylinder.Signal] [Settled] [GridOK]
  [HarmonicTransfer.FarApart] [Calendar] [HarmonicTransfer.BufferedCylinder.Dates]
  [Routes] [HarmonicTransfer.BufferedCylinder.PaidOK] in
lemma y_eq : d.Y = Cleared.vanguard := Atlas.Publish.y

wvariable Across

lemma trip :
    SupplementaryPaths.LaunchedMotion d.U d.omega (mark d) d.launch
      (WindingPlacement.gate₂ nodeV ∘ VV.shift Rough.bias)
      (Cleared.launch 0) Rough.y (Cleared.x.shorter t2 nodeV) 0 := by
  have i := climate.mark_era.left (climate.layout.sub _ climate.timing.start)
  rw [span_eq, arena_eq, launch_eq]
  rw [arena_eq] at i
  exact Across.run.grow (by rw [mark_eq]; exact spark_inner) i

lemma move : MovingDomain.Move (sea d) Rough.y := by
  rw [sea]; exact trip.euler.move

omit [HarmonicTransfer.BufferedCylinder.PaidOK] in
lemma agreement : EqOn Rough.y d.Y d.eraLedger.dom := by
  change EqOn _ _ (d.U ×ˢ d.era)
  rw [span_eq, era_eq, y_eq]
  exact Across.active

wvariable Atlas.Premium Vanguard

omit [VorticityPreparation.LaunchDepth.Cabinet] [Rough] [Across]
  [Atlas.Premium] [HarmonicTransfer.BufferedCylinder.PaidOK] in
lemma vacuum : MovingDomain.Inside d.D (core d) (MovingDomain.curlY d.Y (MovingDomain.dot d.Y)) := by
  intro q hq ne
  have t := climate.time hq
  rw [y_eq] at ne
  change q ∈ (desk false).D at hq
  rw [desk_D] at hq
  exact ⟨t, mark_eq.symm.subset (spark_inner (Vanguard.spark 0 q hq ne))⟩

section
wvariable Location

open ContinuousLinearMap in
omit [VorticityPreparation.LaunchDepth.Cabinet] [Rough] [Across] [Atlas.Premium] [Vanguard] in
lemma nice {f : StressInverse.Vec}
    (h : MovingDomain.HasLineExtensionBound (chart d) f) : floor.Nice (aside f) := by
  let P : Pt →L[𝓡] 𝓡 × AsymptoticVector3 := (fst ..).prod ((fst ..).comp (snd ..))
  have dom : MapsTo P floor.S (sea d) := sea_eq.symm ▸ (fun _ hz => ⟨hz.1, hz.2.1⟩)
  refine ⟨(h.reg climate.chart_OK.sheet).comp (.clm .id P) dom,
    fun _ _ _ => by simp [aside, SymbolAlgebra.ea],
    ⟨_, fun _ hz => (h.loan.cjet_ledger climate.chart_OK (dom hz)).comp_linear P ?_⟩⟩
  intro v hv
  constructor
  · apply hv.1.trans
    apply le_trans _ (climate.timing.dial.span_lower _)
    change exp (-Room.world.bt) ≤ _
    rw [Location.bt, d, station_eq]
    tfast
  · rw [cap_eq]
    have h : ‖Room.world.dx * v.2.1‖ ≤ 1 := (norm_fst_le _).trans hv.2
    rw [Location.dx] at h
    exact h

end

/-! ## Pricing the rough chart -/

open Atlas (glass grid paperX paperZ breadth)

omit [Calendar] [HarmonicTransfer.BufferedCylinder.Dates] [Routes]
  [HarmonicTransfer.BufferedCylinder.PaidOK] [WindingPlacement.Interlude] [ReferenceMotion.Plate]
  [Repinning.Base] [HarmonicTransfer.Return.Baseline] [Cleared] [Atlas.Charts] [Atlas.Publish]
  [VorticityPreparation.LaunchDepth.Cabinet] [Rough] [Across] [Atlas.Premium] [Vanguard] in
lemma into_glass (t) :
    {v | ‖(chart d).cap t v‖ ≤ 1} ⊆ glass := by
  rw [cap_eq]
  have h := Launch.K.H_le Launch.K.onset
  change width ≤ Era.cap _ at h
  rw [Era.cap_onset] at h
  intro v hv
  have a := (StressInverse.cap_le (Real.exp_pos _) h).mp hv
  exact ⟨(norm_hor_le _).trans (a.1.trans (by tfast)), a.2⟩

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.BufferedCylinder.Appointment]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [InsertionBounds] [Settled] [Calendar]
  [HarmonicTransfer.BufferedCylinder.Dates] [Routes] [HarmonicTransfer.BufferedCylinder.PaidOK]
  [WindingPlacement.Interlude] [ReferenceMotion.Plate] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Cleared] [Atlas.Charts] [Atlas.Publish]
  [VorticityPreparation.LaunchDepth.Cabinet] [Rough] [Across] [Atlas.Premium] [Vanguard] in
lemma into_paper : glass ⊆ WindingPlacement.window paperX paperZ := by
  intro v hv
  exact ⟨hv.1.trans (by tfast), hv.2.trans (by
    unfold Atlas.glassZ Era.small
    trop [GridOK.v.lo])⟩

omit [Repinning.Base] [HarmonicTransfer.Return.Baseline] [Atlas.Publish]
  [VorticityPreparation.LaunchDepth.Cabinet] [Across] [Vanguard] in
lemma drift_cost {q} (hq : q ∈ sea d) {v} (hv : ‖(chart d).cap q.1 v‖ < 1) :
    ‖Rough.y (q.1, q.2 + v) - Rough.y q‖ ≤ (HarmonicTransfer.Return.fee 268)⁻¹ :=
  (Atlas.Premium.rough.glass.fee (sea_eq.subset hq)
    (into_glass q.1 hv.le)).displacement.trans (by tfast)

omit [WindingPlacement.Interlude] [ReferenceMotion.Plate] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Cleared] [Atlas.Charts] [Atlas.Publish]
  [VorticityPreparation.LaunchDepth.Cabinet] [Rough] [Across] [Atlas.Premium] [Vanguard] in
lemma as_chart :
    chart d = ⟨Launch.K.clock, (chart d).cap, span ×ˢ arena⟩ := by
  have clk : d.clock = Launch.K.clock := desk_clock false
  conv => lhs; rw [chart, sea_eq, clk]
  rfl

omit [Vanguard] in
lemma receipt :
    Receipt (chart d) Rough.y breadth (Atlas.big 356) (Atlas.big 811.8) := by
  rw [as_chart]
  refine Atlas.Premium.rough.receipt Across.run.euler.move (as_chart ▸ climate.chart_OK)
    (fun q h => ⟨_, _, Atlas.Premium.rough.glass.paper q h,
      (into_glass q.1).trans into_paper⟩)
    (fun _ _ _ _ ha hb hv => Atlas.Premium.rough.glass.joint ha hb (into_glass _ hv.le))

omit [Vanguard] in
lemma ribbon :
    Geo.Ribbon (chart d) Rough.y d.tier.G d.tier.resolution := by
  rw [show d.tier = .K from desk_tier false]
  exact receipt.ribbon (by tfast) (by tfast)

lemma survey [Atlas.Safety] : Survey d Rough.y where
  climate := climate
  move := move
  agree := agreement
  vacuum := vacuum
  safe _ h := Atlas.Safety.safe (sea_eq.subset h)
  ribbon := ribbon
  increment _ h _ hv := drift_cost h hv

/-! ## Arrival -/

wvariable Location

variable (s : Survey d Rough.y) {x : StressInverse.Pose} {g : StressInverse.Stress}
variable [VJet.ColFunctions]

omit [HarmonicTransfer.BufferedCylinder.PaidOK] [WindingPlacement.Interlude]
  [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Publish] [VorticityPreparation.LaunchDepth.Cabinet]
  [Rough] [Across] [Atlas.Premium] [Vanguard] [Room] [Location] in
lemma ambient (h : Steering x g) :
    ∀ t ∈ d.U, ∀ y, (Cleared.x + x.b).shorter t2 nodeV t y =
      Cleared.x.shorter t2 nodeV t y + x.b.incident t y := by
  have hd : d.dial = Launch.K.dial := desk_dial false
  rw [span_eq]
  exact RP.air_add (L := Launch.K) (hd ▸ h.valid.pin)

include s

omit [Atlas.Premium] [Vanguard] in
lemma arrives (h : Steering x g) (c : Crossing d Rough.y x g) : Arrives x g := by
  have z : MovingDomain.Starts (sea d) Rough.y (MovingDomain.dot Rough.y) d.launch
    (StressInverse.vertical (Cleared.launch 0)) := by
    rw [MovingDomain.Starts, sea, MovingDomain.fibre_prod_of_mem trip.start]
    exact trip.launch
  obtain ⟨a, b⟩ := c.runs (H := Function.uncurry (Cleared.x.shorter t2 nodeV)) trip.euler z
  refine ⟨?_, ?_, c.era, ?_, sea_eq ▸ c.safe, ?_, ?_⟩
  · rw [← span_eq, ← arena_eq, ← mark_eq]
    exact a.congr_incident (ambient h)
  · rw [← arena_eq]
    exact c.start.trans trip.anchor
  · intro t ht y
    have e := congrFun b (t, y)
    rw [Pi.add_apply, MovingDomain.glow, MovingDomain.glow,
      sea, MovingDomain.fibre_prod_of_mem (span_eq.symm.subset ht), arena_eq] at e
    rw [← Across.glow ht]
    exact e
  · refine nice ?_
    exact sub_add_cancel (root x) Rough.y ▸ (c.position.add s.ribbon.position).filed
  · rw [← sea_eq]
    exact fun _ hq => ⟨c.position.bound hq, c.velocity.bound hq⟩

end Gap

public theorem rideAcross
    [EpochAPI] [NearlyInternal.ColKernelTheory] [HarmCol] :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes
      HarmonicTransfer.BufferedCylinder.Dates HarmonicTransfer.BufferedCylinder.PaidOK
      Location Settled Atlas.Publish Atlas.Premium Vanguard Across Atlas.Safety
      Motorway Repinning.Sales)
      (: Gap.Pass) := by
  filter_upwards
  intros
  have s : Gap.Survey Gap.d Rough.y := Gap.survey
  constructor
  · exact fun h => Gap.arrives s h (Gap.Ready.crossing s (Gap.ready h))
  · intro x h u
    rw [← Gap.sea_eq]
    exact Gap.pulse s u (fun z hz => (h z hz).imp (fun _ => Gap.ready))

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
