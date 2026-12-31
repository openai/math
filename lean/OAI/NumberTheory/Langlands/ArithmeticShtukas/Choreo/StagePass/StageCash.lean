module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Applause
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Airplay

/-!
# Ground charter and authorization from stage pass
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

set_option autoImplicit false
open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide Cache
open Mountain Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {o : Outpost B} {l : S.Scope o.p}
  [Serre.Available.{0}] [VelocityKit.{0}]
variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

/-- Combining actual Encore prize custody with terminal response. -/
lemma StagePass.applause {D : Daylight S} {u : Hut s o l} {x : Tape u.plate v}
    {sx : x.Slot H} (p : StagePass D u sx) {d : Iris.Dealer S}
    (auth : x.TerminalAuth H d) : Applause D u sx d := by
  refine ⟨p.encore, ?_⟩
  intro a J V e g X Y air red
  filter_upwards [Encore.weather p.encore air red] with i hi
  obtain ⟨b,w⟩ := hi
  have pos : ∀ k, 0 < g.w k := fun k =>
    air.sky.order.domain.pos.trans (air.sky.speed_lower k)
  have h : (b.persona sx).Standing g.D (g.player X Y) := by
    refine ⟨w, ?_⟩
    intro τ t msk
    have due := ((p.encore air t).paid i b).pay
    have win := p.bounty air t i b
    exact ⟨w.ready, t, Mountain.Task.rate_pos S τ 0 g.w msk pos t,
      due.ready, due.live, win.1, win.2⟩
  exact ⟨b, h, auth rfl _ _ _ h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
