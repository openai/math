module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Scenery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Propel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.Invite
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.Frames
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Relay

theorem sail [ReturnLawTheory] [ImpulseTheory] [NearlyInternal.ColKernelTheory] :
    WStep (Houselit Scenery.Seated Scenery.Stalls
      Scenery.Focusing FinalInsertion.Gallery.Zoom Helm.Twin) (: Afloat) := by
  filter_upwards [eventually_isSeparated, provided_ready,
    ReturnLawTheory.provided] with p sep ready ret
  intro scale
  intros
  constructor
  refine Hold.Lobby.pilots ⟨Houselit.house, ?_, Scenery.Stalls.seats, ?_⟩
  · filter_upwards [@ready scale, Scenery.Seated.primed, @ret scale]
      with i a h law
    exact ⟨a, h, ReturnLaw.regenerates h.propels⟩
  · refine ⟨Helm.Twin.bare, Telephoto.focus, Scenery.Focusing.reads, ?_⟩
    rw [FinalInsertion.Gallery.Zoom.focus]
    exact Helm.Twin.high

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
