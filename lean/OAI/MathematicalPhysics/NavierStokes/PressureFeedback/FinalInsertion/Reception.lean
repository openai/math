module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.HarpQ
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Volley
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyRegister
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Issuing both Q scripts at K

Apply the chamber criterion even with the required correction
between true and relative rates. Then extract the two-slot island,
the interface the fast solver actually uses.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open scoped Matrix Matrix.Norms.Elementwise
open MovingDomain
open HarmonicTransfer (FarApart)

section
variable [Scale]

/-- The identification behind the radio interface. -/
public class Heard [Room] [Harp] [Radio] : Prop where
  isle : Radio.isle = relay.isle

end

section
variable [Scale] [Params] [InsertionBounds] [Room] [Opened]

private lemma follows_root : Chamber.Follows root rootStrain := by
  refine AppointmentBook.follows_of_read Opened.ok
    (fun q hq => MovingDomain.curlY_eq_zero.mp (Opened.dry (q.1, q.2.1) ⟨hq.1, hq.2.1⟩)) ?_
  intro x hx θ
  have c := Opened.climate true
  have m : MovingDomain.Move _ InsertionBounds.base.Y := c.ribbon.move
  refine ⟨_, _, m, fun t ht => ?_⟩
  have sub := (Opened.patch true).theater.sub (show (t, x) ∈ _ from ⟨ht, hx⟩)
  have mem := c.era_sub sub.1 sub.2
  exact ⟨mem, root_correct (q := (t, x, θ)) ⟨ht, hx, trivial⟩ (m.vol _ mem)⟩

end

public theorem concert [Chamber.Theory] :
    WStep (FarApart Opened Tuned CastTicket OnStage)
      (Concert Radio Heard : Receives) := by
  filter_upwards with p
  intros
  -- First get the full chamber show.
  have plays : Concert := by
    constructor
    intro dark
    have price : cupFee ≤ p.B 812.7 := by unfold cupFee; tfast
    refine Chamber.Theory.showpiece ?_ (CastTicket.ticket dark) ?_ (OnStage.relay dark)
    · refine ⟨Tuned.heading dark, rfl, ?_, p.B_pos _, ?_, fun _ _ _ => price, price⟩
      · intro j hj f hf
        exact (Asymptotic.Prism.safeKit Opened.ok 18).indep
          (hf 18 (hj.trans (show 2 ≤ (Master.slot 18).castSucc by decide)))
      · unfold cupFee
        tfast
    · constructor
      · rw [CastTicket.base]
        exact follows_root
      · rw [CastTicket.base]
        exact (Opened.root_fee dark).mono (by tfast)
      · rw [CastTicket.base, CastTicket.start]
        exact Tuned.root_loc dark

  -- For the radio also report flatness after printing.
  let r : Radio := ⟨relay.isle⟩
  refine ⟨plays, r, ⟨rfl⟩, CastTicket.start, CastTicket.shore, CastTicket.base, ?_,
    fun dark => (Concert.relay dark).ready, CastTicket.voices⟩
  intro i hi
  ext j k : 1
  change Room.world.printZ (fun z => (relay.booth i).small z j k) = 0
  rw [CastTicket.flat i hi]
  apply norm_le_zero_iff.mp
  have h : (flag false).Ratchet i 0 := .zero
  exact ((Tuned.heading false).fits.norm_printZ h.toNice).mpr (fun _ _ => norm_zero.le)

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
