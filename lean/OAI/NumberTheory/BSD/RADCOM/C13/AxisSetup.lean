module
public import OAI.NumberTheory.BSD.RADCOM.C13.Stock
public import OAI.NumberTheory.BSD.RADCOM.C13.Translate
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Operations
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Range
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform

/-!
# Setting up a translation along an aligned axis
-/

namespace OAI.NumberTheory.BSD.RADCOM.C13
open Translation Cube

private lemma axes {d} (hd : 0 < d) : PhaseV.Axes (Y d) :=
  ⟨Y_nonempty hd, Y_mod⟩

public theorem translate [AxisFinish] [EvalTheory] [Vertical.Service] [PhaseRF.PushThm]
    [RFTransport] [PhaseV.OperationTheory] : Translate where
  translates i _ Q R K _ M _ _ _ setup h cal aligned := by
    have k : 0 ≤ K := by
      obtain ⟨_, hv⟩ := h.primed (axes (Nat.succ_pos 0))
      exact hv.full.K_nonneg
    obtain ⟨C, hC, finish⟩ := AxisFinish.finish i Q R K M k
    refine ⟨C, hC, ?_⟩
    intro j d hd
    obtain ⟨v, hv⟩ := h.primed (axes hd)
    obtain ⟨o, ho⟩ := aligned j color_va
    obtain ⟨V, hV⟩ := Vertical.Service.exists_vertical i (va_notMem_Y d)
      hv.toActions hv.toMasks hv.ready (fun _ h => h.isRF) ho.valid
    apply finish j o v V (Q.push i.n) (v.push i)
    exact {
      toSetup := setup
      pos := hd
      goodQ := h.good
      goodQ' := h.good.pushT i.n
      before := hv
      finalStage := {
        toValid := hv.toValid.push i
        toMasks := hv.toMasks.push hv.toValid i
        toCalibration := hv.toCalibration.push hv.toValid hv.toMasks
          (fun _ => setup.good) h.good i
        ready := by
          intro _ ha
          rw [PhaseV.push_phase]
          exact (hv.ready ha).push i
      }
      phase := fun _ => v.push_phase i _
      cal := cal
      renewal := ho
      vertical := hV
      push := by intros; rfl
    }

end OAI.NumberTheory.BSD.RADCOM.C13
