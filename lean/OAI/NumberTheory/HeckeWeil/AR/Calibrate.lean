module

public import OAI.NumberTheory.HeckeWeil.AR.Arithmetic
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

lemma BTCost.cut_value {X : Type*} [Flags X] [CutTheory X]
    {f : X → WithTop ℝ} (hf : BTCost f) (t : ℝ) :
    f (ind (cut (hn f) t)) = ↑(-pair (ind (cut (hn f) t)) (hn f) : ℝ) :=
  hf.isClosed_calibrated.mem_of_tendsto (tendsto_clip_cut _ _)
    (.of_forall fun _ => hf.calibrated_clip
      (hf.calibrated_shift (hf.calibrated_dil hf.calibrated_hn _) _) _ _)

end OAI.NumberTheory.HeckeWeil.AR
