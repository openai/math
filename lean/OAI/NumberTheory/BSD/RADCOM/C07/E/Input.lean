module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.InputDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor

/-!
# Prefull phase RFs give kernel inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

/-- The kernel datum on a phase RF tape. -/
@[simps] def kernel (w : ℝ) : Kernel W G where
  obj := F.fam.T w
  ker := F.ker w
  width := max w 0
  ρ := F.fam.ρ

class InputThm [EvalTheory] : Prop where
  input {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
      {R : Rotation (W.evalBase S) G} (h : F.Prefull R) (w : ℝ) : (F.kernel w).Input R.rotor

lemma Prefull.input [W.Here] [W.TorComplete] [EvalTheory] [InputThm]
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Prefull R) (w : ℝ) : (F.kernel w).Input R.rotor :=
  InputThm.input h w

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
