module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Drum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {I : Type}

abbrev bead (V : Primary) (B : I → Bead C) (τ : ℕ := 1) :
    Neg V (fun i => (B i).support) (fun i => ((B i).S τ).rational)
      (fun i => ((B i).N V τ).rational) where
  cols i p := (B i).jetN V p τ
  over i p := (B i).jetN_over V p τ

lemma bead_towed (V : Primary) (s : Bead.Spec) (k : I → C.model.axes) (τ : ℕ) :
    Towed (.basic 0) (bead V (fun i => s.on C (k i)) τ) := by
  exact WX.axle V s k τ _ (fun _ _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
