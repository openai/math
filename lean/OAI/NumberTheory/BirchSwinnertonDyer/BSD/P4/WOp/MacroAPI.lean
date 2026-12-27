module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroImpl.MacroImpl

/-!
# Availability for archimedean sectors and transport

Also imports availability of the global macros.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
open P2 SharedCat
variable {I : Type}

lemma bettiOut_avail {x : Wrd I} {i : I} (h : x.axes ⊆ {i}) (s : Cut ℝ) :
    (WAtom.bettiOut x i s).op.Avail := by
  exact MacroImpl.bettiOut_avail h s

lemma bettiIn_avail {x : Wrd I} {i : I} (h : x.axes ⊆ {i}) (s : Cut ℝ) :
    (WAtom.bettiIn x i s).op.Avail := by
  exact MacroImpl.bettiIn_avail h s

lemma archWeight_avail (x : Wrd I) (i : I) (s : Cut ℝ) {φ : ArchSector → ℤ}
    (hφ : IsLocallyConstant φ) :
    (WAtom.archWeight x i s φ).op.Avail := by
  exact MacroImpl.archWeight_avail x i s hφ

lemma tran_avail {A : Primary} {i j : I} {ci cj : ℝ} {e : Cut Seam} {w : Bool} {P : Pole}
    (h : i ≠ j) (hf : Forward e ci cj) (hp : Pays A e w P) :
    (WAtom.tran A i j ci cj e w P).op.Avail := by
  exact MacroImpl.tran_avail h hf hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
