module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log

variable (R : Realization) [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
variable (b : Budget α) (B : α → AxBlock ℝ I)

theorem Plain.isPMat :
    IsPMat ((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam)) (Plain R b B) :=
  R.frame.fisPMat b (fun i => ((B i).map phy).ord)

theorem Plain.frame :
    IsFrame 0 0 FrameRule (RΓ (Plain R b B)) :=
  R.frame.fframe b (fun i => ((B i).map phy).ord)

/-- The scalar frame with sensor tests. -/
def Plain.scan : Scan (.ord b I) (Plain R b B) (fun s => s.sense.X 1) where
  pm := Plain.isPMat ..
  pmSense s := s.sense.isPMat 1
  test s := s.scalarTest

@[simp] lemma Plain.scan_test (s : Sonde R b B) : (Plain.scan R b B).test s = s.scalarTest := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
