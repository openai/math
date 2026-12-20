module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackWidth
public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Select

/-!
# Supplying joint input for the frame theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Energy FrameBridge

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace StageA
variable (A : StageA C) (β : Beta)

/-- Real coordinates for probes of h. -/
abbrev R := A.Coord × Fin 4

def hVector : Twin A.r →ₗ[ℝ] (A.R → ℝ) := QMat.coord.comp A.T

def hTest (z : Twin A.r) : β.Form A.R := β.sq (A.hVector z)

def hTrace : β.Form A.R :=
  (∑ i, A.hTest β (Pi.single i 1, 0)) + ∑ i, A.hTest β (0, Pi.single i 1)

end StageA

namespace CAL

namespace Mixed
variable {A : StageA C} (m : Mixed A) (β : Beta)

abbrev joint := A.raw.joint β A.paper.letter m.p.atlas

abbrev JointGood := A.raw.JointGood β A.paper.letter m.p.atlas

def frame : FrameBridge.Data where
  L := A.W.Lat
  B := Two.blocks β
  v := Two.dims β A.R A.Coord
  d := m.joint β
  e := A.raw.jointEuler β A.paper.letter m.p.atlas
  r := A.r
  idx := id
  vec := Bool.rec A.hVector m.p.vector
  Λ := A.Λ
  lanes := A.P.X.blocks
  lane := A.lane
  n := A.n
  X := m.X

end Mixed

def kappa (β : Beta) : Bool → ℝ := (Two.blocks β).κ

class Supply : Prop where
  inputs {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {β} {l : Filter ℕ} {A : ℕ → StageA C} :
    StageA.ValidSeq β l A →
    ∃ m : ∀ n, Mixed (A n),
      (∀ n, (m n).Valid) ∧ (∀ n, (m n).JointGood β) ∧
      Input l (kappa β) (fun n => (m n).frame β)

end CAL

end OAI.NumberTheory.BSD.RADCOM.C11
