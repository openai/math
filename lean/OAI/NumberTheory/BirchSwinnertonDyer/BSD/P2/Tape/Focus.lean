module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeThin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Spread


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Real

namespace BSD.P2.Tape
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

variable {A : Arith}
variable [Shifts A] (T : Tape A) [T.Good]
variable {B : ℕ → FreqBox} {x w : ℝ}

theorem tendsto_deviation_face_single [H.Good A] (F : Level) (g : F.G)
    (hB : ThinBox x B) (hw : 0 < w) :
    Tendsto (fun n =>
      let P := (B n).pole (.single F g)
      let X := face (T.cut w P)
      (H0 X (-(exp x * w)) + H1 X (-(exp x * w))) / P.width)
      atTop (𝓝 0) := by
  exact K10.Far.Lens.focused T w F g hB hw

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
