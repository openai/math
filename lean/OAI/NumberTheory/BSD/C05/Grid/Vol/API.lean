module

public import OAI.NumberTheory.BSD.C05.Env.Basic
public import OAI.NumberTheory.BSD.C05.Mark.Rich
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Terminal
public import OAI.NumberTheory.BSD.C05.Grid.Select.Seeds

/-!
# Volume optimization goal

From good seeds in a fixed environment, obtain terminal families
realizing the determinant volumes asymptotically. Environment and
padding stay fixed.
-/

public section

namespace OAI.NumberTheory.BSD.C05

class CanOptimize : Prop where
  optimize {M : MarkAlg} {A : Env} [A.C.Full] {b : Type} [Finite b] {Y : Pad b A.C}
    (rich : M.Rich) (hok : Y.OK) (hs : Seeds M A.scalars Y) :
    Nonempty (Terminal M A.scalars Y)

end OAI.NumberTheory.BSD.C05
