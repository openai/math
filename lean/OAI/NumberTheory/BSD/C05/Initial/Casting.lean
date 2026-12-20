module

public import OAI.NumberTheory.BSD.C05.DSys.Defs
public import OAI.NumberTheory.BSD.C05.Env.Basic
public import OAI.NumberTheory.BSD.C05.Var.Border.Art
public import OAI.NumberTheory.BSD.C05.Initial.Framed
public import OAI.NumberTheory.BSD.C05.Sep.Rich
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Initial

open ShaFiniteness Term

variable {M : MarkAlg} {C : Stage} [C.Tensor]

structure Starter (W : Ground M C) where
  ι : Type
  [fin : Fintype ι]
  [ne : Nonempty ι]
  S : Setting W (probe ι)
  art : S.Art
  spec : FrameSpec ι art.canvas

attribute [instance] Starter.fin Starter.ne

abbrev Starter.framed {W : Ground M C} (t : Starter W) : Framed where
  ι := t.ι
  A := t.art.canvas
  spec := t.spec

class Casting : Prop where
  start {A : Env} [A.C.Full] [MRP.Catalyst A.C] {M : MarkAlg}
      (rich : Sep.Rich A.C) (W : DSys M A.C A.scalars)
      (tri : W.TriangleEstimate) :
    ∃ t : ℕ → Starter W.d, GFrame.Inputs (fun n => (t n).framed.bench)

end OAI.NumberTheory.BSD.C05.Initial
