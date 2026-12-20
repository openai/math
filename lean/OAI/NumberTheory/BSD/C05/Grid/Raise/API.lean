module

public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.C05.DSys.Defs
public import OAI.NumberTheory.BSD.C05.Sep.Rich
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.C05.Grid.Raise.OldPad
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Index
public import OAI.NumberTheory.BSD.C05.Grid.Select.Diagrams
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Post

/-!
# Bridge through realization of calls

Starting with separating permutation richness and the two-color system from the
two walls, we obtain the diagrams-with-laws input for selection.

Uniformity: the constants work for all (nonempty finite) axis types,
and even across choices of padding conforming to `HasOldPad`. Use a single
ultralimit extension by `Calls.u`; the padding of all diagrams there is by
the transport of the chosen padding here.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

class RaiseAPI : Prop where
  output {A : Env} [A.C.Full] [MRP.Catalyst A.C]
      (rich : Sep.Rich A.C)
      {M : MarkAlg} (W : DSys M A.C A.scalars) (tri : W.TriangleEstimate) :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧
      ∀ {b : Type} [Finite b] (Y : Pad b A.C), HasOldPad W.d Y →
      ∀ {B : Env} (e : A.Ext B Calls.u)
        (ι : Type) [Fintype ι] [Nonempty ι],
        HasDiagrams M B (Y.post e.F) β K ι

end OAI.NumberTheory.BSD.C05
