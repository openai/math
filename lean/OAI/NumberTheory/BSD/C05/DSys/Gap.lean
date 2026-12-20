module

public import OAI.NumberTheory.BSD.C05.DSys.Defs
public import OAI.NumberTheory.BSD.C05.Grid.Raise.OldPad
public import OAI.NumberTheory.BSD.C05.Action.FromWall
public import OAI.NumberTheory.BSD.C05.TensorWall.Mark
public import OAI.NumberTheory.BSD.Cat.Mat.KLin

/-!
# Two-color system construction (interface)

Given tensor wall systems X (unmarked), Y (marked), we produce a
regular two-color system (color false for X and true for Y), with:

* the triangle estimate (from triangle hypotheses);
* for every finite padding block b, a padding object linked to X,
  and coherent padding of the old diagrams.

No other linkage of the resulting system to the input is required.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

class DSysGap : Prop where
  exists_sys {M : MarkAlg} {C : Stage} [C.Strict] [C.Tensor] [C.TensorFlat] [C.TensorVol]
      (k : C.KLin Kalg) (X Y : TensorWall ℝ C)
      (hX : X.Triangle) (hY : Y.Triangle)
      (μ : Y.Mark M k.toScalars) :
    ∃ Z : DSys M C k.toScalars, Z.TriangleEstimate ∧
      ∀ (b : Type) [Finite b], ∃ p : Pad b C,
        p.OK ∧ Nonempty (p.FromWall X) ∧ HasOldPad Z.d p

end OAI.NumberTheory.BSD.C05
