module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Refined
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.SharpProof

/-!
# Motion rigidity by the two-axis method

Across matching windows on an axis in a block with at least
two axes, refinable motions satisfy the sharp signal law:
place projections intertwine, and between two time bands
we have the Frobenius scalar rule (testing alignment
on closures here; passage to exact measurable bands in the
motion application is later). No marker jets or extra
resolution in the block are required.

This applies on charts; hence also on sections (exact evaluator).
As usual the zero-width cases are allowed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge MeasureTheory Filter
open scoped Topology NNReal Cut

open P4 Log Rigid Rigid.ScreenSlot

variable {p : Nat.Primes}

variable {R R' : Realization} [R.World] [R'.World] {z z' : ℝ}
  {I : Type} [Finite I] [LinearOrder I] [Nontrivial I]
  {M : Refinement R z p p} {n : ℕ} {B : AxBlock (Refinement.Axis z) I}
  {M' : Refinement R' z' p p} {B' : AxBlock (Refinement.Axis z') I}
  {J : Slope} {r : MatchRel p I} {i : I} {d e : ℝ≥0} {a b}
  (h : Corners r [window p i d] [window p i e] a b)

theorem sharp_chart
    {F : Obj (RawOver (M.palettePlus n B.s)) ⥤ AddCommGrpCat}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {F' : Obj (RawOver (M'.palettePlus n B'.s)) ⥤ AddCommGrpCat}
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [PreservesColimitsOfShape (Cut ℝ) F]
    (f : Motion M M' n B B' F F' r) (refine : Refinable J f) :
    SharpChart (window_live _ p i d) (window_live _ p i e) f closure J
      (M.windowActs n B i) (M'.windowActs n B' i) h := by
  exact chart_proof h f refine

theorem sharp_obj
    {D : Type*} [Category* D] [Preadditive D]
    {F : Obj (RawOver (M.palettePlus n B.s)) ⥤ Obj D}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {F' : Obj (RawOver (M'.palettePlus n B'.s)) ⥤ Obj D}
    [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    [PreservesColimitsOfShape (Cut ℝ) F]
    (f : Motion M M' n B B' F F' r) (refine : Refinable J f) :
    SharpChart (window_live _ p i d) (window_live _ p i e) f closure J
      (M.windowActs n B i) (M'.windowActs n B' i) h := by
  exact obj_proof h f refine

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
