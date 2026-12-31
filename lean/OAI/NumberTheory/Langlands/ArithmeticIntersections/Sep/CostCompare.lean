module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.CostDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Joint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.PageOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Tensor MeasureTheory

variable {F : Type} [Field F] [NumberField F]

/-- Two sheets arising from geometric and measured prices satisfying the
adelic budget, as far as ultrafilters and raw volumes are concerned. -/
structure JointSheets (G L : Sheet F) (v : FinPlace F) (r : ℝ) : Prop where
  pos : 0 < r
  eq : L.U = G.U
  top : G.U.toFilter ≤ atTop
  joint (K : ℕ+) : ∃ g μ, G.raw K = Raw.ofPrice g ∧ L.raw K = Raw.mean μ ∧
    Joint g μ v (r / K.val) (div_pos pos (Nat.cast_pos.mpr K.2))

/-- Domination, and cost comparison for projected small pages. -/
structure CostComparison (G L : Sheet F) (v : FinPlace F) (r : ℝ) : Prop where
  le {B} {s : Assay F B} {p} {A : Row s.C} (x : s.Page p A) :
    L.vol x ≤ G.vol x
  probe {B} {s : Assay F B} {p} {A D : Row s.C} (x : s.Page p A) (f : A.Proj D) (hx : x.Small) :
    G.vol (x.proj f) ≤
      L.vol (x.proj f) + (r / v.toPlace.weight) * s.unitCost G.U f

class CostComparisonAPI : Prop where
  comparison : ∀ {F} [Field F] [NumberField F] {G L : Sheet F} {v r},
    JointSheets G L v r → CostComparison G L v r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
