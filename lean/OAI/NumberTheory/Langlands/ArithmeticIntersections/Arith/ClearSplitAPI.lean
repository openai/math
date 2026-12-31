module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Splitting on clear neutrals; quantitative descent
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

/-- Every compact metrizable cocycle on a neutral with clear cells
admits a splitting with clear cells. -/
class ClearSplitAPI : Prop where
  splits {R : Arith} [R.NeutralTensor] (h : R.DescentScope)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {X : R.N} {p : R.wires.Label (X ⊗ₒ X) G}
    (hp : R.wires.IsCocycle X p) (hc : ∀ D, R.wireDeg (p.cell D) = 0) :
    ∃ u, R.wires.Splits X p u ∧ ∀ D, R.wireDeg (u.cell D) = 0

/-- Attainment on neutral wires (all generic cuts).
Includes quantitative descent of generic cuts. -/
class WireAttainAPI : Prop where
  wires {R : Arith} [R.NeutralTensor] (h : R.DescentScope) : R.wires.Attained

/-- Quantitative descent of clear cuts on neutral wires. -/
class ClearAttainAPI : Prop where
  descend {R : Arith} [R.NeutralTensor] (h : R.DescentScope)
    {X Y : R.N} (hY : 0 < R.wires.mass Y) {x : R.wires.pred (X ⊗ₒ Y)} (hc : R.wireDeg x = 0) :
    ∃ y : R.wires.pred X, R.wireDeg y = 0 ∧
      dist (R.wires.ten.cyl Y y) x * R.wires.mass Y ≤ R.wires.replicaDist x x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
