module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flume
public import OAI.NumberTheory.Langlands.LatticeModifications.TileOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPair
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross

/-!
# Data for turn states

Use concrete choices in closures; this parameterized kit in ordinary modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications AG
open scoped Flume

class Shuttles [Flume] where
  chain (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] : ChainOrientation p k n E
  crossing (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] : Crossing p k n E
  tile (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] : TileOrientation p k n E
  mark (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] : MarkActionLaws p k n E

namespace Shuttles
attribute [instance_reducible] Shuttles.chain Shuttles.crossing Shuttles.tile
attribute [scoped instance] chain crossing tile mark
end Shuttles

end OAI.NumberTheory.Langlands.ArithmeticShtukas
