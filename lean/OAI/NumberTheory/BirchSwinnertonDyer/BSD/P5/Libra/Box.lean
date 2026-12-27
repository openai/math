module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Fixture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PerMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex

/-!
# Local requirements for unpacked absolute coordinates

Thickness two on the Tate square; thickness one on the Lie pieces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory Module Common P4 Graph
open scoped _root_.Matrix ComplexConjugate


variable {C : Context} (B : Bead C)
variable (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι]

structure Coiled (c : (B.D double 2).rational ≅ (B.S 2).rational) : Prop where
  arch :
    c.hom.toReal = B.psi double () 2 ≫ B.cMass ((2 * Real.pi * Complex.I)^2) 2
  fin (p : Nat.Primes) :
    c.inv.toFinite p = (B.jetD double p 2).col (doubleCol p)

structure Rimmed (b : Basis ι ℚ Y.Lie)
    (r : Fixture ι (B.S 1).rational (B.J Y.primary).rational) : Prop where
  arch (i : ι) :
    (B.projJ Y.primary).real ≫ (r.row i).toReal =
      ∑ j, B.psi Y.primary j ≫ B.cMass (Y.perMatrix b i j)
  fin (p : Nat.Primes) (i : ι) :
    (r.row i).toFinite p =
      (B.jetJ Y.primary p).row ((Y.emptyMotive.tangentBasis p b).coord i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
