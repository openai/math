module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

/-!
# Choosing horizontal uniforms

At each horizontal system (regular, generic, full generic), a
rank dress: the material for a year object not depending on any
width. A unary folding is also fixed: this handles the pure motion
under regular↔generic.

This file has only the choice data. Laws elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]

structure Hanger (g : Config F) extends Olympus g where
  τ (s : Stage g.d.N) : Hall.Fold T s.Axis
  rdress : RankDress toOlympus.rsys.op toOlympus.M
  gdress (S : Finset Nat.Primes) (s : Stage g.d.N) : RankDress (toOlympus.gsys S s).op toOlympus.M
  fdress (s : Stage g.d.N) : RankDress (toOlympus.fsys s).op toOlympus.M

end OAI.NumberTheory.Langlands.ArithmeticShtukas
