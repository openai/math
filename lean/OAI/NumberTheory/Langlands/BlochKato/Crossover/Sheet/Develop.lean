module

public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Portrait
public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI

/-!
# Developing all product polygons in the section lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

open ArithmeticGeometry.Langlands

open Section ArithmeticIntersections.Packet

/-- Finite regular filtrations tensor over disjoint supports.
The entire portrait of rank, degree, and joint slope laws on any
product cell in any reading order. And the product rule for
arbitrary flags. -/
structure Sheet {D : DivSys} (F : Fam D) [Scene F] : Prop where
  bare : BareProduct F.Generic
  plus (x y : Score F.Generic) (t) :
    (x+y).gt t = ⨆ p : ℝ × ℝ, ⨆ (_ : t < p.1+p.2), x.ge p.1 ⊓ y.ge p.2
  law {x y : Score F.Generic} (ha : Apart x y) :
    (x+y).law = (x.law.prod y.law).map (fun p => p.1+p.2)
  dist_sq {x x' y y' : Centered F.Generic} (ha : Apart (x,x') (y,y')) :
    dist (x+y) (x'+y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  portrait {n m} (A : FlagChain F.Generic n) (B : FlagChain F.Generic m)
    (a : ∀ k, F.Regular (A.cut k)) (b : ∀ k, F.Regular (B.cut k))
    (ha : Apart A.cut B.cut) :
    Portrait F.free.axis A B

end OAI.NumberTheory.Langlands.BlochKato.Crossover
