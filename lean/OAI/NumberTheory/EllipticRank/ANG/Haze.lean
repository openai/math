module

public import OAI.NumberTheory.EllipticRank.Apex.Wind.Chart
public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Sector

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {ι : Type} [Fintype ι]
variable {α : Type} {p : Nat.Primes}

/-- Weak sector confinement on a world. -/
def HazeAt (a : Chart S ι) (K : Sector ι) (w : World S p α) (x : α → ℤ) : Prop :=
  ∀ (U : Set (Space ι)), IsCell U → HBd U →
    (∀ q ∈ closure U, mom ι q ∉ K.cone) →
      w.proj (frame a) U (fun y => x y) = 0

/-- Weak sector confinement. Additive; we don't require closure
under arbitrary functions. Includes the band near zero. -/
def Haze (a : Chart S ι) (K : Sector ι) {F : Type} [Field F] [NumberField F]
    {P : Setup F S} (d : Desk P α) (x : α → ℤ) : Prop :=
  ∀ v, HazeAt a K (d.world v) x

end OAI.NumberTheory.EllipticRank.ANG
