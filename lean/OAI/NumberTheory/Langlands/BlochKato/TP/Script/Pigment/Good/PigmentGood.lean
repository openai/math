module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment

/-!
# Column laws in a space of known width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

namespace Pigment

variable {C : Ac.{0}} [Abel C] [Scalar C] [Measured C] {Y : C}

/-- Column laws at one wire of width `d`. `r` accounts for spectators. -/
structure Good (γ : Pigment V Y) (h : V → ℝ) (d r : ℝ) : Prop where
  rank (l : Lens V) : l.Valid →
    (len C).sb (γ l) = max (d - l.cost h) 0 * r
  span (l : Lens V) : l.Valid → 2 * l.cost h < d →
    l.shadow (γ l) = ⊤
  detect (l : Lens V) : l.Valid → γ.Detect l
  vanish {ι : Type} [Fintype ι] [DecidableEq ι] (ls : ι → Lens V) :
    (∀ j, (ls j).Valid) → VanishLaw γ.col ls
  hit {ι : Type} [Fintype ι] [DecidableEq ι] (ls : ι → Lens V) (l : Lens V) :
    (∀ j, (ls j).Valid) → l.Valid → HitLaw γ.col ls l

end Pigment
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
