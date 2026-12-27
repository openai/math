module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Site
public import Mathlib.GroupTheory.Solvable

/-!
# Solvable covering systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

/-- Deck action, simply transitive on nonempty rational fibres.
Used over an algebraically closed field with finite étale surjective map.
-/
structure Deck {K : Type} [Field K] {Y U : Sch K} (f : Y ⟶ U) (G : Type) [Group G] where
  act : G → (Y ⟶ Y)
  one : act 1 = 𝟙 _
  mul (g h) : act (g * h) = act h ≫ act g
  over (g) : act g ≫ f = f
  transitive (y z : Y.pts K) : f.onPts K y = f.onPts K z →
    ∃! g, (act g).onPts K y = z

/-- Solvable Galois covering system of controlled degree.
No compatibilities required between deck actions on different levels.
-/
def System.IsSolvableCover {W : Site} (Y : System W) (D : ℕ) : Prop :=
  ∀ n : ℕ+, ∃ (G : Type) (_ : Group G),
    Finite G ∧ _root_.Group.IsSolvable G ∧ Nat.card G ∣ (n : ℕ)^D ∧ Nonempty (Deck (Y.map n) G)

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
