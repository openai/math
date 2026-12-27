module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Affine

/-!
# Curve and special fiber estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

namespace Box
open CategoryTheory Land

variable {p : Nat.Primes} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {X Y F : Land}

/-- A strict open of a projective line has vanishing degree-two
cohomology (primary noetherian sheaf coefficients). -/
theorem open_ruler (v : (spec k).Inv p)
    {f : Y ⟶ spec k} (h : IsP f) {j : X ⟶ Y} (hj : Op j)
    (nr : ¬ Function.Surjective j)
    {A : Box X} (hn : Noeth A) (hp : RawPrimary p A) (hs : RawSingle A 0)
    (z : constant X ℤ ⟶ A) (dz : Deg 2 z) : z = 0 := by
  exact Kummer.open_ruler_impl v h hj nr hn hp hs z dz

variable {f : X ⟶ Y} {x : spec k ⟶ Y} {i : F ⟶ X} {g : F ⟶ spec k}


/-- Lift a degree-one class from a special fiber, étale locally. -/
theorem fiber_one (v : Y.Inv p) (h : Ribbon f) (sq : PB i g f x)
    (n : ℕ) (z : constant F ℤ ⟶ constant F (ZMod (p.val ^ n))) (dz : Deg 1 z) :
    ∃ (Y₁ : Land) (d : spec k ⟶ Y₁) (b : Y₁ ⟶ Y), Et b ∧ d ≫ b = x ∧
      ∃ (X₁ : Land) (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Y₁), PB a f₁ f b ∧
        ∃ r : F ⟶ X₁, r ≫ a = i ∧ r ≫ f₁ = g ≫ d ∧
          ∃ z₁ : constant X₁ ℤ ⟶ constant X₁ (ZMod (p.val ^ n)),
            Deg 1 z₁ ∧ pb r z₁ = z := by
  exact Kummer.fiber_one_impl v h sq n z dz

/-- Efface a degree-two special fiber class after finite cover and
extension of coefficients. -/
theorem fiber_two (v : Y.Inv p) (h : Ribbon f) (sq : PB i g f x)
    (n : ℕ) (z : constant F ℤ ⟶ constant F (ZMod (p.val ^ n))) (dz : Deg 2 z) :
    ∃ (W : Land) (k : W ⟶ X), FinMap k ∧ Function.Surjective k ∧
      ∃ (F' : Land) (c : F' ⟶ W) (d : F' ⟶ F), PB c d k i ∧
        ∃ u : (constant X (ZMod (p.val ^ n))).raw (U p X),
          u.Closed 0 ∧ u.Monic ∧ pb d z ≫ dcl (rp (d ≫ i) u) = 0 := by
  exact Kummer.fiber_two_impl v h sq n z dz

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
