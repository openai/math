module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Pic

/-!
# Picard divisibility on normalized curves

See ScalarAPI for finite-field compactification and diagonal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land

variable {P X U : Land} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
variable {g : P ⟶ spec k} {a : P ⟶ ruler}

/-- On the normalized proper curve, the horizon spans modulo arbitrarily
high ℓ-powers up to clearing denominators in the statement. -/
theorem pic_proper (hg : IsRuler g a)
    {f : X ⟶ P} (hf : FinMap f)
    [IsIntegral X.scm]
    (hx : ∃ x : X.scm, ¬ IsClosed ({x} : Set X.scm)) :
    ∃ (Y : Land) (h : Y ⟶ X), IsIntegral Y.scm ∧ SM (h ≫ f ≫ g) ∧
      FinMap h ∧ ThinIso h ∧
      ∀ ℓ : Nat.Primes, (ℓ.val : k) ≠ 0 → ∀ (n : ℕ) (L : Y.Pic),
        ∃ (d : ℕ) (z : ℤ) (M : Y.Pic),
          ℓ.val ^ d • L = z • (h ≫ f ≫ a).pic ruler.horizon + ℓ.val ^ (n+d) • M :=
  pic_proper_impl hg hf hx

theorem pic_open (hg : IsRuler g a)
    {i : U ⟶ P} (hi : Op i) (hp : ¬ Function.Surjective i)
    {f : X ⟶ U} (hf : FinMap f)
    [IsIntegral X.scm]
    (hx : ∃ x : X.scm, ¬ IsClosed ({x} : Set X.scm)) :
    ∃ (Y : Land) (h : Y ⟶ X), IsIntegral Y.scm ∧ SM (h ≫ f ≫ i ≫ g) ∧
      FinMap h ∧ ThinIso h ∧
      ∀ m : ℕ, (m : k) ≠ 0 → ∀ L : Y.Pic, ∃ M : Y.Pic, m • M = L :=
  pic_open_impl hg hi hp hf hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge
