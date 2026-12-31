module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Flint
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Bake

/-!
# Positive-cutoff generation interface

From positive a to c, modulo intermediaries approaching c from below. Finite-level statement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

/-- A subbeam with spare plateau and width. -/
def Plateau (q : Floor K) (rug : ℕ → ℝ) (x y : ℕ) (d : Paint K) (f : Flint K) (b : ℝ) : Prop :=
  ∃ P F : Seam K, 0 ≤ P ∧ 0 ≤ F ∧ f.e = P + F ∧
    Bake q rug (d + seam x y P) ∧
    ∃ l h u v, f.l ≤ l ∧ l ≤ h ∧ h ≤ f.h ∧
      (∀ z, P z ≠ 0 → z.1.toAdd ∈ Set.Icc l h) ∧
      u < l ∧ h < v ∧ (∀ z, z.1.toAdd ∈ Set.Icc u v → b ≤ F z)

def Noon (D : Day K E) (q : Floor K) (S : Finset (Place ℚ)) (k : ℝ) : Prop :=
  ∀ ⦃x y d a b c⦄ (f : Flint K), x ≠ y → 0 < a → a < b → b < c → f.b < c →
    Lit q (hem x (k*c)) y d →
    Lit q (hem x (k*c)) y (d - f.fee S k x) →
    Bake q (hem x (k*c)) (f.inputD S k x y d) →
    Plateau q (hem x (k*c)) x y d f b →
    ∃ n : ℕ, ∀ m v, ∃ w z,
      D.p^n • (D.climb x b c ∅ d 1).f m v =
        (f.cast S k x y D c d).f m w + (D.climb x a c ∅ d 1).f m z

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
