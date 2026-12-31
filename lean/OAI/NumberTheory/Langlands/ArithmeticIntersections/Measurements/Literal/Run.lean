module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle

/-!
# Running literal matrices

A high-level certificate language for directed processes, abstracting the
realization and the surrounding family. `Runs` licenses all the literal
price rules. For feedback there is an extra factorization condition `Returns`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter

/-- Coefficient admissibility and size test. Here `le k x c` is the test of
normalized size ≤ c; e.g. costed by the valuation divided by the power scale. -/
structure Budget (s : Scale) (F : Type) [CommRing F] where
  adm : (s.ι → Set F) → Prop
  le : s.ι → F → ℝ → Prop
  adm_mono : ∀ {P Q}, adm Q → (∀ᶠ k in s.U, P k ⊆ Q k) → adm P
  adm_bool : adm (fun _ => {0, 1})
  adm_union : ∀ {P Q}, adm P → adm Q → adm (fun k => P k ∪ Q k)
  adm_add : ∀ {P Q}, adm P → adm Q → adm (fun k => Set.image2 (· + ·) (P k) (Q k))
  adm_mul : ∀ {P Q}, adm P → adm Q → adm (fun k => Set.image2 (· * ·) (P k) (Q k))
  adm_sum : ∀ {P}, adm P → ∀ A : Bundle s, adm
    (fun k => {x | ∃ f : A.Row k → F, (∀ a, f a ∈ P k) ∧ x = ∑ᶠ a, f a})
  le_mono : ∀ {k x a b}, le k x a → a ≤ b → le k x b
  le_zero : ∀ k c, le k 0 c
  le_one : ∀ k, le k 1 0

variable {s : Scale}

abbrev Block (F : Type) (A B : Bundle s) :=
  ∀ k, B.Row k → A.Row k → F

variable {F : Type} [CommRing F]

/-- Just the algebraic legitimacy tests: no timing. -/
structure Allowed (p : Budget s F) (A B : Bundle s) (f : Block F A B) : Prop where
  grade : A.grade = B.grade
  adm : p.adm (fun k => {x | ∃ b a, x = f k b a})

/-- Literal process certificate. Insensitive to scores (use `pull` with
identity slot permutation to show invariance). -/
inductive Runs (p : Budget s F) : (A B : Bundle s) → Block F A B → Prop
  | forward {A B f} : Allowed p A B f → (∀ i j, A.time i ≤ B.time j) → Runs p A B f
  | zero {A B} : A.grade = B.grade → Runs p A B (fun _ _ _ => 0)
  | add {A B f g} : Runs p A B f → Runs p A B g →
      Runs p A B (fun k b a => f k b a + g k b a)
  | tensor {A B C D f g} : Runs p A B f → Runs p C D g →
      Runs p (A ⊗ᵦ C) (B ⊗ᵦ D) (fun k b a => f k b.1 a.1 * g k b.2 a.2)
  | seq {A B C f g} : Runs p A B f → Runs p B C g →
      Runs p A C (fun k c a => ∑ᶠ b, g k c b * f k b a)
  | pull {A B A' B' f} : Runs p A B f → ∀ (i : Route A' A) (j : Route B' B),
      Runs p A' B' (fun k b a => f k (j.row k b) (i.row k a))

  | congr {A B f g} : Runs p A B f →
      (∀ᶠ k in s.U, ∀ b a, f k b a = g k b a) → Runs p A B g

/-- The witness required for connecting a bundle: a matrix-memory factorization
in which the Z-output has happened before the Z-input. -/
def Returns (p : Budget s F) (A B Z : Bundle s)
    (f : Block F (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z)) : Prop :=
  ∃ (M : Bundle s) (g : Block F A (M ⊗ᵦ Z)) (h : Block F (M ⊗ᵦ Z) B),
    Allowed p A _ g ∧ Allowed p _ B h ∧
    ∀ᶠ k in s.U, ∀ b z a w, f k (b,z) (a,w) = ∑ᶠ m, h k b (m,w) * g k (m,z) a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
