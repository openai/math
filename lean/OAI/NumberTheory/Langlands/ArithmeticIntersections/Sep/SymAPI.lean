module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Palette

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym

/-!
# Symmetrization interface
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

/-- Existence of symmetrized volumes and controlled transitions.

* There are sticky minima touching prescribed pages (one per bath type).
* Fees are **per unit target dimension**. Domination up to fee on
  projected small pages can be propagated, with exact agreement
  upstairs (on the small pages before projection).
-/
class SymAPI : Prop where
  first {F B : Type} [Field F] [NumberField F] (S : Sheet F)
      {s : Assay F B} {p} {A : B → Row s.C}
      (P : S.Palette p)
      (x : ∀ b, s.Page p (A b)) (same : ∀ b, (A b).Same (s.bath b))
      (small : ∀ b, (x b).Small) :
    ∃ H : S.Sym s p, H.Against P.vol ∧ ∀ b, H.val (x b) = P.vol (x b)
  step {F B : Type} [Field F] [NumberField F] {S : Sheet F}
      {s : Assay F B} {p} {H : S.Sym s p} {P : S.Palette p} (sticky : H.Against P.vol)
      {T : Sheet F} (Q : T.Palette p) (fee : ∀ {A D : Row s.C}, A.Proj D → ℝ)
      (refl : ∀ A, fee (.refl A) = 0)
      (mul : ∀ {A D A' D' : Row s.C} (π : A.Proj D) (τ : A'.Proj D'),
        fee (π.mul τ) = fee π + fee τ)
      (eq : ∀ {A} (x : s.Page p A), x.Small → Q.vol x = P.vol x)
      (le : ∀ {A D} (x : s.Page p A), x.Small → ∀ π : A.Proj D,
        Q.vol (x.proj π) ≤ P.vol (x.proj π) + fee π) :
    ∃ K : T.Sym s p, K.Against Q.vol ∧
      (∀ {A} (x : s.Page p A), x.Small → K.val x = H.val x) ∧
      ∀ {A D} (x : s.Page p A), x.Small → ∀ π : A.Proj D,
        K.val (x.proj π) ≤ H.val (x.proj π) + fee π

lemma SymAPI.initial [SymAPI] {F B : Type} [Field F] [NumberField F] (S : Sheet F)
      {s : Assay F B} {p} {A : B → Row s.C}
      (x : ∀ b, s.Page p (A b)) (same : ∀ b, (A b).Same (s.bath b))
      (small : ∀ b, (x b).Small) :
    ∃ H : S.Sym s p, H.Sticky ∧ ∀ b, H.val (x b) = S.vol (x b) :=
  SymAPI.first S (S.mono p) x same small

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
