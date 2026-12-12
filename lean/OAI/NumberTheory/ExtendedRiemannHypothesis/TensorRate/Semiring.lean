module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Layout

/-!
# The tensor semiring

Encoding "up to mutual restriction" and the spectrum definition.
Tokens are tensors up to that relation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

def mutualSetoid (K S : Type) [Field K] : Setoid (Obj K S) where
  r x y := x.Res y ∧ y.Res x
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, And.symm,
    fun h h' => ⟨h.1.trans h'.1,h'.2.trans h.2⟩⟩

def TensorClass (K S : Type) [Field K] := Quotient (mutualSetoid K S)

def tensorClass : Obj K S → TensorClass K S := Quotient.mk _

section Disjoint

/-! The literal direct sum on coordinate arrays:
alphabet at each site the tagged disjoint union of alphabets.
Data `block`: the special case with tags all j.
-/

variable {J : Type} (A : J → S → Type)

def embedBlock (j : J) (x : ∀ s, A j s) : ∀ s, Σ j, A j s :=
  fun s => ⟨j, x s⟩

def block (j : J) (t : (∀ s, A j s) → K) :
    (∀ s, Σ j, A j s) → K :=
  Function.extend (embedBlock A j) t 0

end Disjoint

/-- Blocking distinct summands gives readable pieces; padding a summand
doesn't change its token. -/
structure ReadingRules (K S : Type) [Field K] [Finite S] : Prop where
  embed {J : Type} (A : J → S → Type) (j : J) (t : (∀ s, A j s) → K) :
    (∀ x, block A j t (embedBlock A j x) = t x) ∧
    (∀ y ∉ Set.range (embedBlock A j), block A j t y = 0)
  pad {J : Type} [Finite J] (A : J → S → Type) [∀ j s, Finite (A j s)]
    (j : J) (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj
  reads {J : Type} (A : J → S → Type) (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s
  exists_rep {J : Type} [Finite J] (x : J → TensorClass K S) :
    ∃ (X : Type) (_ : Finite X) (L : Layout S X) (t : J → X → K),
      (∀ s, Reads L t s) ∧ ∀ j, tensorClass (Raw.of L (t j)).obj = x j

/-- Zero, unit, direct sums and products are the semiring operations. -/
structure TensorClassOps (K S : Type) [Field K] [Finite S] [CommSemiring (TensorClass K S)] : Prop where
  zero : tensorClass 0 = (0 : TensorClass K S)
  one : tensorClass 1 = (1 : TensorClass K S)
  mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y
  direct {J X : Type} [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (_ : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj
  diag (A : Type) [Fintype A] :
    tensorClass (Raw.label K id A).obj = (Fintype.card A : TensorClass K S)

  copies (x : Obj K S) (n : ℕ) :
    tensorClass ((Raw.label K id (Fin n)).obj * x) = n • tensorClass x

open scoped NNReal

/-- Spectrum equivalence formulated by evaluations;
pointwise on all tokens is pointwise on all representatives. -/
class SemiringSpectrum : Prop where
  reading (K S : Type) [Field K] [Finite S] [Nonempty S] : ReadingRules K S
  exists_semiring (K S : Type) [Field K] [Finite S] [Nonempty S] :
    ∃ _ : CommSemiring (TensorClass K S), TensorClassOps K S
  spectrum {K S : Type} [Field K] [Finite S] [Nonempty S]
    [CommSemiring (TensorClass K S)] (_ : TensorClassOps K S) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x)

def tensorRank [Finite S] (x : Obj K S) : ℕ :=
  sInf {n | (Raw.label K id (Fin n)).obj.Res x}

/-- Rank characterization & bound. -/
structure RankRules (K S : Type) [Field K] [Finite S] : Prop where
  zero : tensorRank (0 : Obj K S) = 0
  res (x : Obj K S) (n : ℕ) :
    tensorRank x ≤ n ↔ (Raw.label K id (Fin n)).obj.Res x
  decomp {X : Type} [Finite X] (L : Layout S X) (t : X → K) (n : ℕ) :
    tensorRank (Raw.of L t).obj ≤ n ↔
      ∃ a : Fin n → X → K, t = ∑ i, a i ∧ ∀ i, L.Pure (a i)
  bounds (φ : Point K S) (x) : (x ≠ 0 → 1 ≤ φ x) ∧ φ x ≤ tensorRank x
  pure (φ : Point K S) {X : Type} [Finite X] (L : Layout S X)
    (t : X → K) (_ : L.Pure t) (_ : t ≠ 0) :
    φ (Raw.of L t).obj = 1

def RankBounds : Prop :=
  ∀ (K S : Type) [Field K] [Finite S] [Nonempty S], RankRules K S

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
