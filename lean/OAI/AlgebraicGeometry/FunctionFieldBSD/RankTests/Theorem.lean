module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Approx
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Test
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Interface: impossibility of rank data

An additive relation on a tuple alphabet is detected geometrically by
a uniform rank gap. The correspondence is stipulated here purely as
linear algebra (to be instantiated geometrically):

* one transition per integer symbol, tensored along rows;
* two weights ("negative" and "vacuum") with dimension control;
* for input satisfying the zero relation, gauges ensuring the negative
  weight maps into vacuum;
* for charged input, the corresponding negative-weight map satisfies an
  upper bound by means of another instance of the same detector.

Adding the approximation condition on the letters implementing
transitions, this is impossible for arithmetically large parameters,
by a communication obstruction.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding

open OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

variable {k C : Type} [Field k] [CommRing C] [Algebra k C]

/-- Approximation requirement on the letters, allowing a field automorphism (for
applications to Frobenius). The templates and automorphism are common, but the
approximation condition itself is per tuple, allowing e.g. different copy counts. -/
def Light (K n : ℕ) {M Λ : Type} [Fintype M] (L : ℤ → Λ → Matrix M M k) : Prop :=
  ∃ (c : Catalog k Λ) (σ : k ≃+* k), c.size ≤ n^K ∧
    ∀ z, App c (1/(n:ℝ)^30) (ofMatrices (fun a => (L z a).map σ))

/-- Common vacuum data. `R` is the pre-push corner algebra. The detector over
the smaller corner algebra `C` sees `R` as free. `e` selects the W-parts. -/
structure Vault (k C R I : Type) [Field k] [CommRing C] [Algebra k C]
    [CommRing R] [Algebra k R] where
  act : C →ₐ[k] R
  chart : R ≃ₗ[k] (I → C)
  vac : Slot k C I
  N : Submodule k R
  Nplus : Submodule k R
  e : R

variable {R I : Type} [CommRing R] [Algebra k R]

namespace Vault

variable (v : Vault k C R I)

/-- Conditions independent of inputs. -/
structure Good (n : ℕ) [Fintype I] : Prop where
  chart (c x) : v.chart (v.act c * x) = c • v.chart x
  idem : v.e * v.e = v.e
  inj : ∀ x ∈ v.N, v.e * x = 0 → x = 0
  injPlus : ∀ x ∈ v.Nplus, v.e * x = 0 → x = 0
  dim : (Module.finrank k v.vac.H : ℝ) ≤
    Module.finrank k v.N + Fintype.card I / (n:ℝ)^20
  dimPlus : (Module.finrank k v.vac.Hplus : ℝ) ≤
    Module.finrank k v.Nplus + Fintype.card I / (n:ℝ)^20

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Intertwining the tensor word transition on negative input to the vacuum. -/
def Correct (T : Matrix B B R) : Prop :=
  ∃ S : Matrix B B R, IsUnit S ∧
    (∀ a b x, v.chart x ∈ v.vac.V → v.chart (S a b * x) ∈ v.vac.V) ∧
    (∀ a b, ∀ x ∈ v.N, v.chart ((S * T) a b * x) ∈ v.vac.H) ∧
    (∀ a b, ∀ x ∈ v.Nplus, v.chart ((S * T) a b * x) ∈ v.vac.Hplus)

/-- Rank gap on a charged array of words. Here `T i` is the word transition
in row `i`, on the tensor word memory. -/
def Gap {q : ℕ} [Fintype I] (D : Test C q) (δ : ℝ) (T : Pos q → Matrix B B R) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι)
    (f : (B → R) ≃ₗ[k] (ι → C)) (S : Pos q → Slot k C ι),
    Fintype.card ι = Fintype.card I * Fintype.card B ∧
    (∀ c x, f (v.act c • x) = c • f x) ∧
    (∀ i b x, v.chart x ∈ v.vac.V → f (Pi.single b x) ∈ (S i).V) ∧
    (∀ i b, ∀ x ∈ v.N, f (fun a => T i a b * x) ∈ (S i).H) ∧
    (∀ i b, ∀ x ∈ v.Nplus, f (fun a => T i a b * x) ∈ (S i).Hplus) ∧
    D.score S + δ ≤ D.score (fun _ => v.vac)

end Vault

abbrev Len (n : ℕ) := Fin (n^2)

/-- Tensor word from transition matrices. -/
def word {n : ℕ} {M : Type} (G : ℤ → Matrix M M R) (w : Len n → ℤ) :
    Matrix (Len n → M) (Len n → M) R :=
  Matrix.of fun a b => ∏ j, G (w j) (a j) (b j)

/-- Transition recipe: each symbol's transition uses a fixed affine combination
of the corresponding symbol's letters (affine here means linear plus a constant
multiple of the identity). -/
def Reads {M Λ : Type} [DecidableEq M] [Fintype Λ]
    (G : ℤ → Matrix M M R) (L : ℤ → Λ → Matrix M M k) : Prop :=
  ∃ (u : R) (v : Λ → R), ∀ z, G z = u • 1 + ∑ a, v a • (L z a).map (algebraMap k R)

variable {q : ℕ}

/-- Conditions at one scale. `sign` arbitrary (the application uses ±1).
`M` is a single-symbol memory. -/
structure Works (D : Test C q) (δ : ℝ) (K n : ℕ) (sign : Pos q → ℤ)
    [Fintype I] (v : Vault k C R I)
    {M Λ : Type} [Fintype M] [DecidableEq M] [Fintype Λ]
    (G : ℤ → Matrix M M R) (L : ℤ → Λ → Matrix M M k) : Prop where
  size : Fintype.card I ≤ n ^ K
  good : v.Good n
  unit : ∀ z, IsUnit (v.e • G z + (1 - v.e) • 1)
  reads : Reads G L
  light : Light K n L
  correct : ∀ w : Len n → ℤ, (∑ j, w j) = 0 → v.Correct (word G w)
  gap : ∀ x : ℤ, x ≠ 0 → |x| < 2^n →
    ∀ w : Pos q → Len n → ℤ, (∀ i, (∑ j, w i j) = sign i * x) →
      v.Gap D δ (fun i => word G (w i))

/-- Arbitrarily large impossible scales. -/
class Theorem : Prop where
  scale {k C : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    [CommRing C] [Algebra k C] [FiniteDimensional k C] {q : ℕ}
    (D : Test C q) (δ : ℝ) (pos : 0 < δ) (K n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ (sign : Pos q → ℤ)
      {R I : Type} [CommRing R] [Algebra k R] [Fintype I] [Nonempty I]
      (v : Vault k C R I)
      {M Λ : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Fintype Λ]
      (G : ℤ → Matrix M M R) (L : ℤ → Λ → Matrix M M k),
      ¬ Works D δ K n sign v G L

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
