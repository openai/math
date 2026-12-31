module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Testing successive homogeneous equations over perfect rings
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open Filter

variable (p : ℕ)
variable {k ι σ A : Type} [Field k] [CommRing A] [Algebra k A]

abbrev Rows (ι σ k : Type) := (ι → k) → σ → k

structure Regular (f : (A →ₐ[k] k) → Rows ι σ k) : Prop where
  hom (φ) (t : k) (x) : f φ (t • x) = t • f φ x
  test {B : Type} [CommRing B] [Algebra k B] [PerfectRing B p]
      (φ : A →ₐ[k] B) (x : ι → B) :
      ∃ y : σ → B, ∀ ψ : B →ₐ[k] k, ψ ∘ y = f (ψ.comp φ) (ψ ∘ x)

variable (k ι) [Fintype ι] [LinearOrder ι]

structure Tester where
  reads : Rows ι ι k → k → Prop
  detects {f z} : reads f z → (z = 0 ↔ ∃ x, x ≠ 0 ∧ f x = 0)
  scales {f g z w} (t : ι → k) : reads f z → reads g w → (∀ i, t i ≠ 0) →
    (∀ x i, (∀ j < i, f x j = 0) → g x i = t i * f x i) →
    w = (∏ i, t i) * z

def Success (s : ℕ → Tester k ι) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra k R] [PerfectRing R p]
    (f : (R →ₐ[k] k) → Rows ι ι k),
    Regular p f → ∀ᶠ n in atTop, ∃ z, ∀ φ, (s n).reads (f φ) (φ z)

end OAI.Algebra.Langlands.Resultant
