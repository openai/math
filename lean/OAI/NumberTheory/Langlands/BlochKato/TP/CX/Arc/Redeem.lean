module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette

/-!
# Archive supply predicate

Given a source, we will provide a linear projection to an
amplified test. Postcomposing with shaving (i.e. the further
observation in the test), we can recover arbitrary fixed
readings with arbitrarily small cost of ambiguity. This
strengthens a mere subquotient estimate.

Moreover our projection is compatible across depths. Given
propagation at the test, we can make recovery exactly cost-free
(in length) for every reading at once, for sufficiently large depth.
-/

@[expose] public section

noncomputable section

open Filter
open OAI.NumberTheory.Langlands.BlochKato.TP Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open scoped ENNReal

abbrev amp (Δ : Type) {R A B : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) : (Δ → Bool → A) →ₗ[R] Δ → Bool → B :=
  LinearMap.piMap fun _ => LinearMap.piMap fun _ => f

section

variable (E : Point)
  {A B : NNReal → Type}
  [∀ D, AddCommGroup (A D)] [∀ D, Module E.R (A D)]
  [∀ D, AddCommGroup (B D)] [∀ D, Module E.R (B D)]
  {W : Type} [AddCommGroup W] [Module E.R W]
  {ι : Type} {X : ι → Type} [∀ d, AddCommGroup (X d)] [∀ d, Module E.R (X d)]

/-- A propagation criterion on the tests themselves: upon doubling D,
detect vanishing after shaving by further cutting back to D. -/
def Sharp (goal : ∀ D, Submodule E.R (A D))
    (shave : ∀ D, A D →ₗ[E.R] B D)
    (down : ∀ D D', D ≤ D' → A D' →ₗ[E.R] A D) : Prop :=
  ∀ᶠ D in atTop, ∀ x ∈ goal (2 * D),
    shave D (down D (2 * D) (by rw [two_mul]; exact le_self_add) x) = 0 →
    shave (2 * D) x = 0

abbrev Compares (Δ : Type) (read : ∀ d, W →ₗ[E.R] X d)
    (goal : ∀ D, Submodule E.R (A D))
    (shave : ∀ D, A D →ₗ[E.R] B D)
    (down : ∀ D D', D ≤ D' → A D' →ₗ[E.R] A D)
    (α : ∀ D, W →ₗ[E.R] Δ → Bool → A D) : Prop :=
    (∀ᶠ D in atTop, ∀ w i j, α D w i j ∈ goal D) ∧
    (∀ D D' h w i j, down D D' h (α D' w i j) = α D w i j) ∧
    (∀ δ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ D in atTop,
      E.length (((amp Δ (shave D)).comp (α D)).ker.map (read δ)) ≤ ε) ∧
    (Sharp E goal shave down → ∀ᶠ D in atTop, ∀ δ,
      E.length (((amp Δ (shave D)).comp (α D)).ker.map (read δ)) = 0)

end

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
