module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTag
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Profile

/-!
# Statement: transfer from virtual spectral algebras
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

/-- Transfer theorem (r:interface, with our certificate rules).

Goal: certify the label signal `z` at tag `n` on a profile clearing `g` on
`D`, via arbitrarily cheap virtual programs.

Suffices to show, for each `P ∈ D`, that `z` passes tag `n` there in all virtual
spectral algebras over the residue field which respect the initial constraints:
with constant gap `g P`, each tag on a label signal passes wherever a corresponding
certified profile clears this gap.

`π` is reduction; we just need a surjection onto a field, such that elements
reducing to zero are multiples of p.
-/
def Theorem : Prop :=
  ∀ {R k L X : Type} [CommRing R] [Field k] [Finite X] (T : Bose R L X)
    (π : R →+* k) (_ : Function.Surjective π)
    {p m : ℕ} (_ : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (_ : n ≤ m)
    (D : Set Momentum) (_ : IsCompact D)
    (g : Momentum → ℝ) (_ : ContinuousOn g D) (_ : ∀ P ∈ D, 0 < g P),
    (∀ P ∈ D, ∀ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      (∀ y i f, T.Tag p i (Signal.C y) f →
        ∀ Q, (g P : EReal) < f.eval Q → A.Pass i (φ (π ∘ y)) Q) →
      A.Pass n (φ (π ∘ z)) P) →
    T.VTag p n z (fun f => ∀ P ∈ D, (g P : EReal) < f.eval P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
