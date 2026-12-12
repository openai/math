module

public import OAI.NumberTheory.Transcendence.Tensor.Price

/-!
# Frobenius coverage

The coverage condition needed for the Frobenius read extraction (`r:frobread`).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace

/-- Every momentum beyond a cutoff, after contraction by some power of
the prime, belongs to the region where a read at profile `f` suffices for
an output at site `v`. -/
@[expose] public def FrobCover (q : ℕ) (f : Plane → ℝ) (v : Plane) (A : ℝ) : Prop :=
  ∀ P, A < ⟪v, P⟫_ℝ →
    ∃ n : ℕ, ⟪v, ((q : ℝ) ^ n)⁻¹ • P⟫_ℝ ≤ f (((q : ℝ) ^ n)⁻¹ • P)

public lemma FrobCover.mono {q : ℕ} {f g : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hfg : ∀ P, f P ≤ g P) :
    FrobCover q g v A := by
  intro P hP
  obtain ⟨n, hn⟩ := h P hP
  exact ⟨n, hn.trans (hfg _)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
