module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Book
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Times

/-!
# Regular literal multipliers

Convolution should be injective after reduction at almost all primes;
we only ask this via coefficient norms. Fixed-polynomial powers will be a
standard source.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly MvPolynomial

variable {μ : Type} {u : Ultrafilter ℕ}

/-- Coefficients integral with at least one unit at point x. -/
def Bright (x : PinPoint) (f : Poly μ) : Prop :=
  (∀ e, x.abv (f.coeff e) ≤ 1) ∧ ∃ e, x.abv (f.coeff e) = 1

structure Regular (τ : Raw μ u) : Prop where
  ne : τ ≠ 0
  desc : ∃ F, τ ∈ over u F
  bound : ∃ p, τ ∈ bound u p
  rect : ∃ l h, τ ∈ rect u l h
  bright : ∃ S : Finset (Place ℚ), ∀ᶠ n in u,
    ∀ x : PinPoint, x.rational ∉ S → Bright x (film τ n)

variable {τ : Raw μ u}

lemma Regular.eventually_over (h : Regular τ) : ∀ᶠ F : GField in atTop, τ ∈ over u F := by
  obtain ⟨F,hF⟩ := h.desc
  exact (eventually_ge_atTop F).mono fun _ h => over_mono h hF

class RegularAPI : Prop where
  regular_monomial {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
      (e : ℕ → μ →₀ ℕ)
      (h : ∃ C : ℝ, ∀ᶠ n in u, ∀ i, (e n i : ℝ) ≤ C * n.factorial) :
      Regular (↑(fun n => monomial (e n) (1 : K)) : Raw μ u)
  regular_pow {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
      (f : Poly μ) (hf : f ≠ 0) (e : ℕ → ℕ)
      (h : ∃ C : ℝ, ∀ᶠ n in u, (e n : ℝ) ≤ C * n.factorial) :
      Regular (↑(fun n => f ^ (e n)) : Raw μ u)
  regular_mul {μ : Type} [Finite μ] {u : Ultrafilter ℕ} {τ σ : Raw μ u} :
      Regular τ → Regular σ → Regular (τ * σ)

export RegularAPI (regular_monomial regular_pow)

variable [Finite μ] [RegularAPI]

lemma Regular.mul {σ : Raw μ u} (ht : Regular τ) (hs : Regular σ) :
    Regular (τ * σ) := RegularAPI.regular_mul ht hs

lemma regular_one (hu : (u : Filter ℕ) ≤ atTop) : Regular (1 : Raw μ u) := by
  exact regular_monomial hu (μ := μ) 0
    ⟨0, Eventually.of_forall (by simp)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
