module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs

/-!
# Approximation by the image of a map

A density criterion in terms of approximation at arbitrarily small cost,
uniform on balls, with a radius bound on preimages.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Pointwise Topology NNReal ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ACloud

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable (A : ACloud E X) (B : ACloud E Y) (f : A.tame →ₗ[E.R] B.tame)

/-- Approximate every point of the radius-`r` ball within error `δ` by
images from some radius-`s` ball, at arbitrarily small cost. -/
def Approx : Prop :=
  ∀ r δ : ℝ≥0, 0 < δ → ∀ c : ℝ≥0∞, 0 < c → ∃ s : ℝ≥0,
    E.h (B.ball r) {y | ∃ x : A.tame, (x : X) ∈ A.ball s ∧ y - (f x : Y) ∈ B.ball δ} ≤ c


variable {A B f}

/-- Every tame point can be approximated. -/
theorem Approx.tame (h : A.Approx B f) (y : B.tame) (δ : ℝ≥0) (hδ : 0 < δ)
    (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ s : ℝ≥0, E.cost {m | ∃ x : A.tame, (x : X) ∈ A.ball s ∧
      m • (y : Y) - (f x : Y) ∈ B.ball δ} ≤ c := by
  obtain ⟨r,w⟩ := B.mem_tame.mp y.property _ (ENNReal.half_pos hc.ne')
  obtain ⟨s,p⟩ := h r δ hδ _ (ENNReal.half_pos hc.ne')
  refine ⟨s,(E.payBind w ?_).trans (ENNReal.add_halves _).le⟩
  intro m hm
  simp only [mul_smul]
  exact (E.le_h hm _).trans p


end OAI.NumberTheory.Langlands.BlochKato.TP.ACloud
