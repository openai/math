module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Exact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory Filter BSDSpec Laurent Topology MeasureTheory
open scoped ENNReal

open Disk Exact

/-! ## Scalar potentials -/

/-- Subharmonic on an open set, allowing identically `⊥`. -/
structure SubharmonicOn (u : ℂ → EReal) (U : Set ℂ) : Prop where
  ne_top (z) : z ∈ U → u z ≠ ⊤
  usc (z) : z ∈ U → UpperSemicontinuousAt u z
  le_mean (z r) : 0 < r → Metric.closedBall z r ⊆ U → u z ≠ ⊥ →
    (∀ᵐ w ∂(circle z r), u w ≠ ⊥) ∧
    Integrable (fun w => (u w).toReal) (circle z r) ∧
    (u z).toReal ≤ ∫ w, (u w).toReal ∂(circle z r)

/-- Outside a polar set in U. -/
def CopolarOn (p : ℂ → Prop) (U : Set ℂ) : Prop :=
  ∃ u, SubharmonicOn u U ∧ (∀ᵐ z ∂volume, z ∈ U → u z ≠ ⊥) ∧
    ∀ z, z ∈ U → u z ≠ ⊥ → p z

/-- Mean on circle minus value at center (for finite value there). -/
def increment (u : ℂ → EReal) (z : ℂ) (r : ℝ) : ℝ :=
  (∫ w, (u w).toReal ∂(circle z r)) - (u z).toReal

open InnerProductSpace Laplacian in
/-- The distributional Laplacian divided by `2π` on U is `μ - ν`. -/
structure CurvatureOn (u : ℂ → ℝ) (U : Set ℂ) (μ ν : Measure ℂ) : Prop where
  locallyIntegrableOn : LocallyIntegrableOn u U
  finite (K) : IsCompact K → K ⊆ U → μ K < ∞ ∧ ν K < ∞
  test (φ : ℂ → ℝ) (smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
      (supp : HasCompactSupport φ) (subset : tsupport φ ⊆ U) :
    (∫ z, u z * Δ φ z) = 2 * Real.pi * ((∫ z, φ z ∂μ) - ∫ z, φ z ∂ν)

/-- Subharmonic on U, finite a.e., with its curvature (Riesz measure). -/
structure Riesz (u : ℂ → EReal) (U : Set ℂ) (μ : Measure ℂ) : Prop
    extends SubharmonicOn u U where
  ae_ne_bot : ∀ᵐ z ∂volume, z ∈ U → u z ≠ ⊥
  curvature : CurvatureOn (fun z => (u z).toReal) U μ 0

/-! ## Operator hypotheses -/

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {X Y W : B.C}

structure E9 (a : ℕ → (X ⟶ Y)) (e : W ≅ X) (C : ℝ) (r : ℕ) : Prop where
  cost : B.cost e.hom 0 = 0
  nonneg : 0 ≤ C
  bound (t : ℝ) (ht : 0 ≤ t) :
    (∑' k : ℕ, (k+1 : ℝ≥0∞) * B.cost (e.hom ≫ a k) (-t - 2 * Real.log (k+1))) ≤
      ENNReal.ofReal (C * (1+t)^r)

/-- One disk expansion (after `e`). It suffices to give compatibility
on the interior, by partial sums in cost topology. -/
def Develops (a : Entry X Y) (d : Closed) (e : W ≅ X) : Prop :=
  (∃ C r, E9 (a.coeff d) e C r) ∧
    ∀ z : ℂ, ‖z‖ < 1 →
      Tendsto (fun n => ∑ k ∈ Finset.range n, z^k • (e.hom ≫ a.coeff d k))
        atTop (𝓝 (e.hom ≫ a.val (d.c + d.r * z)))

/-- Compatible expansions on all closed disks in U. -/
def Expanded (a : Entry X Y) (U : Set ℂ) : Prop :=
  ∀ d : Closed, d.set ⊆ U → 0 < d.r → ∃ W : B.C, ∃ e : W ≅ X, Develops a d e

/-- Log determinant of the identity plus the entry. -/
def determinant (a : Entry X X) (z : ℂ) : EReal :=
  B.logDet (a.plusId.val z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
