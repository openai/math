module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCharges

/-!
# Early agreement and scales

Finite-precision formulation of ref-clocks and other agreements of the three
reflecting theorems; see “The marked problem and the last cut”.
In `Fits` we also include visibility up to half the early comparison interval,
in any such comparison chart, with a deadline bound strictly before launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Elementwise

/-- Wall stress in cylinder coordinates. Used on `X.dom`. -/
abbrev Universe.stress (X : Universe) := X.W.stress X.U

namespace Scale

/-- Explicit tolerance. -/
def tol (k : ℕ) : ℝ := (k + 1000 : ℝ)⁻¹

variable (R : Scale)

/-- Absolute time-translation charge of the reference. -/
def E := |R.ref.data.charges.1|

structure KeepsTime (k : ℕ) (L : ℝ) : Prop where
  lower : R.E ^ (-1 + tol k) ≤ L
  upper : R.E ^ (-1 - tol k) ≥ L
  early : R.E * L ≤ tol k

/-- Early-time estimates and initial sizes. -/
structure Fits (k : ℕ) (X : Universe) (b : Rep) : Prop where
  mg : X.MG
  admissible : X.data.Admissible
  chart : X.Match R.T₀ b
  wall {q : cyl} : q.1 ∈ Icc 0 R.T₀ → q ∈ X.dom
  small : ∀ p ∈ earlySlab R.T₀, jnorm k (b - bg) p ≤ tol k
  small_stress : ∀ q : cyl, q.1 ∈ Icc 0 R.T₀ → stressSize k X.stress q ≤ tol k
  eps_lower : ∀ j ≤ k, R.E ^ (1/2 + tol k) ≤ b.eps j
  eps_upper : ∀ j ≤ k, R.E ^ (1/2 - tol k) ≥ b.eps j
  gap : ∀ j ≤ k, 1 ≤ j → (k : ℝ) ≤ R.T₀ * (b.eps j)^2
  early : ∀ D, earlySlab R.T₀ ⊆ D → b.wall.Good ∞ D →
    ∀ f, b.wall.Emb X.W ∞ D X.U f →
    ∀ x ∈ earlySlab (R.T₀/2), ∃ y ∈ X.face,
      (X.mark y).1 ≤ R.T - 1 ∧ X.h.Chron X.U (f x) y
  reach : ∀ x ∈ X.initial, ∃ y ∈ X.face, (X.mark y).1 ≤ R.T - 1 ∧ X.h.Chron X.U x y
  /-- Interior witness; not just at the wall. -/
  lit : ∃ p ∈ sheet, rad (sp p) < 2/3 ∧
    R.E ^ (1/2 + tol k) ≤ jnorm 0 (b - bg) p ∧ (k : ℝ) ≤ R.T₀ * (jnorm 1 (b - bg) p)^2

/-- Quantitative decay and scale comparisons for a reference spacetime.
Used with k tending to infinity. -/
structure Good (k : ℕ) : Prop extends R.Fits k R.ref R.a where
  positive : 0 < R.E
  smallEnergy : R.E ≤ tol k
  room : 20 ≤ R.T₀
  later : R.T₀ + 4 ≤ R.T
  clock₀ : R.KeepsTime k R.T₀
  clock : R.KeepsTime k R.T
  m_pos : 0 < R.m
  tiny : R.m ≤ R.E ^ k
  reverse : R.E * (-Real.log R.m) ≤ 1

/-- Quantitative agreement, in the same early-time slab gauge throughout. -/
structure Agrees (k : ℕ) (X : Universe) (b : Rep) : Prop extends R.Fits k X b where
  metric : ∀ p ∈ earlySlab R.T₀, jnorm k (b - R.a) p ≤ R.E ^ k
  stress : ∀ q : cyl, q.1 ∈ Icc 0 R.T₀ →
    stressSize k (X.stress - R.ref.stress) q ≤ R.E ^ k
  charge : ‖X.data.charges - R.ref.data.charges‖ ≤ R.E ^ k

/-- A development agreeing to the stated precision. -/
def Comp (k : ℕ) (X : Universe) : Prop := ∃ b, R.Agrees k X b

/-- Same ten charges. -/
def Exact (d : IData) : Prop := d.charges = R.ref.data.charges

/-- An experiment succeeds openly at the stated precision. -/
def Meets (k : ℕ) (P : Universe → Prop) : Prop :=
  ∃ O : Set IData, IData.Open O ∧ (∃ d ∈ O, R.Exact d) ∧
    ∀ d ∈ O, ∃ X : Universe, X.data = d ∧ R.Comp k X ∧ P X

/-- Neighborhood of agreement. -/
def Zone (k : ℕ) (d : IData) : Prop :=
  ∃ O, IData.Open O ∧ d ∈ O ∧ ∀ X : Universe, X.MG → X.data ∈ O → R.Comp k X

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
