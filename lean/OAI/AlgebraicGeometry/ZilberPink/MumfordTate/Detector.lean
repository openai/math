module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
public import OAI.NumberTheory.Transcendence.Groups.Group.Model

/-!
# A detector tensor

Given an instrument we will find a tensor expression working to detect the
Mumford–Tate subgroup at every mark. A detecting tensor (tensorDetector) can be taken
no larger than is needed to span the fixed vectors, and can also simulate every
fixed vector in the expression at low cost. Use eval over arbitrary algebras to state
scheme-level properties.

As in PeriodRelations Reconstruction packing, GeometricPeriods TensorTest etc.; also §M and endpoint
of Zilber–Pink. Credits throughout as project.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Fixes this integral vector. -/
def FixesTensor (G : Subgroup (GL n ℂ)) (e : TensorExpr) (v : e.idx n → ℤ) : Prop :=
  ∀ g ∈ G, (e.eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v

/-- Cutting property of an integral vector. -/
structure Cuts (G : Subgroup (GL n ℂ)) (e : TensorExpr) (v : e.idx n → ℤ) : Prop where
  mem_iff (g : GL n ℂ) :
    g ∈ G ↔ (e.eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v
  scheme {A : Type} [CommRing A] [Algebra ℚ A] (g : GL n A) :
    g ∈ modelPoints ℚ G A ↔ (e.eval g).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v

variable (n) in
def Intertwines (e : TensorExpr) (C : Matrix (e.idx n) (e.idx n) ℤ) : Prop :=
  ∀ {A : Type} [CommRing A] (g : GL n A),
    C.map Int.cast * (e.eval g).val = (e.eval g).val * C.map Int.cast

/-- Allowance for minors-based denominator and numerator sizes. -/
def allowance (q : ℕ) (H : ℝ) : ℝ :=
  (2 + q + H) ^ ((q + 2)^4)

/-- A detector also usable for obtaining all fixed vectors, cheaply. -/
structure TensorDetector (G : Subgroup (GL n ℂ)) (e : TensorExpr) (v : e.idx n → ℤ) : Prop
    extends Cuts G e v where
  find (w) (h : FixesTensor G e w) :
    ∃ (C : Matrix (e.idx n) (e.idx n) ℤ) (m : ℤ),
      Intertwines n e C ∧ m ≠ 0 ∧ C *ᵥ v = m • w ∧
      max ‖C‖ ‖m‖ ≤ allowance (Fintype.card (e.idx n)) (‖v‖ + ‖w‖)

/-- Fixed vectors spanned by short ones. -/
def Short (G : Subgroup (GL n ℂ)) (e : TensorExpr) (H : ℝ) : Prop :=
  ∀ w, FixesTensor G e w → (Int.cast ∘ w) ∈ Submodule.span ℚ
    {y : e.idx n → ℚ | ∃ v, FixesTensor G e v ∧ ‖v‖ ≤ H ∧ Int.cast ∘ v = y}

/-- Uniform detector expression for all marks. -/
def HasDetector {i : FI} (X : AffineSystem i) (e : TensorExpr) : Prop :=
  ∀ (s : X.H.Mark) (H : ℝ), 0 ≤ H → Short (X.V.fiber s).mt e H →
    ∃ v, TensorDetector (X.V.fiber s).mt e v ∧ ‖v‖ ≤ H

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
