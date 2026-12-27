module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Gaussian


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Choir Matrix Set Filter
open scoped Topology

/-- The Hom norm, h. -/
def h {I : Type} [Fintype I] (X : I → Voice) (a : I → ℂ) : ℝ :=
  Real.sqrt (pairing X a a).re

/-- Local traces of a linear combination. -/
def tone {I : Type} [Fintype I] (X : I → Voice) (a : I → ℂ)
    (v : Abelian.FinitePrime ℚ) (k : ℕ) : ℂ :=
  ∑ i, a i * tones (X i).D v k

/-! ### Observations -/

/-- Standard window with depth d, half-height w and center y. -/
def box (d w y : ℝ) : Set ℂ :=
  {z | (-d ≤ z.re ∧ z.re ≤ 0) ∧ |z.im - y| ≤ w}

/-- Number of distinct poles in a window W, given spectrum ρ. -/
def spots (W : Set ℂ) (ρ : ℂ → ℂ) : ℕ :=
  (W ∩ Function.support ρ).ncard

/-- Test function in the closed left half-plane, extended by zero. -/
structure Test (W : Set ℂ) (K L : ℝ) (f : ℂ → ℂ) : Prop where
  zero : ∀ z, z ∉ W → f z = 0
  bound : ∀ z, ‖f z‖ ≤ K
  lip : ∀ z w : ℂ, z.re ≤ 0 → w.re ≤ 0 → ‖f z - f w‖ ≤ L * ‖z - w‖

def Query (W : Set ℂ) (f : ℂ → ℂ) : Prop := ∃ K L, Test W K L f

/-- Reported integrals of test functions. Values on non-tests do not matter. -/
abbrev Report := (ℂ → ℂ) → ℂ

/-- Observation of ρ in window W.

Allows simultaneous errors: r arbitrary masses; total variation v;
bounded-Lipschitz seminorm b. We ask just the resulting error bound on
tests, along with linearity. The sum over poles has finite support. -/
structure Fits (W : Set ℂ) (ρ : ℂ → ℂ) (r v b : ℝ) (obs : Report) : Prop where
  r_nonneg : 0 ≤ r
  v_nonneg : 0 ≤ v
  b_nonneg : 0 ≤ b
  linear (I : Type) [Fintype I] (f : I → ℂ → ℂ) (c : I → ℂ)
      (hf : ∀ i, Query W (f i)) :
    obs (fun z => ∑ i, c i * f i z) = ∑ i, c i * obs (f i)
  error : ∃ S : Finset ℂ, ∃ d : ℂ → ℂ, (↑S : Set ℂ) ⊆ W ∧ (S.card : ℝ) ≤ r ∧
    ∀ K L : ℝ, 0 ≤ K → K ≤ L → ∀ f, Test W K L f →
      ‖obs f - (∑' z, ρ z * f z) - ∑ z ∈ S, d z * f z‖ ≤ v*K + b*L

/-! ### Matrices -/

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def observe (obs : Report) (F : ℂ → Sq n) : Sq n :=
  .of fun i j => obs (fun z => F z i j)

/-- Normalized Hilbert-Schmidt norm. -/
def hs (A : Sq n) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / n)

/-- Normalized trace norm. -/
def nuclear (A : Sq n) : ℝ :=
  ⨆ U : Matrix.unitaryGroup (Fin n) ℂ, (((U : Sq n)ᴴ * A).trace).re / n

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim
