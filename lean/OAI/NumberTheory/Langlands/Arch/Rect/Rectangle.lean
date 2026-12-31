module

public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
public import OAI.NumberTheory.Langlands.HeckeDefs
public import OAI.NumberTheory.Langlands.LocalFieldReal
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Rectangular Whittaker kernel

For passing from rank m to rank m+1 with an additional inducing character.
We integrate a Schwartz function on m-by-(m+1) matrices over the upper
unipotent; the resulting kernel is used to lift Whittaker functions.
These are the formulas for the Rankin–Selberg
functional equation strategy of `ArchRS`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

/-- Rectangular matrices. -/
abbrev Mat (m : ℕ) (K : Type) := Matrix (Fin m) (Fin (m+1)) K

/-- Standard frame `[1 0]`. -/
def frame (m : ℕ) (K : Type) [Zero K] [One K] : Mat m K :=
  (1 : Matrix (Fin (m+1)) (Fin (m+1)) K).submatrix Fin.castSucc id

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {m : ℕ}

/-- Upper unipotent Haar (standard character normalization). -/
abbrev du (n : ℕ) : Measure (unip n K) := unipHaar n (stdCharacter K).haar

variable (ψ : AddCharacter K) (Φ : 𝓢(Mat m K, ℂ))

/-- Oscillatory integrand. -/
def aFn (h : MGL m K) (g : MGL (m+1) K) (u : unip (m+1) K) : ℂ :=
  Φ ((h⁻¹).val * frame m K * u.1.val * g.val) * ψ⁻¹.whit u

/-- Unipotent kernel. -/
def A (h : MGL m K) (g : MGL (m+1) K) : ℂ :=
  ∫ u, aFn ψ Φ h g u ∂(du _)

variable (W : MGL m K → ℂ) (χ : LocalChar K)

/-- Integrand for the Whittaker lift. -/
def dFn (g : MGL (m+1) K) (h : MGL m K) : ℂ :=
  (χ (det g) : ℂ) * nu (m / 2) g *
    (W h * ((χ (det h) : ℂ)⁻¹ * nu (-((m+1)/2)) h) * A ψ Φ h g)

/-- Lift from smaller rank. -/
def D (g : MGL (m+1) K) : ℂ :=
  ∫ h, dFn ψ Φ W χ g h ∂(unipLocalQ m K)

/-- Absolute-value version (norm taken **after** unipotent integration). -/
def dAbs (g : MGL (m+1) K) : ℝ :=
  ∫ h, ‖dFn ψ Φ W χ g h‖ ∂(unipLocalQ m K)

lemma norm_D_le (g : MGL (m+1) K) :
    ‖D ψ Φ W χ g‖ ≤ dAbs ψ Φ W χ g :=
  norm_integral_le_integral_norm _

end OAI.NumberTheory.Langlands.Arch.Rect
