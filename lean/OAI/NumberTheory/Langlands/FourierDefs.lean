module

public import OAI.Analysis.Langlands.Frobenius
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Fourier coefficients (definition)

Convention: use the matrix at `g⁻¹`.
For integrals of matrix-valued functions, we use Frobenius norm instances.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace URep

/-- Matrix type shortcut. -/
abbrev Mat (X : URep G) := Matrix (Fin X.dim) (Fin X.dim) ℂ

/-- Fourier coefficient at a unitary representation. -/
def fourier [MeasurableSpace G] (X : URep G) (μ : Measure G) (f : G → ℂ) : X.Mat :=
  ∫ g, f g • X.ρ g⁻¹ ∂μ

end URep

namespace UDual

open MeasureTheory.Langlands

variable (X : UDual G)

/-- Matrix type shortcut. -/
abbrev Mat := X.urep.Mat

/-- Trigonometric polynomial with a prescribed coefficient. -/
def poly (A : X.Mat) : C(G, ℂ) :=
  ⟨fun g => X.dim * (A * X.ρ g).trace,
    continuous_const.mul (continuous_const.mul X.urep.continuous_ρ).matrix_trace⟩

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Fourier coefficient. -/
def fourier (f : G → ℂ) : X.Mat :=
  X.urep.fourier (haarProb G) f

/-- Projection. -/
def proj (f : G → ℂ) : C(G, ℂ) :=
  X.poly (X.fourier f)

end UDual
end OAI.NumberTheory.Langlands
