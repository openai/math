module

public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Joint grade labels and the calibration identity
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace OAI.NumberTheory.BSD.C11

/-- A pair of symmetric matrices on the two-column plane.

The second (T) also uses real coefficients; upstream it comes from
a separate integral label. -/
abbrev Tag := Herm (Fin 2) ℝ × Herm (Fin 2) ℝ

abbrev Tag.g (t : Tag) : Herm (Fin 2) ℝ := t.1
abbrev Tag.T (t : Tag) : Herm (Fin 2) ℝ := t.2

structure TagLaw (a : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Tag) :
    Prop where
  measurable : Measurable f
  memLg : MemLp (fun x => (f x).g) 2 μ
  T_fin : ∃ s : Set (Herm (Fin 2) ℝ), s.Finite ∧ ∀ᵐ x ∂μ, (f x).T ∈ s
  mean_g : ∫ x, (f x).g ∂μ = 0
  mean_T : ∫ x, (f x).T ∂μ = 0
  mean_det : ∫ x, (f x).T.det ∂μ = 0
  cross (u w : Fin 2 → ℝ) : ∫ x, (f x).g.quad u * (f x).T.quad w ∂μ = a * (u ⬝ᵥ w)^2

end OAI.NumberTheory.BSD.C11
