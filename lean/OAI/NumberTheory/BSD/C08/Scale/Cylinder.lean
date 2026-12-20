module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.BSD.Prob.Penalty.EndpointClosed

/-!
# Cylindrical pressure and capacity

Tensoring with a neutral bundle amplifies pressure by its length; hence
the same for `callOn`, by endpoint testing. No regularity needed on the cut.
-/

public section

set_option autoImplicit false
open Filter

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} [A.Tensor] [A.Tilted] {B C : A.Bundle}

theorem pressure_tens_top (P : Penalty B.Cut) (h : C.Neutral) (t : ℝ) :
    (B ⊗ᵦ C).D.pressure t (P.push (fun x => x ⊗ₛ ⊤)) =
      C.rank * B.D.pressure t P := by
  have H := Tilted.convolution B C P 0
  rw [Penalty.zero_push, add_zero, Degree.penalize_zero, law_D,
    neutral_iff_law.mp h, Law.amp, mul_smul_comm, mul_one, ← Law.amp] at H
  rw [Degree.pressure, ← ((B ⊗ᵦ C).closed_D.penalize _).call_law,
    H, Law.call_amp _ C.rank_nonneg, (B.closed_D.penalize _).call_law]
  rfl

theorem pressure_top_tens (h : B.Neutral) (P : Penalty C.Cut) (t : ℝ) :
    (B ⊗ᵦ C).D.pressure t (P.push (fun x => ⊤ ⊗ₛ x)) =
      B.rank * C.D.pressure t P := by
  have H := Tilted.convolution B C 0 P
  rw [Penalty.zero_push, zero_add, Degree.penalize_zero, law_D,
    neutral_iff_law.mp h, Law.amp, smul_mul_assoc, one_mul, ← Law.amp] at H
  rw [Degree.pressure, ← ((B ⊗ᵦ C).closed_D.penalize _).call_law,
    H, Law.call_amp _ B.rank_nonneg, (C.closed_D.penalize _).call_law]
  rfl

theorem callOn_tens_top (X : B.Cut) (h : C.Neutral) (t : ℝ) :
    (B ⊗ᵦ C).D.callOn (X ⊗ₛ ⊤) t = C.rank * B.D.callOn X t := by
  rw [← neg_neg t]
  apply tendsto_nhds_unique ((B ⊗ᵦ C).closed_D.tendsto_pressure_one _ _)
  refine ((B.closed_D.tendsto_pressure_one X (-t)).const_mul C.rank).congr' ?_
  exact Eventually.of_forall fun R => (pressure_tens_top (.one R X) h (-t)).symm

theorem callOn_top_tens (h : B.Neutral) (X : C.Cut) (t : ℝ) :
    (B ⊗ᵦ C).D.callOn (⊤ ⊗ₛ X) t = B.rank * C.D.callOn X t := by
  rw [← neg_neg t]
  apply tendsto_nhds_unique ((B ⊗ᵦ C).closed_D.tendsto_pressure_one _ _)
  refine ((C.closed_D.tendsto_pressure_one X (-t)).const_mul B.rank).congr' ?_
  exact Eventually.of_forall fun R => (pressure_top_tens h (.one R X) (-t)).symm

end OAI.NumberTheory.BSD.AC.Bundle
