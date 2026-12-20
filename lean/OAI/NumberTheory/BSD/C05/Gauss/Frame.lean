module
public import OAI.NumberTheory.BSD.C05.Gauss.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame
open ProbabilityTheory MeasureTheory

variable (ι : Type*) (m : ℕ)

/-- Probe input: left and right halves. -/
abbrev Pair := (ι → ℝ) × (ι → ℝ)

abbrev Frame := Fin m → Pair ι

abbrev base [Fintype ι] : Measure (Pair ι) := (white ι).prod (white ι)

abbrev cols [Fintype ι] : Measure (Frame ι m) := Measure.pi (fun _ => base ι)

variable {ι m}

/-- Column combinations with separate parameters in the two halves. -/
def run (F : Frame ι m) : Pair (Fin m) →ₗ[ℝ] Pair ι where
  toFun s := (∑ i, s.1 i • (F i).1, ∑ i, s.2 i • (F i).2)
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c s := by simp [mul_smul, Finset.smul_sum]

theorem run_def (F : Frame ι m) (s : Pair (Fin m)) :
    run F s = (∑ i, s.1 i • (F i).1, ∑ i, s.2 i • (F i).2) := rfl

end OAI.NumberTheory.BSD.GFrame
