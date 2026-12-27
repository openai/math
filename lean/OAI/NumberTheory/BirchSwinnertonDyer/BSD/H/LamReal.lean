module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Lam

/-! Integrals on reciprocal-frequency intervals. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory Filter Topology
open Set
variable {a b : ℝ}

lemma Lam_finite_Icc (ha : 0 < a) (b : ℝ) : Lam (Icc a b) < ⊤ :=
  Lam_finite (isClosed_Icc.isOpen_compl.mem_nhds fun h => ha.not_ge h.1)

lemma Lam_finite_Ioc (ha : 0 < a) (b : ℝ) : Lam (Ioc a b) < ⊤ :=
  lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (Lam_finite_Icc ha b)

lemma integrable_Lam (ha : 0 < a) (b : ℝ) : IntegrableOn (fun x => x) (Ioc a b) Lam :=
  (Lam_integrableOn_Icc ha continuous_id').mono_set Ioc_subset_Icc_self

lemma integral_Lam (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioc a b, x ∂Lam = Real.log b - Real.log a := by
  rw [Lam_integral_id ha hab,Real.log_div (ha.trans_le hab).ne' ha.ne']

lemma mass_Lam (ha : 0 < a) (hab : a ≤ b) :
    Lam.real (Ioc a b) = a⁻¹ - b⁻¹ := by
  rw [LamReal_Ioc ha hab,one_div,one_div]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
