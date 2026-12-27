module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Parts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reimburse harmonic shell
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums MeasureTheory Filter
open scoped Topology ComplexConjugate
open Set Real

variable {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {M : ℂ}
lemma rebate (g : GoodQ q) {η Z : ℝ} (r : Rate (aggregate q c) 0 0 M Z)
    (hη : 0 < η) (he : η < saving Z) :
    ∃ C > (0:ℝ), ∀ a : ℝ, log 2 ≤ a → ∀ b, a ≤ b →
      ‖(∑ᶠ v ∈ {v | log (q v) ∈ Ioc a b}, c v / q v)
        - M * log (b/a)‖ ≤ C * exp (-η*a) := by
  obtain ⟨C,d,bd⟩ := weight_recip.intervals g r hη he
  refine ⟨C,d,fun a l b h => ?_⟩
  have hw := bd _ l _ h (Ioc a b) ⟨ordConnected_Ioc, Ioc_subset_Icc_self⟩
  have integ : (∫ t in Ioc a b, (exp t : ℂ) * (↑(t⁻¹*exp (-t)) : ℂ)) =
      log (b/a) := by
    have f (t : ℝ) : exp t * (t⁻¹ * exp (-t)) = t⁻¹ := by
      rw [exp_neg, mul_left_comm, mul_inv_cancel₀ (exp_pos _).ne', mul_one]
    simp_rw [← Complex.ofReal_mul, f]
    rw [integral_complex_ofReal, ← intervalIntegral.integral_of_le h,
      integral_inv (by rw [uIcc_of_le h]; exact fun ht => (logFloor.trans_le l).not_ge ht.1)]
  rw [disc, integ] at hw
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z - _‖)
    (finsum_mem_congr rfl (fun v _ => ?_)))) hw
  have nz : (log (q v) : ℂ) ≠ 0 := by exact_mod_cast (log_pos' g v).ne'
  rw [exp_neg, exp_log (q_pos g v)]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
