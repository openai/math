module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Embroidery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI

/-!
# Rationality of even modular symbols
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Module
open scoped ComplexConjugate

variable (E : EC ℚ)

private theorem period_tangent :
    ∃ b : E.Lie, b ≠ 0 ∧ (E.period : ℂ) • E.lieExtend ℂ b ∈ E.betti := by
  let : Unique (Fin E.dim) := by rw [E.dim_eq_one]; infer_instance
  refine ⟨_, E.neronBasis.ne_zero default, ?_⟩
  suffices E.period • E.lieExtend ℝ (E.neronBasis default) ∈ E.realLattice by
    rw [← E.lieExtend_real_mem_betti, map_smul, GS.lieExtendOver_lieExtend,
      ← Complex.coe_smul] at this
    exact this
  let m := finBasisOfFinrankEq ℤ E.realLattice E.finrank_realLattice_av
  rw [E.period_eq_det m, Basis.det_apply, Matrix.det_unique, mul_smul,
    Nat.cast_smul_eq_nsmul, ← GS.lieBasisOver_apply]
  apply nsmul_mem
  let b := E.lieBasisOver ℝ E.neronBasis
  let c := b.repr (m default).val default
  have h : c • b default ∈ E.realLattice := by
    have e := b.sum_repr (m default).val
    rw [Fintype.sum_unique] at e
    rw [show c • b default = _ from e]
    exact (m default).prop
  change |c| • b default ∈ E.realLattice
  rcases abs_choice c with e|e
  · rwa [e]
  · rw [e, neg_smul]; exact neg_mem h

theorem symbol_rat (u : ℚ) :
    ∃ r : ℚ, E.bob u + E.bob (-u : ℚ) = 2 * r * E.period := by
  obtain ⟨b,hb,hΩ⟩ := E.period_tangent
  obtain ⟨v,hv,h⟩ := E.spindle
  obtain ⟨k,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hb).mp
    (E.finrank_lie.trans E.dim_eq_one) v
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_smul hv
  let c : ℂ := (E.bob u + E.bob (-u : ℚ)) * k
  have hc : c • E.lieExtend ℂ b ∈ E.betti := by
    unfold c
    rw [mul_smul, Rat.cast_smul_eq_qsmul, ← map_smul, add_smul]
    exact add_mem (h _) (h _)
  obtain ⟨r,e⟩ := E.bob_period_ratio (ε := 1) one_ne_zero hc hΩ
    (by simp [c,E.bob_reflect,add_comm]) (by simp)
    ((map_ne_zero_iff _ (E.lieExtend_injective ℂ)).mpr hb)
    (by exact_mod_cast E.period_ne_zero)
  refine ⟨r / k / 2, ?_⟩
  push_cast
  field_simp
  simpa [c,mul_comm] using e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
