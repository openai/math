module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesBasic
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.AFExact

/-! # A line bundle has pure slope -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {X : R.C}

theorem net_line (i : IsoA (R.η X) (tUnit R.G)) :
    R.net (R.deg X) X = 0 := by
  have h : R.rk X = 1 := (R.rank_iso i).trans R.rank_unit
  rw [net,h,mul_one,sub_self]

variable [IsBundle X]

theorem slopeGE_line (i : IsoA (R.η X) (tUnit R.G)) :
    SlopeGE (R.deg X) X := by
  intro Y f hf
  have he := i.inv_epic.seq (R.exact.map_epic hf)
  by_cases h : i.inv ≫ₐ R.η.map f = 0
  · have : IsTorsion Y := ⟨he.cancel.mp (by rw [h,Mor.zero_seq,Mor.zero_seq])⟩
    exact (slopeGE_torsion _ _).net_nonneg
  · have hm : f.Monic := by
      apply (R.η_monic_iff _).mp
      rw [← i.hom_inv_seq (R.η.map f)]
      exact i.hom_monic.seq (Mor.monic_of_tUnit h)
    rw [← R.net_iso _ (hm.isIso hf).iso, net_line i]

theorem slopeLE_line (i : IsoA (R.η X) (tUnit R.G)) :
    SlopeLE (R.deg X) X := by
  intro Y f hf
  calc
    _ ≤ _ := le_add_of_nonneg_right (slopeGE_line i f.range.proj_epic)
    _ = R.net _ X := (R.net_exact _ ⟨hf,f.exact_range,f.range.proj_epic⟩).symm
    _ = 0 := net_line i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
