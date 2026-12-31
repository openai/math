module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Lower bounds for d on combined cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B : R.Bundle} {x : A.Cut} {y : B.Cut} {r s : ℝ}

theorem le_d_iff_monic :
    (r : EReal) ≤ A.d x ↔ ∃ (Z : R.Bundle) (f : Mor Z.obj A.obj),
      f.Monic ∧ (Z.map A f).range = x ∧ r ≤ Z.deg := by
  constructor
  · intro h
    have hr : A.Rational x := d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le h).ne'
    rw [hr.d_eq, EReal.coe_le_coe_iff] at h
    refine ⟨hr.subbundle, _, (A.sat x).incl_monic, ?_, h⟩
    rw [hr.subbundle_map, Sb.range_incl]
  · rintro ⟨Z,f,hf,rfl,hr⟩
    rw [← fiber_range]
    refine le_trans ?_ (A.deg_le_d_fiber _)
    rw [R.deg_range_of_monic hf]
    exact EReal.coe_le_coe_iff.mpr hr

theorem le_d_prod (h : (r : EReal) ≤ A.d x) (k : (s : EReal) ≤ B.d y) :
    ((r+s : ℝ) : EReal) ≤ (A.bip B).d (x.prod y) := by
  obtain ⟨Z,f,hf,rfl,hr⟩ := le_d_iff_monic.mp h
  obtain ⟨W,g,hg,rfl,hs⟩ := le_d_iff_monic.mp k
  refine le_d_iff_monic.mpr ⟨Z.bip W, _, bip.monic_map hf hg, ?_, ?_⟩
  · rw [map_bip_map, bip.range_map]
  · exact (add_le_add hr hs).trans_eq (R.deg_bip ..).symm

theorem le_d_tLeft (ha : A.Neutral) (h : (r : EReal) ≤ B.d y) :
    ((A.rank * r : ℝ) : EReal) ≤ (A.tensor B).d ((tLeft A.gen).sub y) := by
  obtain ⟨Z,f,hf,rfl,hr⟩ := le_d_iff_monic.mp h
  refine le_d_iff_monic.mpr ⟨A.tensor Z, aid _ ⊗ₐ f, (R.exact_left _).map_monic hf, ?_, ?_⟩
  · rw [map_tensor, map_aid, (R.exact_leftG _).sub_range]
    rfl
  · have hd : R.deg A.obj = 0 := ha.deg
    have he : R.rk A.obj = A.rank := R.rank_iso A.iso
    change _ ≤ R.deg (_ ⊗ₒ _)
    rw [R.deg_tensor, hd, zero_mul, add_zero, he]
    exact mul_le_mul_of_nonneg_left hr (R.rank_nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
