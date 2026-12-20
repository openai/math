module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Decompose

/-! # Discharging small-width steps -/

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open HMat

private theorem shrink {S} {d : HMat ℕ} (hon : d.On S) (hd : d.Step)
    {q : ℚ} (hq : 0 < q) :
    ∃ (n : ℕ) (e : HMat ℕ), e.On S ∧ e.Step ∧ e ≤ q • diagId S ∧ n • e = d := by
  obtain ⟨r,hr,h⟩ := bound_diag hon
  obtain ⟨n,hn⟩ := exists_nat_gt (r / q)
  have hn' : (0 : ℚ) < n := (div_pos hr hq).trans hn
  refine ⟨n, (n : ℚ)⁻¹ • d, hon.rat_smul _, hd.rat_smul (inv_nonneg.mpr hn'.le), ?_, ?_⟩
  · calc
      _ ≤ (n : ℚ)⁻¹ • r • diagId S :=
        smul_le_smul_of_nonneg_left h (inv_nonneg.mpr hn'.le)
      _ ≤ q • diagId S := by
        rw [smul_smul]
        exact smul_le_smul_of_nonneg_right
          ((inv_mul_le_iff₀ hn').mpr ((div_lt_iff₀ hq).mp hn).le) (diagId_nonneg _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]

public theorem steps : Steps where
  bound := bound_diag
  walk {S a b} ha hb h {q} hq {P} base step := by
    rw [← add_sub_cancel a b]
    refine (hb.sub ha).step_induction (P := fun u => P (a+u)) (sub_nonneg.mpr h)
      (by simpa) ?_
    intro u d hu hu₀ hd hon le ih
    have wu := ha.add hu
    have lo : a ≤ a+u := le_add_of_nonneg_right hu₀
    rw [← add_assoc]
    have hi : a+u+d ≤ b := by rwa [add_assoc, ← le_sub_iff_add_le']
    obtain ⟨n,e,he,se,bound',eq⟩ := shrink hon hd hq
    rw [← eq] at hi ⊢
    clear eq
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc] at hi ⊢
      apply step _ _ _ he se bound'
        (lo.trans (le_add_of_nonneg_right (nsmul_nonneg se.nonneg n))) hi
      · exact ih ((le_add_of_nonneg_right se.nonneg).trans hi)
      · apply wu.add
        rw [← Nat.cast_smul_eq_nsmul ℚ]
        exact (se.width he).rat_smul _

end OAI.NumberTheory.BSD.RADCOM.Pen
