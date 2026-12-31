module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Colength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormDomainTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-! Scaling alternate poles under tensor products. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} (ℓ : TorsionLength R)

section

variable {A B : R.Bundle} {f : Mor A.gen B.gen}

theorem debit_wr (hf : A.Rat B f) (V : R.Bundle) :
    ℓ.debit (A.tensor V) (B.tensor V) (f ▷ₐ V.gen) =
      V.rank * ℓ.debit A B f := by
  have := hf.torsion_fee
  rw [debit, debit, hf.domain_wr, V.rank_eq_rk, ← ℓ.tensor_right]
  symm
  apply ℓ.iso
  exact ((R.rightExact_right V.obj).quotComp_isIso _).iso.symm

theorem debit_wl (hf : A.Rat B f) (V : R.Bundle) :
    ℓ.debit (V.tensor A) (V.tensor B) (V.gen ◁ₐ f) =
      V.rank * ℓ.debit A B f := by
  have := hf.torsion_fee
  rw [debit, debit, hf.domain_wl, V.rank_eq_rk, ← ℓ.tensor]
  symm
  apply ℓ.iso
  exact ((R.rightExact_left V.obj).quotComp_isIso _).iso.symm

end

variable {P Q S : R.G} {L : Form P} {M : Form Q} {f : Mor P Q}

theorem pole_wr (hf : L.pole M f < ⊤) (N : Form S) :
    ℓ.pole (L.tensor N) (M.tensor N) (f ▷ₐ S) =
      ENNReal.ofReal (R.rank S) * ℓ.pole L M f := by
  have h := Form.pole_lt_iff_rat.mp hf
  rw [ℓ.pole_rep_eq h]
  change ℓ.pole (L.rep.tensor N.rep).form (M.rep.tensor N.rep).form (f ▷ₐ S) = _
  erw [ℓ.pole_eq (h.wr N.rep), ℓ.debit_wr h,
    ENNReal.ofReal_mul (show 0 ≤ N.rep.rank from R.rank_nonneg _)]
  rfl

theorem pole_wl (hf : L.pole M f < ⊤) (N : Form S) :
    ℓ.pole (N.tensor L) (N.tensor M) (S ◁ₐ f) =
      ENNReal.ofReal (R.rank S) * ℓ.pole L M f := by
  have h := Form.pole_lt_iff_rat.mp hf
  rw [ℓ.pole_rep_eq h]
  change ℓ.pole (N.rep.tensor L.rep).form (N.rep.tensor M.rep).form (S ◁ₐ f) = _
  erw [ℓ.pole_eq (h.wl N.rep), ℓ.debit_wl h,
    ENNReal.ofReal_mul (show 0 ≤ N.rep.rank from R.rank_nonneg _)]
  rfl

theorem pole_zero_rank (h : R.rank P = 0) :
    ℓ.pole L M f = 0 :=
  ℓ.pole_eq_zero (Form.pole_eq_zero.mp (Form.pole_zero_rank h))

variable (L M f)

private theorem extend_bound (s : ℝ) (hs : 0 ≤ s) (a b : ENNReal)
    (z : s = 0 → b = 0) (e : a < ⊤ → b = ENNReal.ofReal s * a) :
    b ≤ ENNReal.ofReal s * a := by
  rcases (le_top (a := a)).eq_or_lt with h | h
  · rcases hs.eq_or_lt with k | k
    · rw [z k.symm]; exact zero_le
    · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr k).ne']; exact le_top
  exact (e h).le

theorem pole_wr_le (N : Form S) :
    ℓ.pole (L.tensor N) (M.tensor N) (f ▷ₐ S) ≤
      ENNReal.ofReal (R.rank S) * ℓ.pole L M f :=
  extend_bound _ (R.rank_nonneg _) _ _
    (fun z => ℓ.pole_zero_rank (by rw [R.rank_tensor, z, mul_zero]))
    (fun h => ℓ.pole_wr (ℓ.pole_lt_top.mp h) N)

theorem pole_wl_le (N : Form S) :
    ℓ.pole (N.tensor L) (N.tensor M) (S ◁ₐ f) ≤
      ENNReal.ofReal (R.rank S) * ℓ.pole L M f :=
  extend_bound _ (R.rank_nonneg _) _ _
    (fun z => ℓ.pole_zero_rank (by rw [R.rank_tensor, z, zero_mul]))
    (fun h => ℓ.pole_wl (ℓ.pole_lt_top.mp h) N)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
