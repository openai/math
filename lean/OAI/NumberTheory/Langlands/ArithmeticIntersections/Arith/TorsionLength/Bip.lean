module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Colength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Alternate poles and direct sums. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} (ℓ : TorsionLength R)

theorem quot_prod {X Y : R.C} (U : Sb X) (V : Sb Y)
    [IsTorsion U.quot] [IsTorsion V.quot] :
    ℓ (U.prod V).quot = ℓ U.quot + ℓ V.quot := by
  rw [← ℓ.bip_eq]
  symm
  apply ℓ.iso
  have he : (bip.map U.proj V.proj).Epic := by
    rw [Mor.epic_iff_range, ← Mor.push_top, ← Sb.prod_top_top, Sb.push_map_prod,
      Mor.push_top, Mor.push_top, U.proj_epic.range, V.proj_epic.range, Sb.prod_top_top]
  exact he.iso (U.prod V).proj_epic (by
    rw [Sb.ker_proj, ← Mor.pull_bot, ← Sb.prod_bot_bot, Sb.pull_map_prod, Mor.pull_bot,
      Mor.pull_bot, Sb.ker_proj, Sb.ker_proj])

theorem debit_bip {A B C D : R.Bundle} {f : Mor A.gen B.gen}
    {g : Mor C.gen D.gen} (hf : A.Rat B f) (hg : C.Rat D g) :
    ℓ.debit (A.bip C) (B.bip D) (bip.map f g) = ℓ.debit A B f + ℓ.debit C D g := by
  have := hf.torsion_fee
  have := hg.torsion_fee
  rw [debit, hf.domain_bip hg, ℓ.quot_prod]
  rfl

variable {P Q S T : R.G} (L : Form P) (M : Form Q) (X : Form S) (Y : Form T)

@[simp] theorem pole_bip (f : Mor P Q) (g : Mor S T) :
    ℓ.pole (L.bip X) (M.bip Y) (bip.map f g) = ℓ.pole L M f + ℓ.pole X Y g := by
  rcases (le_top (a := ℓ.pole L M f)).eq_or_lt with h | h
  · rw [h, top_add]
    apply top_unique
    simpa [h] using ℓ.pole_comp_le (L.integral_inl X) (bip.map f g) (M.integral_fst Y)
  rcases (le_top (a := ℓ.pole X Y g)).eq_or_lt with k | k
  · rw [k, add_top]
    apply top_unique
    simpa [k] using ℓ.pole_comp_le (L.integral_inr X) (bip.map f g) (M.integral_snd Y)
  rw [pole_lt_top, Form.pole_lt_iff_rat] at h k
  rw [ℓ.pole_rep_eq h, ℓ.pole_rep_eq k]
  change ℓ.pole (L.rep.bip X.rep).form (M.rep.bip Y.rep).form (bip.map f g) = _
  erw [ℓ.pole_eq (h.bip k), ℓ.debit_bip h k,
    ENNReal.ofReal_add (ℓ.debit_nonneg h) (ℓ.debit_nonneg k)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
