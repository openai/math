module

public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.DepthCuts

/-! # Period tooth: lifting behind an arbitrary through matrix -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open Depths

variable {N C : Ac.{0}} [Abel C] [Depths C] [Measured C]
  {W : Wires N C} {A B X Y : N} {t e : ℝ}

/-- Deficit in surjectivity. -/
def shortfall (W : Wires N C) (t : ℝ) (f : W.Mat X Y) :=
  len C (W.eval t Y) - W.crk t f

theorem crk_pre (he : 0 ≤ e) {p : W.Mat A X} (hp : W.Period p e)
    (t : ℝ) (f : W.Mat X Y) :
    W.crk (t + e) (p ≫ₐ f) = W.crk t f := by
  have h := W.sb_D_range f (show t ≤ t + e from le_add_of_nonneg_right he)
  rw [add_sub_cancel_left] at h
  rw [Wires.crk, Length.rk, W.coeff_seq, Mor.range_seq, hp.range, ← h]
  let g := W.coeff f (t + e)
  calc
    _ = (len C).sb ((g.factor ≫ₐ g.range.incl).push (D e _)) := by rw [Mor.factor_incl]
    _ = _ := by rw [Mor.seq_push, push_D _ g.factor_epic, Length.sb_push_monic _ g.range.incl_monic]

theorem crk_post (he : 0 ≤ e) {p : W.Mat Y A} (hp : W.Period p e)
    (t : ℝ) (f : W.Mat X Y) :
    W.crk (t + e) (f ≫ₐ p) = W.crk t f := by
  have le : t ≤ t + e := le_add_of_nonneg_right he
  have step : (len C).rk (W.coeff f (t + e) ≫ₐ W.down le Y) = W.crk t f := by
    rw [W.coeff_down, (len C).rk_epic_seq (W.down_epic le X)]
    rfl
  rw [Wires.crk, W.coeff_seq, ← step, Length.rk_eq_quot_ker, Length.rk_eq_quot_ker,
    Mor.ker_seq, Mor.ker_seq, hp.ker, W.K_eval, add_sub_cancel_right, W.down_ker]

/-- Move a period-marked column `n;f` behind a wire g at one width.
The loss on the moved source denominator is at most the target
surjectivity deficit of g. -/
theorem tooth [W.Rich] (he : 0 ≤ e) {n : W.Mat A A} (hn : W.Period n e)
    (t : ℝ) (g : W.Mat X Y) (f : W.Mat A Y) :
    ∃ (f' : W.Mat A X) (a : W.Mat A A),
      W.coeff (n ≫ₐ f' ≫ₐ g) t = W.coeff (a ≫ₐ n ≫ₐ f) t ∧
      shortfall W t a ≤ shortfall W t g := by
  let q := W.coeff f t ≫ₐ (W.coeff g t).range.proj
  obtain ⟨s, eq⟩ := W.column q.ker
  obtain ⟨a, ha⟩ := hn.factor (g := n ≫ₐ s) (by
    rw [Wires.Delay, W.coeff_seq, (show W.coeff n e = 0 from hn.delay), Mor.zero_seq])
  obtain ⟨z, hz⟩ := W.factor_window (W.coeff g t) (W.coeff s t ≫ₐ W.coeff f t) (by
    rw [Mor.range_seq, Mor.push_le_iff, eq]
    simp only [q, Mor.ker_seq, Sb.ker_proj, le_refl])
  obtain ⟨f', ef⟩ := W.lift z
  refine ⟨f', a, ?_, ?_⟩
  · rw [← Mor.seq_assoc a, ha, Mor.seq_assoc]
    simp only [W.coeff_seq, ef, hz]
  · rw [shortfall, shortfall, ← crk_post he hn t a, ha, crk_pre he hn,
      Wires.crk, Length.rk, eq]
    rw [Wires.crk, Length.rk, ← (len C).sb_add_quot (W.coeff g t).range,
      ← (len C).ker_add_rk q, add_sub_cancel_left, add_sub_cancel_left]
    exact (len C).rk_le_tgt q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
