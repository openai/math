module

public import OAI.NumberTheory.Langlands.Bose.Panel
public import OAI.NumberTheory.Langlands.Bose.Psi
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Diagonal prices for independent columns -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


namespace Stage

private theorem geom (q : ℕ) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 < c) :
    esoft d (fun n : ℕ => if q ≠ 0 → n < q then ↑(n*(-c)) else ⊥) =
    ↑(psi q d c) := by
  unfold esoft
  rcases hd.eq_or_lt with rfl|hd
  · rw [ite_eq_right (lt_irrefl _), psi_zero]
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le 0 ?_)
    · dsimp only; split
      · exact EReal.coe_le_coe_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (neg_nonpos.mpr hc.le))
      · exact bot_le
    · dsimp only; rw [ite_eq_left Nat.pos_of_ne_zero]; simp
  rw [ite_eq_left hd]
  let a := Real.exp (-c / d)
  have ha : 0 < a := Real.exp_pos _
  have h1 : a < 1 := exp_fee_lt hd hc

  dsimp only
  have term (n : ℕ) :
      EReal.exp ((if q ≠ 0 → n < q then ↑(n*(-c)) else ⊥) / ↑d) =
      ENNReal.ofReal (if q ≠ 0 → n < q then a^n else 0) := by
    split
    · rw [← EReal.coe_div, EReal.exp_coe, mul_div_assoc, Real.exp_nat_mul]
    · rw [EReal.bot_div_of_pos_ne_top (by simp [hd]) (by simp)]; simp
  simp_rw [term]
  have hpos : 0 < 1-a := sub_pos.mpr h1
  by_cases hq : q = 0
  · subst q
    have h := hasSum_geometric_of_lt_one ha.le h1
    simp only [ne_eq, not_true_eq_false, false_implies, ↓reduceIte]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq,
      ENNReal.log_ofReal, ite_eq_right (by simpa using hpos), Real.log_inv, ← EReal.coe_mul]; rfl
  simp only [ne_eq, hq, not_false_eq_true, true_implies]
  rw [tsum_eq_sum (s := Finset.range q) (by simp; intro b hb; rw [ite_eq_right (not_lt_of_ge hb)])]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  swap
  · intro n _; split <;> positivity
  rw [Finset.sum_congr rfl (fun n hn => ite_eq_left (Finset.mem_range.mp hn)),
    geom_sum_eq h1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hqa : 0 < 1 - a^q := sub_pos.mpr (pow_lt_one₀ ha.le h1 hq)
  rw [ENNReal.log_ofReal, ite_eq_right (not_le.mpr (div_pos hqa hpos)), Real.log_div hqa.ne' hpos.ne',
    ← EReal.coe_mul, psi, ite_eq_right hq, segFee, segFee, ← mul_neg, mul_div_assoc, Real.exp_nat_mul]
  congr 1
  unfold a; ring

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K] (σ : Stage E K)

def dist (x : E) := σ.p.gap σ.τ 0 x
def toll (q : ℕ) (w : AffineEnd E) := psi q (σ.dist w.1) (-w.2 / σ.b)

theorem dist_nonneg (x : E) : 0 ≤ σ.dist x := σ.law.width_nonneg _

theorem dist_smul (r : ℝ) (x : E) : σ.dist (r • x) = |r| * σ.dist x := by
  simpa [dist] using σ.flat.smul r 0 x

theorem toll_nonneg (q) {w : AffineEnd E} (hw : w.2 < 0) : 0 ≤ σ.toll q w :=
  psi_nonneg _ (σ.dist_nonneg _) (div_pos (by linarith) σ.pos)

theorem toll_smul (q) {r : ℝ} (hr : 0 ≤ r) (w) :
    σ.toll q (r • w) = r * σ.toll q w := by
  simp only [toll, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, σ.dist_smul,
    abs_of_nonneg hr, ← mul_neg, mul_div_assoc]
  exact psi_mul hr _ _ _

open Classical in
private def line (b : ℝ) (z : E) (w : AffineEnd E) : SFormat E ℕ :=
  .diag {z, z+w.1} (by simp) fun n => n * (w.2 / b)

private def one (K : Type) [Field K] (q n : ℕ) : K :=
  if q ≠ 0 → n < q then 1 else 0

private theorem diag (q) (z : E) {w : AffineEnd E} (hw : w.2 < 0) :
    σ.p.cost (.mk (line σ.b z w) (one K q)) = ↑(σ.toll q w) := by
  classical
  have width : σ.p.width σ.τ {z, z+w.1} = σ.dist w.1 := by
    simpa [Price.gap, Stage.dist] using σ.flat.add z 0 w.1
  rw [σ.sheet.cost_mk, line, σ.sheet.diag, σ.na, add_zero, width, toll,
    ← geom _ (σ.dist_nonneg _) (div_pos (neg_pos.mpr hw) σ.pos)]
  congr 1
  ext n
  simp only [one, neg_div, neg_neg]
  split <;> simp


end Stage

namespace Roots
open MvPolynomial Panel Stage

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K] {ι} [Fintype ι]
    (R : Roots E ι) (σ : Stage E K)

set_option backward.isDefEq.respectTransparency.types false in
theorem coords_price (w : ι → AffineEnd E) (hw : ∀ i, (w i).2 < 0) :
    R.price σ (coords (fun i => R.o i + w i)) = ↑(∑ i, σ.toll R.q (w i)) := by
  classical
  let P := coords (fun i => R.o i + w i)
  let line' i := line σ.b (R.o i).1 (w i)
  have h : σ.p.cost (∏ i, Sheet.mk (line' i) (one K R.q)) =
      ↑(∑ i, σ.toll R.q (w i)) := by
    rw [σ.sheet.finset_prod]
    simp [line', diag σ R.q _ (hw _)]
    generalize (Finset.univ : Finset ι) = t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih]
  change R.price σ P = _
  have entry (m : ι → ℕ) :
      P.entry X m = monomial (fin m) (1 : K) :=
    calc
      _ = mon X m := Finset.prod_congr rfl fun i _ => congrArg (· ^ _) (dot_coord _ _)
      _ = _ := mon_X _
  symm
  rw [← h, Sheet.prod_mk, σ.sheet.cost_mk, price, bill, base_apply, lower, sheet_eq,
    Sheet.zipWith_mk, σ.sheet.cost_mk]
  refine σ.sheet.pad (fun m => (m, m)) ⟨?_, ?_, ?_⟩ ?_
  · intro x m n
    simp [line', line, P, coords, Roots.fmt, Panel.fmt, or_imp, forall_and]
  · intro m
    simp [entry, extract_apply, coeff_monomial, one, Finset.prod_boole, allowed]
    congr 1; exact propext forall_comm
  · rintro ⟨m, n⟩ h
    have : (n : ι → ℕ) ≠ m := by rintro rfl; exact h ⟨_, rfl⟩
    simp [entry, extract_apply, coeff_monomial]
    exact fun _ => this
  · intro i _
    simp [line', line, P, coords, Roots.fmt, Panel.fmt, finsum_eq_sum_of_fintype, add_div, mul_add,
      Finset.sum_add_distrib, neg_add_eq_sub]

end Roots
end OAI.NumberTheory.Langlands.Bose
