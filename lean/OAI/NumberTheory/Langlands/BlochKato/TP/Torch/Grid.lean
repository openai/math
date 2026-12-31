module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Tests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The literal exponent grid and its normalized volume
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly Stage
open MvPolynomial (C X mem_support_iff)

variable {μ : Type} {u : Ultrafilter ℕ}

def breadth (l h : μ → ℝ) : ℝ := ∏ᶠ i, max (h i - max (l i) 0) 0

lemma fac_pos (n : ℕ) : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos

lemma fac_grows : Tendsto (fun n : ℕ => (n.factorial : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.cast_le.mpr n.self_le_factorial) tendsto_natCast_atTop_atTop

def lip (n : ℕ) (x : ℝ) := ⌈(n.factorial : ℝ) * x⌉₊

lemma lip_limit (x : ℝ) :
    Tendsto (fun n => (lip n x : ℝ) / n.factorial) atTop (nhds (max x 0)) := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
    simpa only [lip, Function.comp_def, mul_comm x] using
      (tendsto_nat_ceil_mul_div_atTop h).comp fac_grows
  · rw [max_eq_right h]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [lip, Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (fac_pos n).le h),
      Nat.cast_zero, zero_div]

lemma lip_pair_limit (x y : ℝ) :
    Tendsto (fun n => ((lip n y - lip n x : ℕ) : ℝ) / n.factorial) atTop
      (nhds (max (y - max x 0) 0)) := by
  rcases le_total (max x 0) y with h|h
  · have t := (lip_limit y).sub (lip_limit x)
    rw [max_eq_left (sub_nonneg.mpr h)]
    rw [max_eq_left ((le_max_right _ _).trans h)] at t
    refine t.congr fun n => ?_
    have mono : lip n x ≤ lip n y :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h) (fac_pos _).le)
    rw [Nat.cast_sub mono, sub_div]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    refine tendsto_const_nhds.congr fun n => ?_
    have mono : lip n y ≤ lip n x := by
      rcases le_max_iff.mp h with e|e
      · exact Nat.ceil_mono (mul_le_mul_of_nonneg_left e (fac_pos _).le)
      · rw [lip, Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (fac_pos n).le e)]
        exact Nat.zero_le _
    rw [Nat.sub_eq_zero_of_le mono, Nat.cast_zero, zero_div]

variable [Finite μ] {l h : μ → ℝ}

lemma breadth_nonneg (l h : μ → ℝ) : 0 ≤ breadth l h := by
  let := Fintype.ofFinite μ
  rw [breadth, finprod_eq_prod_of_fintype]
  exact Finset.prod_nonneg fun _ _ => le_max_right ..

open Classical in
def grid (l h : μ → ℝ) (n : ℕ) : Finset (μ →₀ ℕ) :=
  letI := Fintype.ofFinite μ
  (Fintype.piFinset (fun i => Finset.Ico (lip n (l i)) (lip n (h i)))).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

lemma mem_grid {n : ℕ} {e} :
    e ∈ grid l h n ↔ ∀ i, ↑n.factorial * l i ≤ e i ∧ (e i : ℝ) < ↑n.factorial * h i := by
  classical
  let := Fintype.ofFinite μ
  simp only [grid, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_eq, exists_eq_right,
    Fintype.mem_piFinset, Finset.mem_Ico, lip, Nat.ceil_le, Nat.lt_ceil]
  rfl

lemma rectAt_iff_grid {n : ℕ} {f : Poly μ} :
    rectAt n l h f ↔ f.support ⊆ grid l h n :=
  ⟨fun hf e he => mem_grid.mpr (hf e he), fun hf _ he => mem_grid.mp (hf he)⟩

lemma grid_limit (l h : μ → ℝ) :
    Tendsto (fun n => ((grid l h n).card : ℝ) / (n.factorial : ℝ)^Nat.card μ)
      atTop (nhds (breadth l h)) := by
  classical
  let := Fintype.ofFinite μ
  rw [breadth, finprod_eq_prod_of_fintype]
  refine (tendsto_finsetProd Finset.univ (fun i _ => lip_pair_limit (l i) (h i))).congr fun n => ?_
  simp only [grid, Finset.card_map, Fintype.card_piFinset, Nat.card_Ico, Nat.cast_prod,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]


lemma grid_exp (l h : μ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((grid l h n).card : ℝ) ≤ Real.exp (n.factorial * ε) := by
  have te := (tendsto_exp_mul_div_rpow_atTop (Nat.card μ) ε hε).comp fac_grows
  obtain ⟨b, hb⟩ := exists_gt (breadth l h)
  filter_upwards [(grid_limit l h).eventually (gt_mem_nhds hb),
    te.eventually (eventually_ge_atTop b)] with n hn he
  simp only [Function.comp_apply, Real.rpow_natCast, mul_comm ε] at he
  exact (div_le_div_iff_of_pos_right (pow_pos (fac_pos _) _)).mp (hn.le.trans he)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
