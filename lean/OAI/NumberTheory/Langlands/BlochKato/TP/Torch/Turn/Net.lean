module

import Mathlib.Algebra.MvPolynomial.Funext

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Spear

/-!
# A rectangular-grid order bound via divided differences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} [Fintype μ] {x y : μ → K} {w : μ → ℝ} {a : ℝ} {f : Poly μ} {i : μ}

lemma High.of_free (h : High x w a f) (hf : width f i = 0)
    (hy : ∀ j, j ≠ i → y j = x j) : High y w a f := by
  have e : patch x {i} f = f := patch_eq_of_free _ (by simpa)
  rw [← e]
  exact h.patch_out (by simpa)

lemma High.eval (h : High x w a f) (ha : 0 < a) : MvPolynomial.eval x f = 0 := by
  rw [← focus_constant]
  by_contra hn
  have := h _ (mem_support_iff.mpr hn)
  simp [moment] at this
  exact ha.not_ge this

lemma deep_bar_other {b : K} (hb : x i ≠ b) (hw : 0 ≤ w) :
    deep x w (bar i b) = 0 := by
  apply le_antisymm _ (deep_nonneg hw)
  by_contra! h
  exact hb (sub_eq_zero.mp (by simpa [bar] using high_deep.eval h))

omit [Fintype μ] in
lemma width_sub (f g : Poly μ) : width (f-g) ≤ width f ⊔ width g := by
  simpa [width_neg,sub_eq_add_neg] using width_add_le f (-g)

variable {s : Finset K}

/-- Along a coordinate line a uniform order lower bound is given
by the mean order on a grid, minus (coordinate degree times weight)
divided by grid size. Pick the highest-order point, specialize there,
subtract and divide by the linear bar. The mean order loss is balanced
by the degree drop. -/
lemma high_line [DecidableEq μ] (hs : s.Nonempty) (hw : 0 ≤ w)
    (l : K → ℝ) (hcost : s.card * a + width f i * w i ≤ ∑ b ∈ s, l b)
    (h : ∀ b ∈ s, High (Function.update x i b) w (l b) f) :
    High x w a f := by
  classical
  induction hd : f.degreeOf i using Nat.strong_induction_on generalizing f l with
  | h d ih =>
    obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image s l hs
    have hac : a ≤ l c := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.card by exact_mod_cast hs.card_pos)
      calc
        _ ≤ ∑ b ∈ s, l b := (le_add_of_nonneg_right
            (mul_nonneg (width_nonneg _ _) (hw i))).trans hcost
        _ ≤ ∑ _b ∈ s, l c := Finset.sum_le_sum hmax
        _ = _ := by simp
    let p := patch (Function.update x i c) {i} f
    have px : High x w (l c) p :=
      (h c hc).patch_out (by simp; intro j hj; rw [Function.update_of_ne hj])
    obtain ⟨g,hg⟩ : bar i c ∣ f-p := by
      dsimp [p]; rw [patch_one,Function.update_self]
      exact dvd_sub_plug ..
    suffices High x w a g by
      rw [sub_eq_iff_eq_add.mp hg]
      exact (this.of_dvd hw (dvd_mul_left ..)).add (px.mono hac)
    by_cases gn : g = 0
    · rw [gn]; exact .zero
    have wd : 1 + width g i ≤ width f i := by
      rw [← width_bar_one i c,← width_mul (bar_ne i c) gn,← hg]
      exact (width_sub _ _ i).trans (sup_le le_rfl (patch_width ..))
    have lt : g.degreeOf i < d := by
      rw [← hd]
      have : width g i < width f i := by linarith
      unfold width at this
      exact_mod_cast this
    refine ih _ lt (fun b => l b - if b = c then w i else 0) ?_ ?_ rfl
    · rw [Finset.sum_sub_distrib,Finset.sum_ite_eq' s,ite_eq_left hc]
      have := mul_le_mul_of_nonneg_right wd (show 0 ≤ w i from hw i)
      linarith
    · intro b hb
      have pb : High (Function.update x i b) w (l c) p :=
        (h c hc).patch_out (by simp; intro j hj; simp [hj])
      have hsub := (h b hb).sub (pb.mono (hmax b hb))
      rw [hg] at hsub
      apply peel (bar_ne i c) hsub
      split
      · subst b
        have e : deep (Function.update x i c) w (bar i c) = w i := by
          simpa using deep_bar (Function.update x i c) w i
        rw [e,add_sub_cancel]
      · rw [deep_bar_other (by simpa) hw,sub_zero,zero_add]

lemma high_spread (hs : s.Nonempty) (hw : 0 ≤ w)
    (h : ∀ x : μ → K, (∀ i, x i ∈ s) → High x w a f)
    (t : Finset μ) (hx : ∀ i ∉ t, x i ∈ s) :
    High x w (a - (∑ i ∈ t, width f i * w i) / s.card) f := by
  classical
  induction t using Finset.induction_on generalizing x with
  | empty =>
    simpa using h x (by simpa using hx)
  | @insert i t hi ih =>
    refine high_line (i:=i) hs hw (fun _ => a - (∑ j ∈ t, width f j * w j) / s.card)
      ?_ (fun b hb => ih (fun j hj => ?_))
    · have pos : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
      rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_insert hi]
      apply le_of_eq; field_simp; ring
    · by_cases hji : j = i
      · subst j; simpa
      · rw [Function.update_of_ne hji]
        exact hx j (by simp [hji,hj])

theorem net_bound (hs : s.Nonempty) (hw : 0 ≤ w)
    (h : ∀ x : μ → K, (∀ i, x i ∈ s) → High x w a f) (hf : f ≠ 0) :
    a * s.card ≤ ∑ i, width f i * w i := by
  by_contra! hlt
  apply hf
  apply MvPolynomial.funext
  intro x; rw [map_zero]
  exact (high_spread hs hw h Finset.univ (by simp)).eval
    (sub_pos.mpr ((div_lt_iff₀ (by exact_mod_cast hs.card_pos)).mpr hlt))

/-- Use a grid large enough for all slope bounds. -/
theorem net_block (hs : s.Nonempty) (hw : 0 ≤ w)
    {N η B : ℝ} (hN : 0 < N) (hb : ∀ i, width f i ≤ N * B)
    (cost : (∑ i, B * w i) < η * s.card)
    (h : ∀ x : μ → K, (∀ i, x i ∈ s) → High x w (N * η) f) :
    f = 0 := by
  by_contra hf
  apply (mul_lt_mul_of_pos_left cost hN).not_ge
  rw [← mul_assoc]
  refine (net_bound hs hw h hf).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb i) (hw i)

lemma low_sequence : ∃ z : ℕ → K, Function.Injective z ∧ ∀ i, Low (z i) := by
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (2:K) (Nat.succ_pos i)
  have mag (σ : Emb) (i) : ‖σ (z i)‖ ^ i.succ = 2 := by
    rw [← norm_pow,← map_pow,hz,map_ofNat]; norm_num
  refine ⟨z,?_,fun i => ⟨?_,fun σ => ?_⟩⟩
  · obtain ⟨σ⟩ := MPoly.emb_nonempty
    intro i j e
    have big : 1 < ‖σ (z i)‖ := by
      by_contra! small
      have := pow_le_pow_left₀ (norm_nonneg _) small i.succ
      rw [mag,one_pow] at this
      norm_num at this
    exact Nat.succ.inj ((pow_right_strictMono₀ big).injective (by rw [mag,e,mag]))
  · apply IsIntegral.of_pow (Nat.succ_pos i)
    rw [hz, ← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (Nat.succ_ne_zero i)).mp
    rw [mag]
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.succ_pos i)

lemma low_grid (cost : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ s : Finset K, s.Nonempty ∧ cost < η * s.card ∧ ∀ b ∈ s, Low b := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (cost / η))
  have np : 0 < n := by exact_mod_cast (le_max_left ..).trans_lt hn
  obtain ⟨z,hz,lz⟩ := low_sequence
  refine ⟨(Finset.range n).image z, ⟨z 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr np)⟩,
    ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hz,Finset.card_range]
    exact (div_lt_iff₀' hη).mp ((le_max_right ..).trans_lt hn)
  · intro b hb; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb; exact lz _

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
