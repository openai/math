module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Operators
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Paths
public import OAI.Probability.Langlands.WeightedSep.API

/-!
# Parameters and assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed

open Probability.Langlands

open Real Filter Combinatorics.Langlands.Crossing Separation

/-- Work at crossing length `L=3b√log D`. Then the catalyst exponent
is at most `2L²`, and at zero shift the dimensions have bounded ratio. -/
private theorem sizes (cross : TwoOrders.{0,0}) (δ : ℝ) (hd : 0 < δ) :
    ∃ b > 0, ∀ᶠ D : ℕ in atTop, ∃ m n : ℕ, 0 < m ∧
      log ((m : ℝ) + n) ≤ δ * log D ∧
      (m : ℝ) + n ≤ m * exp 4 ∧
      ∀ (J : Type) [DecidableEq J] [Fintype J],
        (Fintype.card J : ℝ) ≤ 2 * exp (2 * (b * √(log D))) →
        Nonempty (Factors ℚ J m n n) := by
  let b := √δ / 8
  have bp : 0 < b := by unfold b; positivity
  refine ⟨b,bp, ?_⟩
  let L (D : ℕ) := 3 * b * √(log D)
  have t : Tendsto L atTop atTop :=
    ((tendsto_sqrt_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
      ).const_mul_atTop (show 0 < 3 * b by positivity)
  obtain ⟨M,lim,h⟩ := cross 1 2 0 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
  filter_upwards [((t.prodMk tendsto_const_nhds).eventually h),
    t.eventually (lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))),
    t.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1] with D h hM hL hD
  norm_num only [zero_mul, sub_zero, add_zero, one_mul, true_implies] at h
  obtain ⟨hm,n,k,hn,_,eqn,hlo,hhi,ff⟩ := h
  subst k
  let m := M (L D)
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have ratio : (m:ℝ) + n ≤ m * exp 4 := by
    have r := exp_le_exp.mpr hlo.2
    change exp (log n) ≤ exp (log m + 3) at r
    rw [exp_log np, exp_add, exp_log mp] at r
    have u : 1 + exp 3 ≤ exp 4 := by
      rw [show (4:ℝ)=3+1 by norm_num, exp_add]
      nlinarith only [add_one_le_exp 1, add_one_le_exp 3]
    linarith [mul_le_mul_of_nonneg_left u mp.le]
  refine ⟨m,n,hm, ?_,ratio, ?_⟩
  · apply le_trans (log_le_log (by positivity) ratio)
    rw [log_mul mp.ne' (by positivity), log_exp]
    have el : 64 * L D ^ 2 = 9 * (δ * log D) := by
      dsimp [L,b]
      have lp := log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)
      rw [mul_pow, mul_pow, div_pow, sq_sqrt hd.le, sq_sqrt lp]
      ring
    have mm : log m < 2 * L D ^ 2 := (div_lt_iff₀ (by nlinarith only [hL])).mp hM
    nlinarith only [el, mm, hL]
  · intro J _ _ hc
    apply ff
    refine hc.trans (le_trans (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) (exp_pos _).le) ?_)
    rw [← exp_add, exp_le_exp]
    dsimp [L] at hL ⊢
    linarith

private theorem loss_bound {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {I H M : Type} [Fintype I] [Fintype H] [Fintype M] [Nonempty I] [Nonempty H]
    (ratio : Fintype.card H ≤ Fintype.card M * exp 4)
    {E : C} (pos : 0 < len C E)
    {S T : Sb (copies (H × I) E)} (h : nrdist S T ≤ 1/(20 * exp 4)) :
    2 * dist S T ≤ len C (copies (M × I) E) / 10 := by
  rw [nrdist, Sb.rk_top, len_copies, Fintype.card_prod, Nat.cast_mul,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [len_copies, Fintype.card_prod, Nat.cast_mul, dist_eq_rdist]
  have pp : 0 < Fintype.card I * len C E := by positivity
  apply le_of_mul_le_mul_left _ (exp_pos 4)
  linarith only [mul_le_mul_of_nonneg_right ratio pp.le, h]

theorem assembly {P : ClassPred} (cross : TwoOrders.{0,0}) (prim : WeightedSep.Primitive P) :
    UniformSeed P := by
  classical
  obtain ⟨δ,hd,d⟩ := prim (1/(20 * exp 4)) (by positivity)
  obtain ⟨b,pb,q⟩ := sizes cross δ hd
  refine ⟨b,pb, ?_⟩
  filter_upwards [d, q, eventually_gt_atTop 0] with D pr sz hD
  intro k _ hk C _ _ _ _ hc I _ hI Γ _ c hs w
  obtain ⟨m,n,hm,lh,ratio,fact⟩ := sz
  let := Fintype.ofFinite I
  have : Nonempty I := (Nat.card_pos_iff.mp (hI.symm ▸ hD)).1
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let r := (k+1)/2
  have hr : (r : ℝ) ≤ b * √(log D) := le_trans (by exact_mod_cast (show r ≤ k by omega)) hk
  obtain ⟨f⟩ := fact (ball hs w r) (by
    rw [Fintype.card_coe]
    refine (ball_card hs w r).trans ?_
    gcongr)
  obtain ⟨g, bridge⟩ := exists_bridge f Subtype.val
  obtain ⟨E,pe,U,ex,disp⟩ := pr C hc I _ hI
    (by simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Nat.cast_add] using lh) g
  obtain ⟨L,V,hl,hv,small,moves⟩ := interval U bridge
  have ex' : 0.4 * len C (copies (I × I) E) ≤ exch U := by
    have nrm : 0.4 ≤ exch U / rk (⊤ : Sb (copies (I × I) E)) := ex
    rwa [Sb.rk_top, le_div_iff₀ (by rw [len_copies]; positivity)] at nrm
  have motion R := ample_of_interval U ex' hl hv
    (small.trans (loss_bound (by simpa using ratio) pe disp)) (R := R)
  exact paths hs w (by rw [len_copies]; positivity)
    motion k r rfl (fun z hz => moves ⟨z,hz⟩)

universe u

theorem results_of (cross : TwoOrders.{0,0}) (w : WeightedSep.Results.{u}) : Results.{u} :=
  ⟨fun h => assembly cross (w.primitive h)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed
