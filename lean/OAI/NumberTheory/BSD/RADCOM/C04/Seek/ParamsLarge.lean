module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ParamsBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.HeckeWeil.Money

/-!
# Parameter bounds for large indices

All the bounds here are finite-component inequalities. For fixed scale indices,
the hypotheses hold for all sufficiently large n.
-/

@[expose] public section
noncomputable section
open Real Filter

namespace OAI.NumberTheory.BSD.RADCOM.Find

structure Large (g n : ℕ) : Prop where
  huge : exp 1e100 ≤ n
  g_le : (g : ℝ) ≤ log n
  fac : ((g + 2).factorial : ℝ) ≤ log n

structure LargeJ {g : ℕ} (n : ℕ) (j : Axis g → ℕ) : Prop extends Large g n where
  scale (i : Axis g) : (j i : ℝ) ≤ log n

lemma eventually_large (g : ℕ) : ∀ᶠ n in atTop, Large g n := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1e100)),
    h.eventually (eventually_ge_atTop (g:ℝ)),
    h.eventually (eventually_ge_atTop ((g+2).factorial:ℝ))]
    with n h1 h2 h3 using ⟨h1,h2,h3⟩

variable {g n : ℕ} {j : Axis g → ℕ}

lemma eventually_largeJ (j : Axis g → ℕ) : ∀ᶠ n in atTop, LargeJ n j := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, (j i : ℝ) ≤ log n :=
    eventually_all.mpr fun _ => (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      |>.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_large g,h] with n a b using ⟨a,b⟩

namespace Large
variable (h : Large g n)
include h

lemma three : 3 ≤ n := by money only [h.huge]

lemma pos : 0 < n := Nat.lt_of_lt_of_le (by decide) h.three

lemma N_lo : exp n ≤ N n := by unfold N; money only [h.huge]

lemma N_huge : exp 1e100 ≤ N n := by money only [h.huge, h.N_lo]

lemma T_lo : N n ^ 100 ≤ T g n := by unfold T; money only [h.N_huge]

lemma T_huge : exp 1e100 ≤ T g n := by money only [h.N_huge, h.T_lo]

lemma T_hi : T g n ≤ exp ((n : ℝ) ^ (1.01 : ℝ)) := by
  unfold T N
  money only [h.huge, h.g_le]

lemma scale_lo (u : ℕ) : (n : ℝ)^4 ≤ scaleOne n u := by
  unfold scaleOne
  money only [h.huge]

lemma scale_hi {u : ℕ} (hu : (u : ℝ) ≤ log n) :
    scaleOne n u ≤ N n ^ (0.00001 / ((g:ℝ)+1)) := by
  unfold scaleOne
  money only [hu, h.g_le, h.huge, h.N_lo]

lemma scale_hi' {u : ℕ} (hu : (u : ℝ) ≤ log n) :
    scaleOne n u ≤ N n ^ (0.00001 : ℝ) := by
  money only [h.scale_hi hu, h.N_huge]

lemma vOne_lo (i : Axis g) (u : ℕ) :
    (N n ^ 4)⁻¹ ≤ vOne n i u := by
  unfold vOne
  split <;> money only [h.scale_lo u, h.huge, h.N_huge]

lemma vOne_hi (i : Axis g) {u : ℕ} (hu : (u : ℝ) ≤ log n) :
    vOne n i u ≤ N n ^ (-0.999 : ℝ) := by
  unfold vOne
  split <;> money only [h.scale_hi' hu, h.N_huge, scaleOne_pos h.pos u]

lemma grids_hi : (grids g n : ℝ) ≤ T g n ^ 3 := by
  rw [cast_grids]
  money only [h.T_lo, h.N_lo, h.huge]

lemma cnt_hi (i : Axis g) : (cnt g n i : ℝ) ≤ T g n ^ 3 := by
  cases i using Fin.cases
  · rw [cast_cnt_zero]; money only [h.T_lo, h.N_huge]
  · rw [cast_cnt_succ]; money only [h.T_lo, h.N_huge]

end Large

namespace LargeJ
variable (h : LargeJ n j)
include h

lemma v_lo (i : Axis g) : (N n ^ 4)⁻¹ ≤ v n j i :=
  h.toLarge.vOne_lo i _

lemma v_hi (i : Axis g) : v n j i ≤ N n ^ (-0.999 : ℝ) :=
  h.toLarge.vOne_hi i (h.scale i)

lemma v_le_one (i : Axis g) : v n j i ≤ 1 := by
  money only [h.v_hi i, h.N_huge]

lemma K_lo (i : Axis g) : T g n ^ 2 ≤ K n j i := by
  unfold K
  money only [h.v_le_one i, v_pos h.pos j i]

lemma K_hi (i : Axis g) : K n j i ≤ T g n ^ 3 := by
  unfold K
  money only [h.v_lo i, h.g_le, h.T_lo, h.N_lo, h.huge]

lemma ratio_lo (i : Axis g) :
    (n : ℝ)^3 ≤ cnt g n i / K n j i := by
  cases i using Fin.cases with
  | zero =>
    rw [cast_cnt_zero, K, v_zero]
    money only [h.scale_lo (j 0), h.g_le, h.huge, N_pos n, T_pos g n]
  | succ i =>
    rw [cast_cnt_succ, K, v_succ]
    money only [h.scale_lo (j i.succ), h.g_le, h.huge, N_pos n, T_pos g n]

lemma ratio_hi (i : Axis g) :
    cnt g n i / K n j i ≤ N n ^ (0.0001 / ((g:ℝ)+1)) := by
  cases i using Fin.cases with
  | zero =>
    rw [cast_cnt_zero, K, v_zero]
    money only [h.scale_hi (h.scale 0), scaleOne_pos h.pos (j 0), h.N_huge, T_pos g n]
  | succ i =>
    rw [cast_cnt_succ, K, v_succ]
    money only [h.scale_hi (h.scale i.succ), scaleOne_pos h.pos (j i.succ), h.N_huge, T_pos g n]

lemma ratio_prod_hi (S : Finset (Axis g)) :
    (∏ i ∈ S, cnt g n i / K n j i) ≤ N n ^ (0.0001 : ℝ) := by
  have hS := S.card_le_univ
  rw [show Fintype.card (Axis g) = g+1 from Fintype.card_fin _] at hS
  refine le_trans (Finset.prod_le_prod₀
    (fun i _ => div_nonneg (by positivity) (K_pos h.pos j i).le)
    (fun i _ => h.ratio_hi i)) ?_
  rw [Finset.prod_const]
  rw [← Real.rpow_mul_natCast (N_pos n).le]
  apply Real.rpow_le_rpow_of_exponent_le (by money only [h.N_huge])
  money only [hS]

lemma ell_bounds {W d : ℝ} (hW : W ∈ Set.Icc 1 (n:ℝ)) (hd : d ∈ Set.Icc 1 (n:ℝ)) :
    ell W d n j ∈ Set.Icc ((N n ^ 2)⁻¹) (N n ^ (-1.999 : ℝ)) := by
  unfold ell ellOne
  constructor
  · money only [hW, hd, h.scale_lo (j 0), h.huge, h.N_lo]
  · money only [hW, hd, h.scale_hi' (h.scale 0), h.huge, h.N_lo]

lemma mass_lo : T g n ^ (-0.1 : ℝ) ≤ mass n j := by
  unfold mass
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h.v_lo i)) (by positivity))
  rw [Finset.prod_const, Finset.card_univ,
    show Fintype.card (Axis g) = g+1 from Fintype.card_fin _]
  unfold T
  money only [h.fac, h.huge, h.N_lo, Nat.factorial_pos (g+2)]

lemma mass_hi : mass n j ≤ 1 := by
  unfold mass
  refine le_trans (div_le_div_of_nonneg_right
    (Finset.prod_le_prod₀ (fun i _ => (v_pos h.pos j i).le) (fun i _ => h.v_le_one i))
    (by positivity)) ?_
  rw [Finset.prod_const_one]
  money only [Nat.factorial_pos (g+2)]

lemma sd_lo : T g n ^ (-0.1 : ℝ) ≤ sd n j := by
  unfold sd
  money only [h.mass_lo, h.g_le, h.huge, h.N_lo, h.T_lo]

lemma sd_hi : sd n j ≤ 1 := by
  unfold sd
  money only [h.mass_hi]

lemma lam_lo : T g n ^ (0.9 : ℝ) ≤ lam n j := by
  unfold lam
  money only [h.mass_lo, h.sd_hi, sd_pos h.pos j, T_pos g n]

end LargeJ
end OAI.NumberTheory.BSD.RADCOM.Find
