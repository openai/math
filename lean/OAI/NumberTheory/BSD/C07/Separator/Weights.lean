module

public import OAI.NumberTheory.BSD.C07.Separator.Signal
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Weighting trial rates to extract the signal

If correcting by rotations on both sides depending measurably on the
coset, we replace the covector v by its pullback.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Separator
open Trial
open scoped Quaternion RealInnerProductSpace

/-- Weight applied to a signed rate. -/
def weight (s : Sig) (v : ℍ) : ℝ := (1 + sign s.2 * ⟪v, qb s.1⟫) / 8

@[fun_prop] lemma continuous_weight (s : Sig) : Continuous (weight s) := by
  unfold weight; fun_prop

lemma dot_range {v w : ℍ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ = 1) : |⟪v, w⟫| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans (by rw [hw, mul_one]; exact hv)

lemma weight_range (s : Sig) {v : ℍ} (hv : ‖v‖ ≤ 1) : weight s v ∈ Set.Icc (0 : ℝ) 1 := by
  have h := dot_range hv (qb.norm_eq_one s.1)
  have hs : |sign s.2| = 1 := by cases s.2 <;> simp
  have : |sign s.2 * ⟪v, qb s.1⟫| ≤ 1 := by simpa only [abs_mul, hs, one_mul]
  exact ⟨by cash only [this] unfold [weight], by cash only [this] unfold [weight]⟩

lemma signal_formula (d : Dial) (e t u x : ℝ) :
    signal d e t u x =
      d.A e t u + (d.b * Real.sqrt (Real.exp t) * d.D e t u / 2) * x := by
  unfold signal coeff zeta alpha Dial.A Dial.b Dial.D
  rw [d.c_eq, d.a_eq]
  generalize max (e - d.ell * u) 0 = y
  have he : Real.exp t = (Real.sqrt (Real.exp t)) ^ 2 :=
    (Real.sq_sqrt (Real.exp_pos _).le).symm
  have hp := Real.sqrt_pos.mpr (Real.exp_pos t)
  generalize Real.sqrt (Real.exp t) = z at he hp ⊢
  rw [he]
  have := d.r_pos
  have := d.s_pos
  rw [show (δ : ℝ) = 1/100 by norm_num [δ]]
  field_simp
  ring

lemma sum_weight_rate (d : Dial) (e t u : ℝ) (v γ : ℍ) :
    ∑ s, weight s v * d.rate e s t u γ = signal d e t u ⟪v, γ⟫ := by
  let B := d.b * Real.sqrt (Real.exp t) * d.D e t u / 2
  rw [Fintype.sum_prod_type, signal_formula]
  have pair (i : Fin 4) :
      ∑ σ, weight (i, σ) v * d.rate e (i, σ) t u γ =
        d.A e t u / 4 + B * (⟪v, qb i⟫ * ⟪qb i, γ⟫) := by
    simp only [weight, Dial.rate, Fintype.sum_bool, sign_true, sign_false, B]; ring
  simp_rw [pair]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, qb.sum_inner_mul_inner]
  congr 1
  simp
  ring

/-- Every pair admits a strict margin, hence also on neighborhoods. -/
lemma margin {x y : ℍ} (hne : x ≠ y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ v : ℍ, ‖v‖ ≤ 1 ∧ ∃ m : ℝ, 10 ≤ m ∧
      100000000 < m * ⟪v, x⟫ ∧ m * ⟪v, y⟫ < -100000000 := by
  let v := (1/2 : ℝ) • (x - y)
  have hv : ‖v‖ ≤ 1 := by
    unfold v; rw [norm_smul]
    cash [norm_sub_le x y]
  have hxy : ⟪x, y⟫ < 1 := by
    cash [norm_sub_sq_real x y, norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
  have hvx : 0 < ⟪v, x⟫ := by
    unfold v
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    cash
  have hvy : ⟪v, y⟫ = -⟪v, x⟫ := by
    unfold v
    simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm x y, hx, hy]
    ring
  refine ⟨v, hv, 10 + 100000000 / ⟪v, x⟫, ?_, ?_, ?_⟩
  · cash only [hvx]
  · cash only [hvx]
  · rw [hvy]; cash only [hvx]

end OAI.NumberTheory.BSD.C07.Separator
