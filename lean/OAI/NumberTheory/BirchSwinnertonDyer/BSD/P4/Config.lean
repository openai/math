module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P3.Stars MeasureTheory

private theorem integral_plane (s w a b : ℝ) :
    (∫ x in a..b, s * (1 + w * Real.exp (-x))) =
      s * (b - a + w * (Real.exp (-a) - Real.exp (-b))) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => s * (x - w * Real.exp (-x)))]
  · ring
  · intro x _
    simpa using ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).neg).exp.const_mul w)).const_mul s
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

namespace Rope.Config
variable (P : Config)

theorem window_mass_le (k : ℕ) :
    (P.window k).mass ≤ P.scale * (P.T + 0.2 + width k * (10/9)) := by
  have hab : (-0.1:ℝ) ≤ P.T + 0.1 := by linarith [P.pos]
  calc
    _ = ∫ x in -0.1..P.T+0.1, P.window k x := by
      rw [intervalIntegral.integral_of_le hab]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
      intro x hx
      refine le_antisymm (not_lt.mp fun h => hx ?_) ((P.window k).nonneg x)
      exact Set.Ioo_subset_Ioc_self ((P.window_pos k x).mp h)
    _ ≤ ∫ x in -0.1..P.T+0.1, P.scale * (1 + width k * Real.exp (-x)) :=
      intervalIntegral.integral_mono_on hab ((P.window k).continuous.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => P.window_le k x
    _ ≤ _ := by
      rw [integral_plane, neg_neg]
      apply mul_le_mul_of_nonneg_left _ P.scale_pos.le
      refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left ?_ (width_pos k).le)
      apply (sub_le_self _ (Real.exp_pos _).le).trans
      exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem window_zero_mass_le :
    (P.window 0).mass ≤ P.scale * (P.T + 12) :=
  (P.window_mass_le 0).trans <| mul_le_mul_of_nonneg_left
    (by norm_num [width]; linarith) P.scale_pos.le

theorem window_mass_ge (k : ℕ) :
    P.scale * P.T ≤ (P.window k).mass := by
  rw [mul_comm, ← sub_zero P.T]
  apply Window.area_le_mass _ P.pos.le
  intro x hx
  rw [P.window_eq k ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  exact P.scale_le_plane ..

end Rope.Config

namespace trimConfig

private theorem pos {x σ : ℝ} (hs : 0 < σ) (hx : 10 ≤ x) :
    0 < σ * (1 - 2 * Real.exp (-x)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  have : 2 / Real.exp x < 1 := (div_lt_one (Real.exp_pos x)).mpr
    (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp x))
  exact mul_pos hs (by linarith)

private theorem range {T x : ℝ}
    (hx : 0 < Window.plateau 11 (T-21) 1 x) :
    x ∈ Set.Ioo 10 (T-20) := by
  rw [Window.plateau_pos zero_lt_one] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end trimConfig

open trimConfig in
/-- Configuration of horizon T, with profile heights scaled by σ. -/
def trimConfig (T σ : ℝ) (large : 120 ≤ T) (hs : 0 < σ) : Rope.Config where
  T := T
  large := large
  scale := σ
  scale_pos := hs
  F := {
    toFun := fun x => σ * (1 - 2 * Real.exp (-x)) * Window.plateau 11 (T-21) 1 x
    smooth' := ContDiff.mul (by fun_prop) (Window.plateau _ _ _).smooth
    compact' := (Window.plateau _ _ _).compact.mul_left
    nonneg' := fun x => by
      rcases ((Window.plateau 11 (T-21) 1).nonneg x).eq_or_lt with h|h
      · rw [← h, mul_zero]
      · exact (mul_pos (pos hs (range h).1.le) h).le }
  lo := 10
  min_le := le_rfl
  le_max := by linarith
  F_spec x h := by
    change 0 < _ * Window.plateau 11 (T-21) 1 x at h
    have hr := range (lt_of_le_of_ne ((Window.plateau _ _ _).nonneg x)
      (Ne.symm (right_ne_zero_of_mul h.ne')))
    exact ⟨Set.Ioo_subset_Icc_self hr, mul_le_of_le_one_right (pos hs hr.1.le).le
      (Window.plateau_le_one ..)⟩

namespace trimConfig

variable {T σ : ℝ} (hT : 120 ≤ T) (hs : 0 < σ)

theorem F_apply (x : ℝ) :
    (trimConfig T σ hT hs).F x =
      σ * (1 - 2 * Real.exp (-x)) * Window.plateau 11 (T-21) 1 x := rfl

theorem F_pos (x : ℝ) :
    0 < (trimConfig T σ hT hs).F x ↔ x ∈ Set.Ioo 10 (T-20) := by
  rw [F_apply]
  constructor
  · intro h
    exact range (lt_of_le_of_ne ((Window.plateau _ _ _).nonneg x)
      (Ne.symm (right_ne_zero_of_mul h.ne')))
  · intro hx
    refine mul_pos (pos hs hx.1.le) ?_
    rw [Window.plateau_pos zero_lt_one]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem F_mass_ge :
    σ * (T - 32 - 2 * Real.exp (-11)) ≤ (trimConfig T σ hT hs).F.mass := by
  have h : 11 ≤ T-21 := by linarith
  let F := (trimConfig T σ hT hs).F
  calc
    _ ≤ ∫ x in 11..T-21, σ * (1 + -2 * Real.exp (-x)) := by
      rw [integral_plane]
      apply mul_le_mul_of_nonneg_left _ hs.le
      linarith [Real.exp_pos (-(T-21))]
    _ ≤ ∫ x in 11..T-21, F x :=
      intervalIntegral.integral_mono_on h
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (F.continuous.intervalIntegrable _ _)
        (fun x hx => by
          dsimp only [F]
          rw [F_apply, Window.plateau_one zero_lt_one hx]
          exact le_of_eq (by ring))
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le h]
      exact setIntegral_le_integral F.integrable (Filter.Eventually.of_forall F.nonneg)

end trimConfig

def P₀ : Rope.Config := trimConfig T₀ (1/2) (by linarith [T₀_large]) (by norm_num)

namespace P₀

@[simp] theorem T_eq : P₀.T = T₀ := rfl

@[simp] theorem scale_eq : P₀.scale = 1/2 := rfl

@[simp] theorem lo_eq : P₀.lo = 10 := rfl

theorem F_apply (x : ℝ) :
    P₀.F x = 1/2 * (1 - 2 * Real.exp (-x)) * Window.plateau 11 (T₀-21) 1 x := rfl

theorem F_pos (x : ℝ) : 0 < P₀.F x ↔ x ∈ Set.Ioo 10 (T₀-20) :=
  trimConfig.F_pos _ _ x

theorem F_mass_ge :
    (T₀ - 32) / 2 - Real.exp (-11) ≤ P₀.F.mass := by
  apply le_trans _ (trimConfig.F_mass_ge ..)
  exact le_of_eq (by ring)

theorem lt_mass : b₀ < P₀.F.mass := by
  unfold b₀
  refine lt_of_lt_of_le ?_ F_mass_ge
  have : Real.exp (-11) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Endpoint geometric ratio in the rank formula. -/
def ratio : ℝ := (P₀.window 0).mass / b₀ - 1

theorem ratio_pos : 0 < ratio :=
  sub_pos.mpr <| (one_lt_div b₀_pos).mpr
    (lt_mass.trans_le (Window.mass_mono (P₀.F_window 0)))

theorem ratio_le : ratio ≤ 110 / b₀ := by
  unfold ratio
  rw [sub_le_iff_le_add, div_le_iff₀ b₀_pos, add_mul, div_mul_cancel₀ _ b₀_pos.ne']
  refine P₀.window_zero_mass_le.trans ?_
  rw [scale_eq, T_eq, b₀]
  linarith

theorem ratio_lt : ratio < 1 :=
  ratio_le.trans_lt ((div_lt_one b₀_pos).mpr (by linarith [b₀_large]))

end P₀

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
