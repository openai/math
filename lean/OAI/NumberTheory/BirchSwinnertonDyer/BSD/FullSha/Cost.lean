module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Slot degree bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open P2 P2.H SharedCat _root_.CategoryTheory CategoryTheory Filter

variable {k : Knob} {s : Stage k} {K₀ K : Level} {h : K₀ ≤ K}
variable {A : Arith} [Shifts A]

namespace TapePrice

/-- A scalar readiness condition for the estimates here. -/
def Ready (s : Stage k) (T : Tape A) [T.Good] (K₀ : Level) : Prop :=
  20 + 2 * |T.rates (some K₀)| ≤ s.P ^ (0.05:ℝ)

lemma ready (k : Knob) (T : Tape A) [T.Good] (K₀ : Level) :
    ∀ᶠ s in k.life, Ready s T K₀ := by
  exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.05)).comp
    (k.tendsto_P)).eventually (eventually_ge_atTop _)

end TapePrice

namespace Cubby

variable (c : Cubby s h)

lemma w_div_t : c.w / c.t = 10 * s.P ^ (1.5:ℝ) := by
  rw [w, div_eq_iff c.pos.ne']
  ring

/-- First-order estimate with bandwidth explicitly. -/
lemma exp_β_le (s : Stage k) : Real.exp s.β ≤ 1 + 2*s.β := by
  have h0 := s.β_pos
  have h := s.β_le_half
  refine (Real.exp_bound_div_one_sub_of_interval h0.le (by linarith only [h])).trans
    ((div_le_iff₀ (by linarith only [h] : 0 < 1 - s.β)).mpr ?_)
  nlinarith only [mul_nonneg h0.le (sub_nonneg.mpr h)]

private lemma scalar₁ :
    Real.exp c.box.y * c.w ≤ c.w / c.t + 20 := by
  rw [exp_y, div_mul_eq_mul_div, mul_div_assoc]
  have hh : s.β * s.P ^ (1.5:ℝ) = 1 := by
    rw [Stage.β, ← Real.rpow_add s.P_pos]
    norm_num
  calc
    _ ≤ (1 + 2*s.β) * (c.w / c.t) :=
      mul_le_mul_of_nonneg_right (exp_β_le s) (div_nonneg c.w_pos.le c.pos.le)
    _ = c.w / c.t + 20 := by
      rw [w_div_t]
      linear_combination 20*hh

private lemma scalar₂ :
    Real.exp c.box.y * (c.box.h * s.β⁻¹) ≤ 2 * s.P ^ (0.5:ℝ) := by
  rw [exp_y,box_h]
  have he : s.β⁻¹ = s.P ^ (0.5:ℝ) * s.P := by
    rw [Stage.β, Real.rpow_neg s.P_pos.le, inv_inv,
      show (1.5:ℝ) = 0.5+1 by norm_num, Real.rpow_add s.P_pos, Real.rpow_one]
  rw [he]
  have := c.pos
  field_simp
  linarith only [exp_β_le s, s.β_le_half]

variable (T : Tape A) [T.Good]

/-- Tape rate cost (per mass). -/
private lemma rate_le (hs : TapePrice.Ready s T K₀) :
    Real.exp c.box.y * (c.w + |T.rates (some K₀)| * (c.box.h * s.β⁻¹)) ≤
      c.w / c.t + s.P ^ (0.55:ℝ) := by
  rw [mul_add, mul_left_comm (Real.exp _) (|_|)]
  generalize hx : T.rates (some K₀) = x
  unfold TapePrice.Ready at hs
  rw [hx] at hs
  refine (add_le_add c.scalar₁ (mul_le_mul_of_nonneg_left c.scalar₂ (abs_nonneg x))).trans ?_
  rw [add_assoc]
  gcongr
  calc
    20 + |x| * _ ≤ (20 + 2 * |x|) * s.P ^ (0.5:ℝ) := by
      linarith only [Real.one_le_rpow s.one_lt_P.le (by norm_num : (0:ℝ) ≤ 0.5)]
    _ ≤ s.P ^ (0.05:ℝ) * s.P ^ (0.5:ℝ) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← Real.rpow_add s.P_pos]; norm_num

variable (i : unitInterval)

lemma deg_sub_cutDeg_age :
    deg (c.S T) - cutDeg (c.age T i) =
      -cutDeg (T.kernel c.w (i.val • c.box.pulse K₀ 1)) := by
  rw [← c.pull_age T i]
  suffices h : subdeg (sat (pullCut (c.π T) (c.age T i))) + deg (c.S T) =
      subdeg (sat (c.age T i)) by
    change deg _ - subdeg _ = -subdeg _
    linarith only [h]
  rw [(c.rational_age T i).sat_pull]
  rw [add_comm]
  have im : Limits.imageSubobject (c.π T) = ⊤ := Subobject.image_eq_top_iff.mpr inferInstance
  simpa [deg_eq_zero, Subobject.push_top, im] using subdeg_exchange (c.π T) ⊤ (sat (c.age T i))

lemma deg_sub_cutDeg_age_nonneg : 0 ≤ deg (c.S T) - cutDeg (c.age T i) := by
  rw [deg_sub_cutDeg_age]
  exact neg_nonneg.mpr (cutDeg_nonpos _)

/-- Upper bound for degrees of the age quotients. -/
lemma deg_sub_cutDeg_age_le (hs : TapePrice.Ready s T K₀) :
    deg (c.S T) - cutDeg (c.age T i) ≤
      c.μ * (c.w / c.t + s.P ^ (0.55:ℝ)) := by
  rcases i.property.1.eq_or_lt with hi | hi
  · rw [show i = 0 from Subtype.ext hi.symm, age_zero, cutDeg_top, sub_self]
    have := c.μ_pos
    have := c.w_pos
    have := c.pos
    positivity
  let j : Set.Ioc (0:ℝ) 1 := ⟨_,hi,i.property.2⟩
  let B := c.trim j
  have hμ := c.trim_μ_le j
  have hp : B.pulse K₀ 1 = i.val • c.box.pulse K₀ 1 := c.trim_pulse j _ _
  rw [deg_sub_cutDeg_age, ← hp]
  refine (T.cost_bound_pulse (hμ.trans c.box_μ_lt.le) K₀ 1).trans ?_
  rw [FreqBox.nu_pulse, show (c.trim j).len = s.β from c.box_len]
  have hν : B.ν / K₀.degree ≤ c.μ * Real.exp c.box.y := by
    rw [μ,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (B.ν_le_μ_mul_exp.trans
      (mul_le_mul_of_nonneg_right hμ (Real.exp_pos _).le)) (Nat.cast_nonneg _)
  have hr : T.rates (some K₀) * B.h ≤ |T.rates (some K₀)| * c.box.h :=
    mul_le_mul (le_abs_self _) (mul_le_of_le_one_left c.box.pos.le j.property.2)
      B.pos.le (abs_nonneg _)
  have hz := c.box.pos
  have hw := c.w_pos
  have hb := s.β_pos
  calc
    _ ≤ B.ν / K₀.degree * (c.w + |T.rates (some K₀)| * c.box.h * s.β⁻¹) :=
      mul_le_mul_of_nonneg_left (by gcongr) (div_nonneg B.ν_pos.le (Nat.cast_nonneg _))
    _ ≤ (c.μ * Real.exp c.box.y) * _ :=
      mul_le_mul_of_nonneg_right hν (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc _ c.box.h]
      exact mul_le_mul_of_nonneg_left (c.rate_le T hs) c.μ_pos.le

lemma deg_S_nonneg : 0 ≤ deg (c.S T) := by
  simpa only [age_one,cutDeg_bot,sub_zero] using c.deg_sub_cutDeg_age_nonneg T 1

lemma deg_S_le (hs : TapePrice.Ready s T K₀) :
    deg (c.S T) ≤ c.μ * (c.w / c.t + s.P ^ (0.55:ℝ)) := by
  simpa only [age_one,cutDeg_bot,sub_zero] using c.deg_sub_cutDeg_age_le T 1 hs

end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
