module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaCups
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The observable anchor agrees on both sides

Elementary but convenient: these are exact equalities even if just
one frequency is in the band, by the support requirement in `Rim`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Cups

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith
open Micro RM Ultra Years Lamp Set
open scoped ContDiff

theorem plate_smooth : ContDiff ℝ ∞ plate :=
  (Ramp.step_smooth.comp ((contDiff_id.mul contDiff_const).sub contDiff_const)).mul
    (Ramp.step_smooth.comp (contDiff_const.sub (contDiff_id.div_const _)))

theorem plate_one {r : ℝ} (h : r ∈ Icc (1 / 2 ^ 200) (2 ^ 200)) :
    plate r = 1 := by
  have hl : 1 ≤ r * 2^200 := (div_le_iff₀ (by positivity)).mp h.1
  have hr : r / 2^200 ≤ 1 := (div_le_one (by positivity)).mpr h.2
  have h₁ : 1 ≤ r * 2^201 - 1 := by rw [pow_succ, ← mul_assoc]; rarith [hl]
  rw [plate, Ramp.step_one h₁, Ramp.step_one (by rarith [hr]), one_mul]

theorem plate_support : Function.support plate ⊆ Icc (1 / 2 ^ 201) (2 ^ 201) := by
  intro r hr
  have h : Ramp.step (r * 2^201 - 1) * Ramp.step (2-r/2^200) ≠ 0 := hr
  constructor <;> apply le_of_not_gt <;> intro a <;> apply h
  · have ha : r * 2^201 ≤ 1 := (le_div_iff₀ (by positivity)).mp a.le
    rw [Ramp.step_zero (sub_nonpos.mpr ha), zero_mul]
  · have ha : 2 ≤ r / 2^200 := (le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm, ← pow_succ]; exact a.le)
    rw [Ramp.step_zero (sub_nonpos.mpr ha), mul_zero]

theorem anchor_get (Y : SOp WaveIx WaveIx) (p : ℝ) (j i) :
    (anchor Y p).get j i = Y.get j i * plate (slam i.1 / p) :=
  MatOp.mul_diag_get ..

private theorem eq_plate (x p : ℝ) (hp : 0 < p) {z : ℝ}
    (hz : z ∈ Icc (p / 2^100) (p * 2^100))
    (h₁ : z ≤ 128*x) (h₂ : x ≤ 128*z) : plate (x/p) = 1 := by
  apply plate_one
  constructor
  · rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [hz.1, hp, h₁]
  · rw [div_le_iff₀ hp]
    linarith only [hz.2, hp, h₂]

section

variable {p : ℝ} (Y : SOp WaveIx WaveIx)

theorem anchor_col (hp : 0 < p) (j i)
    (hi : slam i.1 ∈ Icc (p / 2^100) (p * 2^100)) :
    (anchor Y p).get j i = Y.get j i := by
  have hl : 0 ≤ slam i.1 := le_trans (by positivity) hi.1
  have hm : slam i.1 ≤ 128 * slam i.1 := by rarith [hl]
  rw [anchor_get, eq_plate _ _ hp hi hm hm, Complex.ofReal_one, mul_one]

private theorem ap_sum {I J : Type} (T : MatOp I J) (v : Arr I) (j) :
    T v j = hsum (fun i => T.get j i * v i) := by
  rw [MatOp.ap_eq, pair]
  refine congrArg hsum (funext fun i => ?_)
  change star (T†.get i j) * v i = _
  rw [MatOp.dag_get]; exact congrArg (· * v i) (star_star _)

theorem anchor_ap (hp : 0 < p) (x : SField WaveIx)
    (hx : ∀ i, x i ≠ 0 → slam i.1 ∈ Icc (p / 2^100) (p * 2^100)) :
    anchor Y p x = Y x := by
  funext j
  rw [ap_sum, ap_sum]
  refine congrArg hsum (funext fun i => ?_)
  by_cases h : x i = 0
  · rw [h, mul_zero, mul_zero]
  rw [anchor_col Y hp j i (hx i h)]

end

namespace Rim

variable [Request] [Design] [Moment] [Tempo]
  {hot : Bool} {X : ℝ → SOp WaveIx WaveIx} {t p : ℝ}
  (h : Rim hot X) (ht : t ∈ hours) (hp : 0 < p)
include h ht hp

theorem anchor_row (j i)
    (hj : slam j.1 ∈ Icc (p / 2^100) (p * 2^100)) :
    (anchor (X t) p).get j i = (X t).get j i := by
  rw [anchor_get]
  by_cases he : (X t).get j i = 0
  · rw [he, zero_mul]
  obtain ⟨_, _, h₁, h₂, _⟩ := h.support t ht j i he
  rw [eq_plate _ _ hp hj h₁ h₂, Complex.ofReal_one, mul_one]

theorem mul_anchor {I : Type} (T : MatOp (S3.Freq × WaveIx) I)
    (hT : ∀ k j, T.get k j ≠ 0 → slam j.1 ∈ Icc (p / 2^100) (p * 2^100)) :
    T ⊚ anchor (X t) p = T ⊚ X t := by
  refine MatOp.ext fun k i => ?_
  rw [MatOp.mul_get, MatOp.mul_get, ap_sum, ap_sum]
  refine congrArg hsum (funext fun j => ?_)
  by_cases he : T.get k j = 0
  · rw [he, zero_mul, zero_mul]
  exact congrArg (T.get k j * ·) (h.anchor_row ht hp j i (hT k j he))

end Rim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Cups
