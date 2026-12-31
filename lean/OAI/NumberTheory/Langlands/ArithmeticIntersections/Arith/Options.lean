module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesTilt
public import OAI.CategoryTheory.Langlands.AbTilt.Aperture
import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.Degree.HNMean
import Mathlib.Tactic.Linarith

/-!
# Call and put bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Probability.Langlands

open scoped Ac

variable (R : Arith) {X Y Z : R.C}

/-- Put, or negative part shifted. -/
def shortfall (t : ℝ) (X : R.C) := R.call t X - R.net t X

theorem net_tensor (t u : ℝ) (X Y : R.C) [IsBundle Y] :
    R.net (t + u) (X ⊗ₒ Y) = R.net t X * R.rk Y + R.rk X * R.net u Y := by
  unfold net
  rw [R.deg_tensor_right, R.rk_tensor]
  ring

section Trunc
variable [Truncates R]

theorem shortfall_nonneg (t : ℝ) (X : R.C) : 0 ≤ R.shortfall t X :=
  sub_nonneg.mpr (R.net_le_call t X)

theorem shortfall_iso (t : ℝ) (e : IsoA X Y) : R.shortfall t X = R.shortfall t Y := by
  rw [shortfall,shortfall,R.call_iso t e,R.net_iso t e]

theorem shortfall_zero_iff (t : ℝ) (X : R.C) :
    R.shortfall t X = 0 ↔ SlopeGE t X := by
  rw [shortfall,sub_eq_zero,R.call_eq_net_iff]

theorem shortfall_mono (X : R.C) {t u : ℝ} (h : t ≤ u) :
    R.shortfall t X ≤ R.shortfall u X := by
  unfold shortfall net
  linarith only [R.call_sub_le X h]

theorem shortfall_epi (t : ℝ) {f : Mor X Y} (hf : f.Epic) :
    R.shortfall t Y ≤ R.shortfall t X := by
  have h : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker,hf⟩
  unfold shortfall
  rw [R.net_exact t h]
  linarith only [R.call_lower t h]

theorem degree_plus_shortfall (t : ℝ) (X : R.C) :
    t * R.rk X ≤ R.deg X + R.shortfall t X := by
  unfold shortfall net
  linarith only [R.call_nonneg t X]

theorem shortfall_of_low (t : ℝ) (X : R.C) (h : SlopeLE 0 X) :
    t * R.rk X ≤ R.shortfall t X := by
  have hv := h.net_nonpos
  simp [net] at hv
  linarith only [hv,R.degree_plus_shortfall t X]

theorem shortfall_high_le (t : ℝ) (X : R.C) :
    R.shortfall t (R.trunc 0 X).obj ≤ R.call t X + R.call (-t) X - 2 * R.call 0 X := by
  have h : R.call 0 X = R.deg (R.trunc 0 X).obj := by simp [call,net]
  unfold shortfall net
  linarith only [h, R.call_le_of_monic t (R.trunc 0 X).incl_monic, R.call_support 0 (-t) X]

theorem call_tensor_lower (t u : ℝ) (X Y : R.C) [IsBundle Y] :
    R.call t X * R.rk Y ≤ R.call (t + u) (X ⊗ₒ Y) + R.rk X * R.shortfall u Y := by
  have h := R.net_le_call_of_monic (t+u)
    ((R.exact_right Y).map_monic (R.trunc t X).incl_monic)
  change R.net _ (_ ⊗ₒ _) ≤ R.call _ (X ⊗ₒ Y) at h
  rw [R.net_tensor] at h
  have u' := mul_nonneg (R.rk_nonneg (R.trunc t X).obj) (R.call_nonneg u Y)
  have v := mul_nonneg (R.rk_nonneg (R.trunc t X).quot) (R.shortfall_nonneg u Y)
  rw [R.rk_exact (R.trunc t X).short, call]
  unfold shortfall at v ⊢
  linarith only [h,u',v]
end Trunc

open MeasureTheory

variable [Compatible R]

private theorem repr (A : R.Bundle) (t : ℝ) :
    R.call t A.obj = callPayoff A.slope t := by
  rw [A.call_eq_profit, Degree.profit_eq_callPayoff]

private theorem integrable (A : R.Bundle) : Integrable id A.slope :=
  A.degree.hn_l1

private theorem mass (A : R.Bundle) : A.slope.real Set.univ = R.rk A.obj := by
  rw [Bundle.slope,Score.law_real_univ]
  rw [Sb.rk_top, ← R.rank_eq_len]
  exact A.rank_eq_rk

private theorem upper (t u : ℝ) (A B : R.Bundle) :
    R.call (t+u) (A.tensor B).obj ≤
      R.call t A.obj * R.rk B.obj + R.rk A.obj * R.call u B.obj := by
  have hi : Integrable (fun y => R.rk A.obj * max (y-u) 0) B.slope :=
    (((integrable R B).sub (integrable_const u)).sup (integrable_const 0)).const_mul _
  rw [repr,Compatible.convolution,callPayoff_conv (integrable R A) (integrable R B)]
  calc
    _ ≤ ∫ y, R.call t A.obj + R.rk A.obj * max (y-u) 0 ∂B.slope := by
      refine integral_mono (integrable_callPayoff_sub (integrable R A) (integrable R B) _)
        ((integrable_const _).add hi) ?_
      intro y
      dsimp only
      rw [← repr]
      rcases le_total y u with h|h
      · rw [max_eq_right (by linarith),mul_zero,add_zero]
        exact R.call_antitone _ (by linarith)
      · rw [max_eq_left (by linarith)]
        linarith only [R.call_sub_le A.obj (show t + u - y ≤ t by linarith)]
    _ = _ := by
      rw [integral_add (integrable_const _) hi, integral_const, integral_const_mul,
        smul_eq_mul, mass, mul_comm (R.rk B.obj), repr R B]
      rfl

theorem call_tensor_upper (t u : ℝ) (X Y : R.C) [IsBundle Y] :
    R.call (t+u) (X ⊗ₒ Y) ≤ R.call t X * R.rk Y + R.rk X * R.call u Y := by
  have h := R.call_upper (t+u) (R.exact_right Y (R.tors X).short)
  change R.call _ (X ⊗ₒ Y) ≤ R.call _ (_ ⊗ₒ Y) + R.call _ (_ ⊗ₒ Y) at h
  rw [R.call_torsion _ ((R.tors X).obj ⊗ₒ Y),R.deg_tensor_right] at h
  rw [R.rk_exact (R.tors X).short,
    R.call_exact (R.tors X).short (slopeGE_torsion ..), R.call_torsion t (R.tors X).obj]
  have v : R.rk (R.tors X).obj = 0 := by simp
  rw [v] at h ⊢
  have h' : R.call (t+u) ((R.tors X).quot ⊗ₒ Y) ≤
      R.call t (R.tors X).quot * R.rk Y + R.rk (R.tors X).quot * R.call u Y :=
    upper R t u (.of (R.tors X).quot) (.of Y)
  linarith only [h,h']

theorem shortfall_tensor_upper (t u : ℝ) (X Y : R.C) [IsBundle Y] :
    R.shortfall (t+u) (X ⊗ₒ Y) ≤ R.shortfall t X * R.rk Y + R.rk X * R.shortfall u Y := by
  unfold shortfall
  rw [R.net_tensor]
  linarith only [R.call_tensor_upper t u X Y]


def bill (X : R.C) := R.call 0 X + R.shortfall 0 X

theorem bill_nonneg (X : R.C) : 0 ≤ R.bill X :=
  add_nonneg (R.call_nonneg ..) (R.shortfall_nonneg ..)

namespace SlopeTilt
variable {R} (t : SlopeTilt R)

theorem shadow_size (f : Mor X Y) :
    t.length.sb (t.shadow f) = R.call 0 X - R.call 0 f.ker.obj :=
  t.rk_cut f

theorem window_degree (u : Sb (t.cut Y)) :
    R.deg (t.window u) = t.length.sb u :=
  (t.length_high (t.high u)).symm.trans (t.length.iso (t.openedIso u))

theorem shadow_size_of {i : Mor X Y} {f : Mor Y Z}
    (hi : i.Monic) (h : ExactA i f) :
    t.length.sb (t.shadow f) = R.call 0 Y - R.call 0 X := by
  rw [t.shadow_size,
      R.call_iso _ (hi.iso f.ker.incl_monic (h.range.trans f.ker.range_incl.symm))]

theorem shadow_tensor (f : Mor X Y) (Z : R.C) [IsBundle Z] :
    |t.length.sb (t.shadow ((tRight Z).map f)) - t.length.sb (t.shadow f) * R.rk Z| ≤
      R.rk X * R.bill Z := by
  obtain ⟨he,hm⟩ := (R.exact_right Z).leftExact f.exact_ker f.ker.incl_monic
  rw [t.shadow_size_of hm he,t.shadow_size]
  change |R.call 0 (X ⊗ₒ Z) - R.call 0 (f.ker.obj ⊗ₒ Z) - _| ≤ _
  have h : R.rk f.ker.obj ≤ R.rk X := by
    rw [R.rk_exact f.ker.short]; exact le_add_of_nonneg_right (R.rk_nonneg _)
  have x₁ := R.call_tensor_lower 0 0 X Z
  have x₂ := R.call_tensor_upper 0 0 X Z
  have k₁ := R.call_tensor_lower 0 0 f.ker.obj Z
  have k₂ := R.call_tensor_upper 0 0 f.ker.obj Z
  rw [add_zero] at x₁ x₂ k₁ k₂
  unfold bill
  rw [abs_le]
  constructor
  · linarith only [x₁,k₂,mul_le_mul_of_nonneg_right h (R.call_nonneg 0 Z)]
  · linarith only [x₂,k₁,mul_le_mul_of_nonneg_right h (R.shortfall_nonneg 0 Z)]

theorem deficit_of_mono (r : ℝ) (f : Mor X Y) (hf : (t.cut.map f).Monic) :
    r * (R.rk Y - R.rk f.range.obj) ≤ R.deg Y - R.deg X + R.shortfall r Y := by
  have low : SlopeLT 0 f.ker.obj := (t.cut_monic f).mp hf
  have hd := low.le.net_nonpos
  simp only [net,zero_mul,sub_zero] at hd
  have hi : R.rk Y - R.rk f.range.obj = R.rk f.range.quot := by
    rw [R.rk_exact f.range.short, add_sub_cancel_left]
  rw [hi]
  linarith only [hd, R.degree_plus_shortfall r f.range.quot, R.deg_exact f.range.short,
    R.deg_exact f.short_factor, R.shortfall_epi r f.range.proj_epic]

/-- Rank loss at a monic restriction. -/
theorem deficit_track (r : ℝ) {u : Sb (t.cut X)} {v : Sb (t.cut Y)} {f : Mor X Y}
    (hf : (t.cut.map f).Sends u v) (hm : (t.cut.map f).Monic) :
    r * (R.rk (t.window v) - R.rk (t.track hf).range.obj) ≤
      t.length.sb v - t.length.sb u + R.shortfall r (t.window v) := by
  rw [← t.window_degree, ← t.window_degree]
  exact t.deficit_of_mono r _ (t.track_monic_cut hf hm)

end SlopeTilt
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
