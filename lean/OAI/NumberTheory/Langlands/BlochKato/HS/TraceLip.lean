module

public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic

import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Stability gives slope-wise Lipschitz bounds
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS
open Filter
open scoped Topology

variable {X H : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : DegreePair X} {w : X → H}
  {a b c s : ℝ} {x y : X}

variable {t : ℝ}

lemma above_le (c) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hx : (D.mix a b).SlopeLe x s) :
    above D c (t*a) (t*b) x ≤ s ^ 2 / (a*b) - c := by
  apply sub_le_sub_right
  rw [D.surplus_scale ht ha hb]
  have hl : (D.mix a b).M t x ≤ a * D.h x + b * D.v x + t * s ^ 2 := by
    rw [← D.mix_apply ha hb]
    exact (hx.M_le ht).trans (add_le_add le_rfl
      (half_le_self (mul_nonneg ht.le (sq_nonneg _))))
  calc
    _ ≤ t * (t * s^2) / ((t*a)*(t*b)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ ht.le
      linarith only [hl,
        mul_le_mul_of_nonneg_left (D.h.le_M_self (mul_pos ht ha) hx.mem.1) ha.le,
        mul_le_mul_of_nonneg_left (D.v.le_M_self (mul_pos ht hb) hx.mem.2) hb.le]
    _ = _ := by field_simp

lemma miss_le (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hx : (D.mix a b).SlopeLe x s) (hy : (D.mix a b).SlopeLe y s)
    (hd : dist x y ≤ t*s) :
    miss D (t*a) (t*b) x y ≤ 2 * (t*s)^2 := by
  rw [miss, D.M_mix_scale ht ha hb, show D.mix (t*a) (t*b) y = t * D.mix a b y by
    rw [D.mix_apply (mul_pos ht ha) (mul_pos ht hb), D.mix_apply ha hb]; ring]
  have h := hy.le hx.mem
  rw [dist_comm] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hd hx.nonneg)
  linarith only [mul_le_mul_of_nonneg_left (hx.M_le ht) ht.le,
    mul_le_mul_of_nonneg_left h' ht.le, pow_le_pow_left₀ dist_nonneg hd 2]

lemma rad_le (h : D.HasReserve c) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hx : (D.mix a b).SlopeLe x s) (hy : (D.mix a b).SlopeLe y s)
    (hd : dist x y ≤ t*s) :
    rad D c (t*a) (t*b) x y ≤ Real.sqrt (8 * (3 * (s^2 / (a*b)) - c)) * (t*s) := by
  have ha' := mul_pos ht ha
  have hb' := mul_pos ht hb
  have hab := mul_pos ha' hb'
  have hp := add_nonneg (above_nonneg h ha' hb' x)
    (div_nonneg (miss_nonneg (t*a) (t*b) x hy.mem) hab.le)
  have hm := miss_le ha hb ht hx hy hd
  have hp' := add_le_add (above_le c ha hb ht hx)
    (div_le_div_of_nonneg_right hm hab.le)
  have hi := mul_le_mul (mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 4 by norm_num))
    hp' hp (by positivity)
  have hts := mul_nonneg ht.le hx.nonneg
  calc
    _ ≤ Real.sqrt ((8 * (3 * (s^2 / (a*b)) - c)) * (t*s)^2) := by
      apply Real.sqrt_le_sqrt
      refine hi.trans_eq ?_
      rw [show 2 * (t*s)^2 / ((t*a)*(t*b)) = 2 * (s^2 / (a*b)) by field_simp]
      ring
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hts]

lemma Trace.lip (h : Trace D w c) (ha : 0 < a) (hb : 0 < b)
    (hx : (D.mix a b).SlopeLe x s) (hy : (D.mix a b).SlopeLe y s) :
    dist (w x) (w y) ≤ 2 * Real.sqrt (8 * (3 * (s^2 / (a*b)) - c)) * dist x y := by
  by_cases e : x = y
  · simp [e]
  have hc : Continuous (fun z => 2 * Real.sqrt (8 * (3 * (z^2 / (a*b)) - c)) * dist x y) :=
    (continuous_const.mul (continuous_const.mul
      ((continuous_const.mul ((continuous_id.pow 2).div_const _)).sub
        continuous_const)).sqrt).mul continuous_const
  refine ge_of_tendsto (hc.continuousWithinAt (x := s) (s := Set.Ioi s)) ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : s < z)
  have hz' := hx.nonneg.trans_lt hz
  let t := dist x y / z
  have ht : 0 < t := div_pos (dist_pos.mpr e) hz'
  have he : t*z = dist x y := div_mul_cancel₀ _ hz'.ne'
  have hr {y} := rad_le (y := y) h.reserve ha hb ht (hx.mono hz.le)
  have hw {y} := h.stable.dist_le (y := y) (mul_pos ht ha) (mul_pos ht hb) x
  exact ((dist_triangle_right ..).trans (add_le_add
    ((hw hx.mem).trans (hr (hx.mono hz.le) (by rw [dist_self,he]; exact dist_nonneg)))
    ((hw hy.mem).trans (hr (hy.mono hz.le) he.ge)))).trans_eq (by rw [he]; ring)

lemma Trace.free_lip (h : Trace D w 0)
    (hx : (D.mix 1 1).SlopeLe x s) (hy : (D.mix 1 1).SlopeLe y s) :
    dist (w x) (w y) ≤ 10 * s * dist x y := by
  have := hx.nonneg
  refine (h.lip zero_lt_one zero_lt_one hx hy).trans
    (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_one, div_one, sub_zero, mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg s]

end OAI.NumberTheory.Langlands.BlochKato.HS
