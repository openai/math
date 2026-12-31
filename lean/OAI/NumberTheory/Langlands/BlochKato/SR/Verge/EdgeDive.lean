module

public import OAI.NumberTheory.Langlands.BlochKato.SR.EdgeCost
public import OAI.NumberTheory.Langlands.BlochKato.SR.Shot.Balance

/-! # One edge dive -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Verge

open Analysis.Langlands
open Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}

namespace Edge

variable {z : Shot R K} {A M h L P s r a : ℝ} (e : Edge z A M h L P s r a)
include e

lemma walk_cost {b c v : ℝ}
    (hb : b ≤ (A+1)*L) (hc : c ≤ P^32)
    (hv : 0 ≤ v) (hv' : v ≤ 64*M/L) :
    b * (P^16/L) + c * v / (P^16/L) ≤ (A+1+64*M) * P^28 := by
  have hl := e.lPos
  have hp := e.pPos
  calc
    _ ≤ (A+1)*L * (P^16/L) + P^32 * (64*M/L) / (P^16/L) :=
      add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul hc hv' hv (by positivity)) (by positivity))
    _ = (A+1+64*M) * P^16 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ e.pOne (by decide)) (by linarith [e.big,e.one])

lemma v_band : ThetaBand z.B 1 r (r+1) :=
  .leftBand (by linarith [e.pos,e.big,e.reach,e.vertical.1])
    (by linarith [e.vertical.2,e.pos])

lemma dist_est [Nonempty ι] :
    dist (z.W (z.ax s r)) (z.W (z.ax (s-a) (r+1))) ≤
      (2*(A+1+64*M)) * P^28 := by
  have hb := e.band e.source.1 e.horizontal.2
  have hu : 0 < P^16/L := div_pos (pow_pos e.pPos _) e.lPos
  have c₁ := (z.walk_h r (by linarith [e.ann]) hb hu).trans
    (e.walk_cost (by linarith [e.short]) le_rfl (z.Eh_nn _) e.eh)
  have c₂ := (z.walk_v (s-a) (by linarith) e.v_band hu).trans
    (e.walk_cost (by linarith [e.short,e.long,e.big]) (one_le_pow₀ e.pOne) (z.Ev_nn _) e.ev)
  rw [dist_comm] at c₂
  rw [mul_assoc, two_mul]
  exact (dist_triangle ..).trans (add_le_add c₁ c₂)

lemma surplus_est :
    √(2*z.S s r) ≤ 16*M*P^28/L := by
  have hm := e.mPos
  have hp := e.pPos
  have hl := e.lPos
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow,mul_pow (16*M) _,← pow_mul]
  have c : 256*M*P^36 ≤ (16*M)^2 * P^(28*2) :=
    mul_le_mul (by nlinarith [e.one]) (pow_le_pow_right₀ e.pOne (by decide))
      (by positivity) (by positivity)
  linear_combination 2 * e.surplus + c / L^2

end Edge

def spend (d : Dive R K 0) (A M : ℝ) :=
  8 * (|Age.H d.f| * M + ‖R.M.vec d.f‖*(2*(A+1+64*M))) +
    d.C * (cap A M * (16*M) + 2*(128*M)^2)

namespace Edge
variable [Nonempty ι] {z : Shot R K} {A M h L P s r a : ℝ}
  (e : Edge z A M h L P s r a)
include e

lemma vert_cost (x : ℝ) :
    (vol (h/4))⁻¹ * x * (z.V (r+1)-z.V r) ≤ |x| * M * P^28 := by
  have lower : 0 ≤ z.V (r+1)-z.V r := sub_nonneg.mpr (z.mono_V (by linarith))
  have upper : z.V (r+1)-z.V r ≤ M := by
    have := z.V_le_trace (show r+1 ≤ -1 by linarith [e.vertical.2,e.pos])
    linarith [z.V_nn e.v_band.left,e.trace]
  have bound : (vol (h/4))⁻¹ * x ≤ |x| :=
    calc
      _ ≤ (vol (h/4))⁻¹ * |x| := mul_le_mul_of_nonneg_left (le_abs_self _)
        (inv_nonneg.mpr (zero_le_one.trans e.one_vol))
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ e.one_vol)
  exact (mul_le_mul bound upper lower (abs_nonneg _)).trans
    (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) e.mPos.le) (one_le_pow₀ e.pOne))

theorem gain (d : Dive R K 0) (near : exp (-A) < d.δ) :
    Age.V d.f * (z.H (-h) - z.H (-2*h)) ≤ spend d A M * P^28 / L := by
  have ok : |exp (-a) - 0| < d.δ := by
    rw [sub_zero,abs_of_pos (exp_pos _)]
    exact (exp_le_exp.mpr (neg_le_neg e.long)).trans_lt near
  have step := z.dive_step d e.ann ok
    (by linarith [e.horizontal.2,e.vertical.1]) e.terms e.size
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (z.mono_H e.horizontal.1) (z.mono_H
      (show s-a ≤ -2*h by linarith [e.source.2,e.big]))) d.v.le) ?_
  have hv : 0 < vol (h/4) := zero_lt_one.trans_le e.one_vol
  have inv : (vol (h/4))⁻¹ ≤ 8/L := by
    rw [inv_eq_one_div, div_le_div_iff₀ hv e.lPos, one_mul]
    exact e.vol_bound
  have hcap : 0 ≤ cap A M := by linarith [e.cap_large,e.big]
  have ha : 0 < A := by linarith [e.big]
  have hm := e.mPos
  have hc := d.nn
  unfold spend
  linear_combination
    step + e.vert_cost (Age.H d.f) / vol (h/4)
      + ‖R.M.vec d.f‖ / vol (h/4) * e.dist_est
      + ((|Age.H d.f| * M + ‖R.M.vec d.f‖*(2*(A+1+64*M))) * P^28) * inv
      + d.C * cap A M * e.surplus_est + d.C * e.cross

end Edge
end OAI.NumberTheory.Langlands.BlochKato.SR.Verge
