module

public import OAI.NumberTheory.BSD.C11.D.Surface.Variation
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.BSD.Prob.Energy.Domain
import OAI.NumberTheory.BSD.C05.Energy.Grad.Tilt
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR

variable {L : Type*} [RankLat L]

namespace Degree

open ShaFiniteness
variable {D E : Degree L} {P : F L} {b : ℝ}

/-- Lifting a strict upper bound at one flag to a paraboloid majorant. -/
theorem Closed.envelope (hc : D.Closed) (hf : D.Finite)
    (h : ¬(D.Regular P ∧ b ≤ D.spread P)) :
    ∃ c < b, ∃ K : ℝ, 0 ≤ K ∧ ∀ J, D.Regular J →
      D.spread J ≤ c + K * dist J P ^ 2 := by
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp (hc.isClosed_flagHypo hf).isOpen_compl (P,b) h
  let c := b - r/2
  let m := max 0 (D.energy + size P ^ 2 - c)
  have hm : 0 ≤ m := le_max_left ..
  have hmr := div_nonneg hm (sq_nonneg r)
  refine ⟨c, sub_lt_self _ (half_pos hr), m/r^2 + 1, add_nonneg hmr zero_le_one, fun J hJ => ?_⟩
  rcases lt_or_ge (dist J P) r with hnear | hfar
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg
        (add_nonneg hmr zero_le_one) (sq_nonneg _)))
    have hball : (J,c) ∈ Metric.ball (P,b) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hnear (by rw [Real.dist_eq]; dsimp only [c]; cash)
    exact le_of_not_ge fun k => hh hball ⟨hJ,k⟩
  · have hmle : D.energy + size P ^ 2 - c ≤ m/r^2 * dist J P ^ 2 :=
      (le_max_right ..).trans ((div_mul_cancel₀ m (pow_ne_zero 2 hr.ne')).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hfar 2) hmr))
    have hb := hf.obj_le hJ
    rw [obj] at hb
    have htri : size J ≤ dist J P + size P := dist_triangle J P 0
    have hsq := pow_le_pow_left₀ (size_nonneg _) htri 2
    cash -zeta only [hb, hsq, hmle, sq_nonneg (dist J P - size P)]

open Filter

theorem Closed.envelope_dil (hc : D.Closed) (hf : D.Finite)
    (h : ¬(D.Regular P ∧ b ≤ D.spread P)) (e : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ R : ℝ in atTop, ∀ J, D.Regular J →
      D.spread J < e + R*b + q * dist J (dil R P) ^ 2 := by
  obtain ⟨c,hc,K,_,hK⟩ := hc.envelope hf h
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (K/q),
    eventually_gt_atTop (-e/(b-c))] with R hR hqK hbc J hJ
  rw [div_le_iff₀ hq] at hqK
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at hbc
  have hp := (inv_pos.mpr hR).le
  have h1 := hK _ (hJ.dil R⁻¹)
  have h2 : dist J (dil R P) = R * dist (dil R⁻¹ J) P := by
    rw [← dist_dil hR.le, dil_dil hR.le hp, mul_inv_cancel₀ hR.ne', dil_one]
  rw [D.spread_dil _ hp, inv_mul_le_iff₀ hR] at h1
  refine h1.trans_lt ?_
  rw [mul_add, h2, mul_pow]
  refine add_lt_add_of_lt_of_le (by cash only [hbc]) ?_
  rw [← mul_assoc, ← mul_assoc, sq R, mul_comm q (R * R), mul_assoc R R]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqK hR.le) (sq_nonneg _)

theorem Closed.detect (hc : D.Closed) (hf : D.Finite)
    (h : ∀ R : ℝ, 0 < R → ∃ J, D.Regular J ∧
      R*b + dist J (dil R P) ^ 2 ≤ D.spread J) :
    D.Regular P ∧ b ≤ D.spread P := by
  by_contra k
  obtain ⟨R,hr,he⟩ := ((eventually_gt_atTop _).and
    (hc.envelope_dil hf k 0 zero_lt_one)).exists
  obtain ⟨J,hJ,h'⟩ := h R hr
  have f := he J hJ
  rw [zero_add, one_mul] at f
  exact f.not_ge h'

theorem Closed.detect₂ (hc : D.Closed) (hf : D.Finite)
    (hc' : E.Closed) (hf' : E.Finite) (e : ℝ)
    (h : ∀ R : ℝ, 0 < R → ∃ J, D.Regular J ∧ E.Regular J ∧
      e + R*b + dist J (dil R P) ^ 2 ≤ D.spread J + E.spread J) :
    b ≤ D.spread P + E.spread P := by
  by_contra! k
  obtain ⟨s,hd,hs⟩ := exists_between (lt_sub_iff_add_lt.mpr k)
  have he := lt_sub_comm.mp hs
  obtain ⟨R,hr,hD,hE⟩ := ((eventually_gt_atTop (0:ℝ)).and ((
      hc.envelope_dil hf (fun k => hd.not_ge k.2) e (half_pos zero_lt_one)).and
      (hc'.envelope_dil hf' (fun k => he.not_ge k.2) 0 (half_pos zero_lt_one)))).exists
  obtain ⟨J,d,e,g⟩ := h R hr
  cash only [g, hD J d, hE J e]

end Degree

namespace C11.D
open ShaFiniteness

/-- Two charges of equal weight on the same cut, with opposite signs
for their slopes. Use variation at an optimizer that (after scaling)
returns to the cut under a square-distance penalty. -/
theorem HasVariation.parallelogram {X : Type*} [AddCommGroup X]
    {d : X → Degree L} {e} (h : HasVariation d e)
    (hc : ∀ x, (d x).Closed) (hf : ∀ x, (d x).Finite)
    {A} (hA : ∀ x, (d x).reg A) (y x : X) :
    (d (y+x)).d A + (d (y-x)).d A ≤ 2 * (d y).d A + 2 * (d x).d A := by
  rw [← mul_add, mul_comm, ← div_le_iff₀ two_pos,
    ← (d y).spread_ind A, ← (d x).spread_ind A]
  refine (hc y).detect₂ (hf y) (hc x) (hf x) (e x y) fun R hr => ?_
  have km := ((hc x).tilt (dil R (indic A))).maximizer_probe ((hf x).tilt _)
  have kx := (d x).regular_tilt.mp km.regular
  have ks := km.spread_eq
  rw [(d x).spread_tilt kx] at ks
  obtain ⟨ky,hv⟩ := h x y (fun b : Bool => bif b then 1 else -1) (fun _ => R/2)
    (fun _ => (half_pos hr).le) (fun _ => A) (fun _ => hA _)
    ((d x).tilt (dil R (indic A))) rfl (fun U hU => by
      rw [(d x).d_tilt hU, Fintype.sum_bool, ← add_mul, add_halves, pair_dil_right hr.le,
        indic, indic, pair_ind])
  refine ⟨_,ky,kx,?_⟩
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, inf_idem, neg_smul,
    one_smul, Int.cast_neg, Int.cast_one] at hv
  rw [sub_eq_add_neg, dist_sq_eq, size_dil hr.le, mul_pow,
    show size (indic A) ^ 2 = len A from size_sq_ind _]
  rw [pair_dil_right hr.le] at ks ⊢
  cash only [hv, ks]

end C11.D

end OAI.NumberTheory.BSD
