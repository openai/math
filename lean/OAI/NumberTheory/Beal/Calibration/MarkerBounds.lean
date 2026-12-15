module

public import OAI.NumberTheory.Beal.Calibration.StateBounds

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open WindowPrice Spectral
open Real NumberField
open scoped Classical BigOperators

theorem WindowPrice.psi_mono_Ioo : MonotoneOn psi (Set.Ioo 0 1) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt psi (-log x / (1-x)^2 / 2) x := by
    have hx0 := hx.1
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have X := hasDerivAt_id' x
    have Y := X.const_sub 1
    convert! (((Y.log h1.ne').const_sub (1 - eulerMascheroniConstant)).sub
      ((X.mul (X.log hx0.ne')).div Y h1.ne')).div_const 2 using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := fun x => -log x / (1-x)^2 / 2)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    obtain ⟨a,b⟩ := interior_subset hx
    exact div_nonneg (div_nonneg (neg_nonneg.mpr (log_nonpos a.le b.le))
      (sq_nonneg _)) (by norm_num)

theorem Spectral.theta_eq_psi (D : Band) :
    theta D = psi (D.lo / D.hi) - log (2 * π * exp 1) / 2 := by
  unfold theta psi
  dsimp only
  set q := D.hi / D.lo
  have h : 1 < q := (one_lt_div D.pos).mpr D.lt
  have p : 0 < q := zero_lt_one.trans h
  have p' := sub_pos.mpr h
  rw [← show q⁻¹ = D.lo / D.hi from inv_div ..]
  rw [show 1-q⁻¹ = (q-1)/q by field_simp, log_div p'.ne' p.ne', log_inv]
  field_simp
  ring

theorem WindowPrice.psi_le_of_len {D E : Band} (h : D.len ≤ E.len) :
    psi (E.lo / E.hi) ≤ psi (D.lo / D.hi) := by
  have m (I : Band) : I.lo / I.hi ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos I.pos I.hi_pos, (div_lt_one I.hi_pos).mpr I.lt⟩
  apply psi_mono_Ioo (m E) (m D)
  simpa only [Band.exp_len, one_div, inv_div] using
    one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr h)

namespace Angle
variable (a : Angle) (D : Band)

theorem leaf_width_crude : (a.leaf D).width ≤ 3 / D.lo := by
  calc
    _ ≤ 1 / (a.leaf D).lo := sub_le_self _ (one_div_nonneg.mpr (a.leaf D).hi_pos.le)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (a.leaf D).pos D.pos, leaf_lo, ← mul_assoc]
      gcongr
      · exact D.pos.le
      · linarith [a.small]

theorem leaf_width_sub :
    (a.leaf D).width - 2 * D.width ∈ Set.Icc 0 (6 * a.η / D.lo) := by
  have d := D.pos
  have e := D.hi_pos
  have ha := a.pos
  have hm : 0 < 1-a.η := by linarith [a.small]
  rw [show (a.leaf D).width - 2 * D.width =
      2/(1-a.η) * a.η / D.lo + 2/(1+a.η) * a.η / D.hi by
        rw [Band.width, Band.width, leaf_lo, leaf_hi]; field_simp; ring]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 * a.η / D.lo + 3 * a.η / D.lo := by
      gcongr
      · rw [div_le_iff₀ hm]; linarith [a.small]
      · rw [div_le_iff₀ (by positivity)]; linarith
      · exact D.lt.le
    _ = _ := by ring

end Angle

namespace Calibration.State.Regular

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] {S : State s q A} {g : Rate} {ε : ℝ}
  (hr : S.Regular g ε)
include hr

private theorem fee_marker (i : A × Letter s.m) (z : Slot K) (hlen : z.band.len = s.band.len) :
    S.κ * (S.P.marker i z S.top).fee ≤
      S.P.angle.ω * q *
        (2 * (S.κ * (S.P.angle.leaf z.band).width) *
          ((S.P.leaf i).width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  let D := S.P.angle.leaf z.band
  have hpsi : psi (D.lo / D.hi) ≤ psi (s.band.lo / s.band.hi) :=
    psi_le_of_len (hlen.ge.trans (S.P.angle.leaf_len_ge z.band))
  rw [theta_eq_psi]
  have hk := S.κ_pos
  have hw := S.P.angle.omega_pos
  have hd := D.width_pos
  refine (mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top (hr.shaped i)) hk.le).trans ?_
  linear_combination (S.κ * 2 * S.P.angle.ω * q * D.width) * hpsi

variable [Nonempty A]

theorem fee_old_le :
    S.κ * S.oldMarks.fee / S.denom ≤
      S.h * (Fintype.card (Letter s.m) *
        (2 * (3 / exp (g.r 49000)) *
          max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)))) := by
  rw [div_le_iff₀' hr.denom_pos, h, Finset.expect_mul, ← S.sum_eq_denom, S.oldMarks_eq_sum]
  let M := max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))
  let c := 2 * (3 / exp (g.r 49000)) * M
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ _ : S.old x, ∑ _ : Letter s.m, S.P.angle.ω * q * c := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ =>
        (hr.fee_marker (x,i) z (hr.len x z Multiset.coe_mem)).trans ?_
      have hw := S.P.angle.omega_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk := S.κ_pos
      have hd := (S.P.angle.leaf z.1.band).width_pos
      apply mul_le_mul_of_nonneg _ _ (by positivity) (le_max_left ..)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (S.P.angle.leaf_width_crude _) hk.le).trans ?_
        rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
        exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
          (hr.freq x z Multiset.coe_mem).1
      · exact le_max_of_le_right (add_le_add (hr.width_le _) le_rfl)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Multiset.card_coe, nsmul_eq_mul]
      rw [mul_left_comm _ (S.P.angle.ω * _), mul_left_comm _ (S.P.angle.ω * _)]

theorem fee_new_le [IsGalois ℚ K] :
    S.κ * S.newMarks.fee / S.denom ≤
      Module.finrank ℚ K *
        (2 * (S.P.angle.leaf s.band).width *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  set C := OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε
  rw [div_le_iff₀' hr.denom_pos, width,
    ← Finset.expect_const (s := (Finset.univ : Finset A)) Finset.univ_nonempty C,
    ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
    ← S.sum_eq_denom, S.newMarks_eq_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm (S.P.angle.ω * _), ← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ _ => (hr.fee_marker _ _ (s.band.len_scale _ S.κ_pos)).trans ?_
  rw [hr.width_flat x _ (.inr 0)]
  dsimp only
  rw [band, S.P.angle.leaf_scale, Band.width_scale, mul_div_cancel₀ _ S.κ_pos.ne']

end Calibration.State.Regular
end OAI.NumberTheory.Beal
