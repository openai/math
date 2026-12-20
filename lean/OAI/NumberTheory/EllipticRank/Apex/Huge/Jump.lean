module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Plan

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

open ACT

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

def cert : Cert (problem e T.fuel Z) where
  G := T.G
  s := spec e
  Key := T.Key
  B := T.B

theorem block (k : T.Key) : (T.B k).Valid (spec e) (e.eps⁻¹ ^ 100) where
  match_edge _ _ _ := rfl
  t_pos := t_pos e
  t_le := show t e ≤ P e by lcash [eps_small e] unfold [t,P]
  w_pos := by
    rintro (_|i)
    · exact (spec_ok e).h_pos
    · exact mul_pos (trim40 e) (T.side_pos i)
  C_none _ := rfl
  D_none := rfl
  w_none := rfl
  Rx_pos := over_pos _
  Ry_pos := over_pos _
  radius_x _ _ hp := xrad hp
  radius_y _ hp := yrad hp
  χ_y p hp := by
    change |(δ e)⁻¹ * p none - 1| ≤ h e / 8
    rw [mul_comm, ← div_eq_mul_inv]
    exact ylevel hp
  vert_y _ hp := (yhigh hp).trans (mul_le_mul_of_nonneg_right
    (show h e / 8 ≤ q e by lcash only [eps_small e] unfold [h,q]) (δ_pos e).le)
  cover_x _ _ _ hp := ⟨_,rfl,xcover hp⟩
  cover_y _ _ _ hp := ⟨_,rfl,ycover hp⟩
  cover_z _ _ _ hp := ⟨_,rfl,zcover hp⟩
  cols := by
    change P e ^ 200 * (Nat.card Unit) * _ ≤ (Nat.card (Fin (l e)) : ℝ)
    simp
    lcash [eps_small e,l_lower e] unfold [P]
  rows _ := by
    change (1-q e) * (Nat.card (Fin (l e))) * (1+t e)^(spec e).axes.card * (1+T.A k) ≤
      (Nat.card (Fin (T.rows k)) : ℝ)
    simpa [spec] using T.rows_ge k
  fx_cont _ _ := show Continuous (T.fee k) by unfold fee tangent; fun_prop
  fy_cont _ _ := show Continuous (T.dot k) by unfold dot; fun_prop
  fz_cont _ _ := show Continuous (T.fee k) by unfold fee tangent; fun_prop
  score_eq _ _ _ _ _ _ _ _ := T.charge _ _ _

/-- Selection: exclusive row assignment forces Y and Z tiles to match;
tangent score on X takes care of the remaining ambiguity. -/
theorem valid : T.cert.Valid (e.eps⁻¹ ^ 100) where
  range := T.range_problem
  spec := spec_ok e
  grouping _ _ _ := Iff.rfl
  block _ := T.block _
  chi _ _ _ _ _ _ _ _ _ _ := ⟨rfl,rfl⟩
  select := by
    intro a b c i j r i' r' j' edge p hp p' _ _ h
    change (T.rowMap ⟨b,r⟩, i') = (T.rowMap ⟨c,r'⟩, i) at edge
    have eq := T.rowMap.injective (Prod.mk.inj edge).1
    obtain rfl : b = c := congrArg Sigma.fst eq
    change T.fee a p + T.dot b p' ≤ T.fee b (p+p') at h
    rw [← T.charge b p p', add_le_add_iff_right] at h
    obtain rfl : a = b := x_select hp b h
    exact ⟨rfl,rfl,heq_of_eq (Prod.mk.inj edge).2.symm, (Sigma.mk.inj eq).2, HEq.rfl⟩

theorem claim (k : T.Key) :
    ((1-e.s^30)^2*l e) * (T.tile k).mass ≤ (T.B k).claim := by
  change _ ≤ Nat.card (Fin (l e)) * (Nat.card Unit : ℝ) * dens (I e) (T.Rx k) *
    ∏ i, ((1-e.s^40)*T.side i)
  calc
    _ = l e * ((1-e.s^30) * ((1-e.s^30) * (T.tile k).mass)) := by ring
    _ ≤ l e * ((1-e.s^40)^Fintype.card (I e) * (dens (I e) (T.Rx k) * ∏ i, T.side i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (trim e (card_lt e)) (T.tile_mass k).2
          (mul_nonneg (trim30 e).le (T.tile k).mass_pos.le) (pow_nonneg (trim40 e).le _))
        (Nat.cast_nonneg _)
    _ = _ := by simp [Finset.prod_mul_distrib]; ring

private theorem losses :
    0 ≤ 1-10^4*q e ∧ 1-e.s^10 ≤ (1-10^4*q e)*(1-e.s^30)^2 := by
  have h : 0 ≤ 1-10^4*q e := by lcash [ssmall e] unfold [q]
  refine ⟨h, le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 1-2*e.s^30 ≤ (1-e.s^30)^2 by nlinarith only [sq_nonneg (e.s^30)]) h)⟩
  have a : 2*10^4*q e ≤ e.s^10 := by lcash [ssmall e] unfold [q]
  have b : 4*e.s^30 ≤ e.s^10 := by lcash [ssmall e]
  linarith only [a,b,mul_nonneg (show 0 ≤ q e by unfold q; positivity) (pow_nonneg e.s_pos.le 30)]

/-- Activation certificate by summing tile contributions. -/
theorem good : Good e T.fuel Z where
  range := T.range_problem
  act := by
    refine ⟨T.cert, T.valid, ?_⟩
    have ln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ ((1-10^4*q e)*(1-e.s^30)^2) * l e * (source e).mass * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right losses.2 (Nat.cast_nonneg _)) (source e).mass_pos.le) ln
      _ = (1-10^4*q e) * Real.log 2 * (((1-e.s^30)^2*l e) * (source e).mass) := by ring
      _ ≤ _ := by
        change _ ≤ (1-10^4*q e) * Real.log 2 * ∑ᶠ k, (T.B k).claim
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg losses.1 ln)
        refine (mul_le_mul_of_nonneg_left T.tiles_lower (by positivity)).trans ?_
        rw [Finset.mul_sum, finsum_eq_sum_of_fintype]
        exact Finset.sum_le_sum fun k _ => T.claim k

end Target

theorem exists_good (Z) (T : Target e Z) : ∃ Y, Good e Y Z := ⟨_, T.good⟩

end Huge
end OAI.NumberTheory.EllipticRank.Apex
