module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Residue

/-!
# Scalar representation after annulus widening
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S
open Filter Topology

variable {p : Nat.Primes} {I J : Band} {n : ℕ}

private theorem decay (a : ℤ → ℚ_[p]) {r s t : ℝ} (hr : 0 < r) (hs : r < s) (ht : s < t)
    (lo : ∃ C, ∀ i, ‖a i‖ ≤ C * r^(-i))
    (hi : ∃ C, ∀ i, ‖a i‖ ≤ C * t^(-i)) :
    Summable (fun i => ‖a i‖ * s^i) := by
  have hs' := hr.trans hs
  have ht' := hs'.trans ht
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · obtain ⟨C,h⟩ := hi
    refine ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ht').mpr ht)).mul_left C).of_norm_bounded fun i => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (h _) (by positivity)).trans_eq (by
      rw [zpow_neg,zpow_natCast,zpow_natCast,div_pow]; ring)
  · obtain ⟨C,h⟩ := lo
    refine ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hs').mpr hs)).mul_left C).of_norm_bounded fun i => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (h _) (by positivity)).trans_eq (by
      rw [neg_neg,zpow_neg,zpow_natCast,zpow_natCast,div_pow]; ring)

private theorem rad_strict {a b : Rad} (e : a < b) :
    B.radX p b n < B.radX p a n :=
  Real.rpow_lt_rpow_of_exponent_lt (Ready.p1 p) (neg_lt_neg <| by
    have P := one_pos.trans (Ready.p1 p)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right e (Ready.depth p)) (by positivity))

private noncomputable def coeff (n : ℕ) (L : S p J →L[ℚ_[p]] ℚ_[p]) (i : ℤ) : ℚ_[p] :=
  L (mon p J n (-1-i) * (1 + X p J n))

private theorem bound (h : Ready p J n) {L : S p J →L[ℚ_[p]] ℚ_[p]} {s : Rad}
    (e : Band.pt s ≤ J)
    (hl : ∃ F : S p (Band.pt s) →L[ℚ_[p]] ℚ_[p], ∀ x, L x = F (res e x)) :
    ∃ C, ∀ i, ‖coeff n L i‖ ≤ C * B.radX p s n ^ (-i) := by
  obtain ⟨F,hF⟩ := hl
  refine ⟨‖F‖ * B.radX p s n ^ (-1:ℤ), fun i => ?_⟩
  rw [coeff,hF,map_mul,res_mon h,map_add,map_one,res_X,← Y_eq (h.sub e), mul_comm (mon ..)]
  exact (F.le_opNorm _).trans_eq (by
    rw [norm_Y_mul (h.sub e), norm_mon_pt (h.sub e), sub_eq_add_neg,
      zpow_add₀ (Ready.rad_pos ..).ne', mul_assoc])

variable (h : Ready p J n) (e : I ≤ J) (lo : J.lo < I.lo) (hi : I.hi < J.hi)
  (L : S p J →L[ℚ_[p]] ℚ_[p])
  (left : ∃ F : S p (Band.pt J.lo) →L[ℚ_[p]] ℚ_[p], ∀ x, L x = F (res J.pt_lo x))
  (right : ∃ F : S p (Band.pt J.hi) →L[ℚ_[p]] ℚ_[p], ∀ x, L x = F (res J.pt_hi x))

include h e lo hi left right in
private theorem converge : Summable (fun i => coeff n L i • mon p I n i) := by
  have a := decay _ (Ready.rad_pos ..) (rad_strict (I.le.trans_lt hi)) (rad_strict lo)
    (bound h _ right) (bound h _ left)
  have b := decay _ (Ready.rad_pos ..) (rad_strict hi) (rad_strict (lo.trans_le I.le))
    (bound h _ right) (bound h _ left)
  refine (a.add b).of_norm_bounded fun i => (norm_smul_le ..).trans ?_
  rw [norm_mon (h.sub e)]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact max_le (le_add_of_nonneg_right (zpow_nonneg (Ready.rad_pos ..).le _))
    (le_add_of_nonneg_left (zpow_nonneg (Ready.rad_pos ..).le _))

include h lo hi left right in
/-- A functional controlled at each wide end, killing the high tail, is
represented on an inner annulus by residue. -/
theorem witness
    (split : ∀ x, ∃ y ∈ level p J n, ∀ z ∈ level p J n, residue (z * (x-y)) = 0)
    (kill : ∀ x, (∀ z ∈ level p J n, residue (z*x) = 0) → L x = 0) :
    ∃ y, ∀ x, residue (res e x * y) = L x := by
  obtain ⟨y,hy⟩ := converge h e lo hi L left right
  have sum (x : S p J) :
      HasSum (fun i => coeff n L i * residue (mon p J n i * x))
        (residue (res e x * y)) := by
    refine ((hy.mul_left (res e x)).map residue residue.continuous).congr_fun fun i => ?_
    rw [Function.comp_apply, mul_smul_comm, map_smul, ← res_mon h e,
      ← map_mul, residue_res, mul_comm x, smul_eq_mul]
  have good : ∀ x ∈ level p J n, residue (res e x * y) = L x := by
    refine level_indY h (isClosed_eq (residue.continuous.comp
      ((continuous_res e).mul (continuous_const (y := y)))) L.continuous) ?_ ?_ ?_
    · intro i
      refine (sum _).unique ((hasSum_ite_eq (-1-i) _).congr_fun ?_)
      intro j
      rw [← mul_assoc, ← mon_add, residue_mon h]
      by_cases eq : j = -1-i
      · rw [_root_.ite_eq_left eq, _root_.ite_eq_left (by omega), mul_one, coeff, eq, sub_sub_cancel]
      · rw [_root_.ite_eq_right eq, _root_.ite_eq_right (by omega), mul_zero]
    · intro a b ha hb; rw [map_add,add_mul,map_add,map_add,ha,hb]
    · intro a z hz; rw [map_smul,smul_mul_assoc,map_smul,map_smul,hz]
  refine ⟨y, fun x => ?_⟩
  obtain ⟨z,hz,orth⟩ := split x
  rw [← sub_add_cancel x z, map_add, add_mul, map_add, map_add, good z hz, kill _ orth]
  refine congrArg (· + L z) ((sum _).unique (hasSum_zero.congr_fun fun i => ?_))
  rw [orth _ (mon_mem n i), mul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S
