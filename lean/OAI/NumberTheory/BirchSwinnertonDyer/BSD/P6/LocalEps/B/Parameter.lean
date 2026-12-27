module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Identity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B
open Stock Filter
open scoped Topology

variable {I J : Band}


/-!
# Small cyclotomic parameters on a band

An X with valX < 1 (over the band) is a small perturbation of the Teichmüller
of its reduction; in particular it gives exact Gauss norms on
Laurent polynomials. On the core band `X₁` is still a unit,
and `X₀` is associated to ξ.
-/

open IsUltrametricDist

lemma norm_error (J : Band) (z : AInf p) :
    ‖W J z - T J (AInf.red z).val‖ ≤ q p := by
  obtain ⟨b, hb⟩ := AInf.teich_mod z
  rw [← W_teich, ← map_sub, hb, map_mul, map_natCast]
  apply (norm_mul_le ..).trans
  rw [norm_p]
  exact mul_le_of_le_one_right (q_pos p).le (W_bound ..)

lemma same_norm {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E]
    {x y : E} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← sub_add_cancel x y, norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

lemma norm_light (s : Rad) (z : AInf p) (h : q p < w s (AInf.red z).val) :
    ‖W (Band.pt s) z‖ = w s (AInf.red z).val := by
  rw [← norm_pt_T] at h ⊢
  exact same_norm ((norm_error ..).trans_lt h)

def TUnit (J : Band) (a : Tilt p) (ha : a ≠ 0) : (B p J)ˣ :=
  Units.map (T J).toMonoidHom (Units.mk0 a ha)

lemma unit_light (J : Band) (z : AInf p) (h : q p < w J.hi (AInf.red z).val) :
    IsUnit (W J z) := by
  set a := (AInf.red z).val with ea
  have ha : a ≠ 0 := by
    intro he
    rw [he, w_zero] at h
    exact (q_pos p).not_gt h
  refine ⟨Units.ofNearby (TUnit J a ha) _ ((norm_error ..).trans_lt ?_), rfl⟩
  change _ < ‖T J a⁻¹‖⁻¹
  rw [norm_T]
  simp only [w, norm_inv]
  rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le ?_ J.le),
    Real.inv_rpow (norm_nonneg a), inv_inv]
  · exact h
  · rw [one_le_inv₀ (norm_pos_iff.mpr ha)]
    exact (AInf.red z).property

lemma pone (p : Nat.Primes) : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt

lemma ppos (p : Nat.Primes) : (0 : ℝ) < p.val := zero_lt_one.trans (pone p)

lemma ptwo (p : Nat.Primes) : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le

def size (p : Nat.Primes) (a : ℝ) : ℝ := (p.val : ℝ) ^ (-a)

lemma size_pos (p : Nat.Primes) (a : ℝ) : 0 < size p a := Real.rpow_pos_of_pos (ppos p) _

lemma size_anti (p : Nat.Primes) : StrictAnti (size p) :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (pone p) (neg_lt_neg h)

lemma size_add (p : Nat.Primes) (a b : ℝ) :
    size p (a+b) = size p a * size p b := by
  rw [size, neg_add, Real.rpow_add (ppos p)]; rfl

@[simp] lemma size_zero (p : Nat.Primes) : size p 0 = 1 := by simp [size]

lemma size_small (p : Nat.Primes) {a : ℝ} (h : 0 < a) : size p a < 1 := by
  simpa using size_anti p h

lemma size_one (p : Nat.Primes) : size p 1 = q p := Real.rpow_neg_one _

lemma q_small (p : Nat.Primes) {a : ℝ} (h : a < 1) : q p < size p a := by
  rw [← size_one]
  exact size_anti p h

lemma depth_pos (p : Nat.Primes) : 0 < depth p :=
  div_pos (ppos p) (sub_pos.mpr (pone p))

lemma valX_pos (p : Nat.Primes) (s : Rad) (n : ℕ) : 0 < valX p s n :=
  div_pos (mul_pos s.2 (depth_pos p)) (pow_pos (ppos p) n)

lemma w_d (p : Nat.Primes) (s : Rad) (n : ℕ) :
    w s (AInf.red (AInf.d p (1-n))).val = radX p s n := by
  rw [w, norm_of_v (AInf.valp_red_d ..), ← Real.rpow_mul (ppos p).le,
    zpow_sub₀ (ppos p).ne', zpow_one, zpow_natCast]
  unfold radX valX depth
  congr 1
  ring

lemma isUnit_X_impl (n : ℕ) (h : valX p J.hi n < 1) : IsUnit (X p J n) :=
  unit_light _ _ (by rw [w_d]; exact q_small p h)

lemma norm_X_impl (s : Rad) (n : ℕ) (h : valX p s n < 1) :
    ‖X p (Band.pt s) n‖ = radX p s n := by
  rw [X, norm_light, w_d]
  rw [w_d]
  exact q_small p h

lemma norm_pt_X_small (p : Nat.Primes) (s : Rad) (n : ℕ) :
    ‖X p (Band.pt s) n‖ < 1 := by
  rw [X, norm_pt_W, Stock.g_eq, w_d]
  exact max_lt (size_small p (valX_pos ..))
    ((mul_le_of_le_one_right (q_pos p).le (Stock.g_bound ..)).trans_lt (q_lt_one p))

lemma norm_X_small (p : Nat.Primes) (J : Band) (n : ℕ) :
    ‖X p J n‖ < 1 := by
  rw [norm_boundary, res_X, res_X]
  exact max_lt (norm_pt_X_small ..) (norm_pt_X_small ..)

section powers

variable {E : Type*} [NormedCommRing E] [NormOneClass E]
  [NormMulClass E] [IsUltrametricDist E]

omit [IsUltrametricDist E] in
lemma norm_zpow_unit (u : Eˣ) (i : ℤ) :
    ‖(u ^ i).val‖ = ‖u.val‖ ^ i := by
  let f : Eˣ →* ℝ := ⟨⟨fun z => ‖z.val‖, norm_one⟩, fun x y => norm_mul ..⟩
  exact map_zpow f u i

omit [NormOneClass E] [NormMulClass E] in
lemma near_lt {x y : E} {r : ℝ} (h : ‖y-x‖ < r) : ‖x‖ < r ↔ ‖y‖ < r := by
  constructor
  · intro hx
    rw [← sub_add_cancel y x]
    exact (norm_add_le_max ..).trans_lt (max_lt h hx)
  · intro hy
    rw [← sub_add_cancel x y]
    rw [norm_sub_rev] at h
    exact (norm_add_le_max ..).trans_lt (max_lt h hy)

lemma near_powers (u v : Eˣ) (h : ‖u.val - v.val‖ < ‖v.val‖) (i : ℤ) :
    ‖(u ^ i).val - (v ^ i).val‖ < ‖(v ^ i).val‖ := by
  have hp := (norm_nonneg _).trans_lt h
  induction i using int_induction with
  | h => simp
  | hs i =>
    simp only [zpow_add, zpow_one, Units.val_mul]
    set x := (u ^ i).val
    set y := (v ^ i).val
    have hy : 0 < ‖y‖ := by rw [show ‖y‖ = _ from norm_zpow_unit v i]; positivity
    rw [norm_mul y, ← mul_lt_mul_iff_left₀ hp, ← same_norm h, ← norm_mul, same_norm h]
    have he : ((x*u.val - y*v.val) - (x-y)*u.val) = y*(u.val-v.val) := by ring
    exact near_lt (by rw [he, norm_mul]; exact mul_lt_mul_of_pos_left h hy)
end powers

lemma TUnit_power (J : Band) (a : Tilt p) (ha : a ≠ 0) (i : ℤ) :
    (TUnit J a ha ^ i).val = T J (a ^ i) := by
  rw [TUnit, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]
  rfl

section sums

variable {E ι : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]

lemma finite_le (S : Finset ι) (x : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ S, ‖x i‖ ≤ r) : ‖∑ i ∈ S, x i‖ ≤ r := by
  classical
  induction S using Finset.induction with
  | empty => simpa
  | insert a S hS ih =>
    rw [Finset.sum_insert hS]
    rw [Finset.forall_mem_insert] at h
    exact (norm_add_le_max ..).trans (max_le h.1 (ih h.2))

lemma finite_lt (S : Finset ι) (x : ι → E) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ S, ‖x i‖ < r) : ‖∑ i ∈ S, x i‖ < r := by
  classical
  induction S using Finset.induction with
  | empty => simpa
  | insert a S hS ih =>
    rw [Finset.sum_insert hS]
    rw [Finset.forall_mem_insert] at h
    exact (norm_add_le_max ..).trans_lt (max_lt h.1 (ih h.2))

end sums

lemma gauss_X_impl (s : Rad) (n : ℕ) (h : valX p s n < 1)
    (u : (B p (Band.pt s))ˣ) (hu : u.val = X p (Band.pt s) n)
    (S : Finset ℤ) (a : ℤ → ℚ_[p]) (r : ℝ) :
    ‖∑ i ∈ S, a i • (u ^ i).val‖ ≤ r ↔
      0 ≤ r ∧ ∀ i ∈ S, ‖a i‖ * radX p s n ^ i ≤ r := by
  have hu' : ‖u.val‖ = radX p s n := by rw [hu, norm_X_impl _ _ h]
  refine ⟨fun H => ?_, fun H => finite_le _ _ H.1 fun i hi =>
    by rw [norm_smul, norm_zpow_unit, hu']; exact H.2 i hi⟩
  have hr := (norm_nonneg _).trans H
  refine ⟨hr, ?_⟩
  let b := (AInf.red (AInf.d p (1-n))).val
  have hw : w s b = radX p s n := w_d ..
  have hw' : q p < w s b := by rw [hw]; exact q_small p h
  have hb : b ≠ 0 := by
    intro he; rw [he, w_zero] at hw'; exact (q_pos p).not_gt hw'
  let v := TUnit (Band.pt s) b hb
  have hv : ‖v.val‖ = w s b := norm_pt_T ..
  have he : ‖u.val - v.val‖ < ‖v.val‖ := by
    rw [hu, hv]
    exact (norm_error ..).trans_lt hw'
  have hsmall : radX p s n < 1 := size_small p (valX_pos ..)
  let z := ∑ i ∈ S, a i • (v ^ i).val
  have hz : ∀ i ∈ S, ‖a i‖ * ‖(v ^ i).val‖ ≤ ‖z‖ := by
    simp only [z, v, TUnit_power, ← norm_smul]
    apply norm_le_sum
    intro i _ j _ _ hij
    rw [norm_zpow, norm_zpow] at hij
    have hh : ‖b‖ < 1 := by
      by_contra! hn
      rw [← hw] at hsmall
      exact hsmall.not_ge (Real.one_le_rpow hn s.property.le)
    exact (zpow_right_strictAnti₀ (norm_pos_iff.mpr hb) hh).injective hij
  intro i hi
  rw [← hw, ← hv, ← norm_zpow_unit]
  apply (hz i hi).trans
  by_contra! hn
  have hn' := hr.trans_lt hn
  refine hn.not_ge ((same_norm ?_).symm.le.trans H)
  unfold z
  rw [← Finset.sum_sub_distrib]
  refine finite_lt _ _ hn' fun j hj => ?_
  rw [← smul_sub, norm_smul]
  by_cases ha : a j = 0
  · simpa only [ha, norm_zero, zero_mul]
  exact (mul_lt_mul_of_pos_left (near_powers u v he j) (norm_pos_iff.mpr ha)).trans_le (hz j hj)

lemma smaller_W (J : Band) (a b : AInf p) (h : a ∣ b) :
    ‖W J b‖ ≤ ‖W J a‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (W_bound ..))

lemma w_xi (p : Nat.Primes) (s : Rad) (i : ℤ) :
    w s (AInf.red (AInf.xi p i)).val = size p (s.val * (p.val : ℝ)^i) := by
  rw [w, norm_of_v (AInf.valp_red_xi ..), ← Real.rpow_mul (ppos p).le,
    neg_mul, mul_comm (_ ^ i)]
  rfl

def leg (p : Nat.Primes) (J : Band) : B p J := W J (AInf.xi p 0)

lemma res_leg (h : J ≤ I) : res h (leg p I) = leg p J := res_W ..

lemma norm_leg (p : Nat.Primes) (s : Rad) :
    ‖leg p (Band.pt s)‖ = max (size p s.val) (q p) := by
  unfold leg
  rcases le_or_gt (q p) (size p s.val) with h|h
  · rw [norm_pt_W, g_eq, w_xi, zpow_zero, mul_one,
      max_eq_left h]
    exact max_eq_left ((mul_le_of_le_one_right (q_pos p).le (g_bound ..)).trans h)
  have ha := AInf.associated_xi_zero p
  rw [max_eq_right h.le, (smaller_W (Band.pt s) _ _ ha.symm.dvd).antisymm
    (smaller_W _ _ _ ha.dvd), AInf.z, map_sub, W_teich, map_natCast]
  have hb : ‖T (Band.pt s) (pFlat p).val‖ = size p s.val := by
    rw [norm_pt_T, w, norm_flat, q, size, Real.rpow_neg (ppos p).le,
      Real.inv_rpow (ppos p).le]
  rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm, norm_neg, norm_p, hb, max_eq_right h.le]
  rw [hb, norm_neg, norm_p]
  exact h.ne

lemma unit_leg (p : Nat.Primes) (J : Band) (h : J.hi.val < 1) :
    IsUnit (leg p J) :=
  unit_light _ _ (by rw [w_xi, zpow_zero, mul_one]; exact q_small p h)

lemma X_zero (p : Nat.Primes) (J : Band) :
    X p J 0 = X p J 1 * leg p J := by
  simp [X, leg, ← map_mul, AInf.d_mul_xi]

lemma X_one (p : Nat.Primes) (J : Band) :
    X p J 1 = X p J 2 * W J (AInf.xi p (-1)) := by
  unfold X
  norm_num
  rw [← map_mul, AInf.d_mul_xi]
  norm_num

lemma small_outer (p : Nat.Primes) {s : Rad} (h : s ≤ (Band.core p).hi) :
    s.val * (p.val : ℝ)^(-1 : ℤ) < 1 := by
  rw [zpow_neg_one, ← div_eq_mul_inv, div_lt_one (ppos p)]
  change s.val ≤ p.val * (3/4 : ℝ) at h
  linarith [ppos p]

lemma small_two (p : Nat.Primes) {s : Rad} (h : s ≤ (Band.core p).hi) :
    valX p s 2 < 1 := by
  have hp := ppos p
  have hp' := sub_pos.mpr (pone p)
  rw [show valX p s 2 = (s.val * (p.val : ℝ)^(-1 : ℤ)) / (p.val - (1:ℝ)) by
    rw [valX, depth, zpow_neg_one]; field_simp, div_lt_one hp']
  exact (small_outer p h).trans_le (by linarith [ptwo p])

lemma unit_X_one (p : Nat.Primes) (J : Band) (h : J.hi ≤ (Band.core p).hi) :
    IsUnit (X p J 1) := by
  rw [X_one]
  exact (isUnit_X_impl 2 (small_two p h)).mul (unit_light _ _ (by
    rw [w_xi]; exact q_small p (small_outer p h)))

lemma norm_X_one (p : Nat.Primes) (s : Rad) (h : s ≤ (Band.core p).hi) :
    ‖X p (Band.pt s) 1‖ = size p (s.val / (p.val - (1:ℝ))) := by
  rw [X_one, norm_mul, norm_X_impl s 2 (small_two p h), norm_light, w_xi]
  · change size p (valX p s 2) * _ = _
    have hp := ppos p
    have hp' := sub_pos.mpr (pone p)
    rw [← size_add, valX, depth, zpow_neg_one]
    congr 1
    field_simp
    ring
  · rw [w_xi]
    exact q_small p (small_outer p h)

lemma norm_X_left (p : Nat.Primes) (s : Rad) (h : s ≤ (Band.core p).hi)
    (hs : s.val < 1) :
    ‖X p (Band.pt s) 0‖ = size p (s.val * depth p) := by
  rw [X_zero, norm_mul, norm_X_one p s h, norm_leg,
    max_eq_left (q_small p hs).le, ← size_add, depth]
  have hp := sub_pos.mpr (pone p)
  congr 1
  field_simp
  ring

lemma core_small (p : Nat.Primes) :
    ‖X p (Band.core p) 0‖ < size p (1 / (p.val - (1:ℝ))) := by
  rw [norm_boundary, res_X, res_X,
    norm_X_left p _ (Band.core p).le (by change (3/4:ℝ) < 1; norm_num),
    X_zero, norm_mul, norm_X_one p _ le_rfl]
  have hp := sub_pos.mpr (pone p)
  have hh : 1 < p.val * (3/4:ℝ) := by linarith [ptwo p]
  apply max_lt
  · apply size_anti p
    rw [depth, ← mul_div_assoc, div_lt_div_iff_of_pos_right hp, mul_comm]
    exact hh
  · refine (mul_le_of_le_one_right (size_pos ..).le (W_bound ..)).trans_lt (size_anti p ?_)
    rw [div_lt_div_iff_of_pos_right hp]
    exact hh

/-! ## The logarithmic period on a band -/

def coeff (p : Nat.Primes) (n : ℕ) : ℚ_[p] := ((n:ℚ_[p])+1)⁻¹

lemma coeff_max (p : Nat.Primes) (n : ℕ) :
    ∃ e : ℕ, ‖coeff p n‖ = (p.val : ℝ)^e ∧ (p.val : ℝ)^e ≤ n+1 := by
  refine ⟨padicValNat p (n+1), ?_, ?_⟩
  · rw [coeff, norm_inv, ← Nat.cast_add_one,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega)),
      Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  · exact_mod_cast Nat.le_of_dvd (Nat.zero_lt_succ n) (pow_padicValNat_dvd)

lemma coeff_lt (p : Nat.Primes) {r : ℝ} (h : 0 ≤ r) (hr : r < size p (1/(p.val - (1:ℝ))))
    (n : ℕ) (hn : n ≠ 0) :
    ‖coeff p n‖ * r ^ n < 1 := by
  obtain ⟨e, he, hh⟩ := coeff_max p n
  rw [he]
  apply (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr h hn) (pow_pos (ppos p) e)).trans_le
  rw [size, ← Real.rpow_mul_natCast (ppos p).le, ← Real.rpow_natCast _ e,
    ← Real.rpow_add (ppos p), ← Real.rpow_zero (p.val : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (pone p).le
  rw [Real.rpow_zero]
  have hb := one_add_mul_le_pow (show -2 ≤ (p.val : ℝ)-1 by linarith [pone p]) e
  rw [add_sub_cancel] at hb
  have hp := sub_pos.mpr (pone p)
  field_simp
  linarith

def ratio (p : Nat.Primes) (J : Band) : B p J :=
  ∑' n, coeff p n • (-X p J 0) ^ n

lemma ratio_sum (p : Nat.Primes) (J : Band) :
    HasSum (fun n => coeff p n • (-X p J 0) ^ n) (ratio p J) := by
  let r := ‖X p J 0‖
  have hr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_X_small ..
  apply Summable.hasSum
  apply ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_geometric_of_norm_lt_one hr)).of_norm_bounded
  intro n
  rw [norm_smul, pow_one, ← add_one_mul]
  obtain ⟨_, he, hh⟩ := coeff_max p n
  rw [← he] at hh
  exact mul_le_mul hh ((_root_.norm_pow_le ..).trans (by rw [norm_neg]))
    (norm_nonneg _) (by positivity)

lemma logarithm_sum (p : Nat.Primes) (J : Band) :
    HasSum (fun n => coeff p n • (-X p J 0) ^ (n+1)) (-(ratio p J * X p J 0)) := by
  rw [← mul_neg]
  simp only [pow_succ, ← smul_mul_assoc]
  exact (ratio_sum p J).mul_right _

lemma t_factor (p : Nat.Primes) (J : Band) :
    t p J = ratio p J * X p J 0 := by
  unfold t
  exact neg_eq_iff_eq_neg.mpr (logarithm_sum p J).tsum_eq

lemma t_sum (p : Nat.Primes) (J : Band) :
    HasSum (fun n => -(coeff p n • (-X p J 0) ^ (n+1))) (t p J) := by
  simpa [t_factor] using (logarithm_sum p J).neg

lemma res_t_all (h : J ≤ I) : res h (t p I) = t p J := by
  have hh := (t_sum p I).map _ (continuous_res h)
  simp only [Function.comp_def, map_neg, map_smul, map_pow, res_X] at hh
  exact hh.unique (t_sum p J)

lemma ratio_near (h : J ≤ Band.core p) : ‖ratio p J - 1‖ < 1 := by
  have hr : ‖X p J 0‖ < size p (1 / (p.val - (1:ℝ))) := by
    rw [← res_X h]
    exact (norm_res ..).trans_lt (core_small p)
  have hs : HasSum (fun n => coeff p (n+1) • (-X p J 0) ^ (n+1)) (ratio p J - 1) := by
    apply (hasSum_nat_add_iff (f:=fun n => coeff p n • (-X p J 0)^n) 1).mpr
    simpa [coeff] using ratio_sum p J
  rw [← mem_ball_zero_iff]
  apply (isClosed_ball ..).mem_of_tendsto hs
  filter_upwards with S
  rw [mem_ball_zero_iff]
  refine finite_lt _ _ zero_lt_one fun n _ => ?_
  rw [norm_smul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (_root_.norm_pow_le ..) (norm_nonneg _))
  rw [norm_neg]
  exact coeff_lt p (norm_nonneg _) hr _ (by omega)

lemma norm_ratio (h : J ≤ Band.core p) : ‖ratio p J‖ = 1 := by
  rw [same_norm (y:=1), norm_one]
  rw [norm_one]
  exact ratio_near h

lemma unit_ratio (h : J ≤ Band.core p) : IsUnit (ratio p J) :=
  ⟨Units.ofNearby 1 (ratio p J) (by simpa using ratio_near h), rfl⟩

lemma t_assoc (h : J ≤ Band.core p) : Associated (leg p J) (t p J) := by
  obtain ⟨u, hu⟩ := (unit_ratio h).mul (unit_X_one p J h.2)
  exact ⟨u, by rw [hu, t_factor, X_zero, mul_comm, mul_assoc]⟩

lemma res_t_impl (h : J ≤ Band.core p) : res h (t p (Band.core p)) = t p J := by
  exact res_t_all h

lemma unit_t_impl (s : Rad) (h : Band.pt s ≤ Band.core p) (hs : s.val < 1) :
    IsUnit (t p (Band.pt s)) := by
  exact (t_assoc h).isUnit_iff.mp (unit_leg p _ hs)

lemma norm_t_impl (s : Rad) (h : Band.pt s ≤ Band.core p) (hs : s.val < 1) :
    ‖t p (Band.pt s)‖ = (p.val : ℝ)^(-(s.val * depth p)) := by
  rw [t_factor, norm_mul, norm_ratio h, one_mul, norm_X_left p s h.2 hs]
  rfl

lemma nt (p : Nat.Primes) (J : Band) : Nontrivial (B p J) :=
  ⟨1, 0, norm_ne_zero_iff.mp (by rw [norm_one]; exact one_ne_zero)⟩

lemma nzd (p : Nat.Primes) (J : Band) : NoZeroDivisors (B p J) := by
  constructor
  intro x y h
  have hh : ‖res J.pt_lo x * res J.pt_lo y‖ = 0 := by
    rw [← map_mul, h, map_zero, norm_zero]
  rwa [norm_mul, mul_eq_zero, norm_eq_zero, norm_eq_zero,
    (res_injective_impl J.pt_lo).eq_iff' (map_zero _),
    (res_injective_impl J.pt_lo).eq_iff' (map_zero _)] at hh

attribute [local instance] nt

lemma t_ne_zero_impl (p : Nat.Primes) : t p (Band.core p) ≠ 0 := by
  intro he
  have hu := unit_t_impl _ (Band.core p).pt_lo (by change (3/4:ℝ) < 1; norm_num)
  rw [← res_t_all (Band.core p).pt_lo, he, map_zero] at hu
  exact not_isUnit_zero hu

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
