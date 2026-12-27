module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Shadow

/-!
# Tangent payments

On a trial extension of an optimizer path, boost a leg by adding a
target from the probe at scale c. (We do this formally for *any*
target, not just the actual legal moves.) Take the first-order response
of signed heat along each shadow cut. Slotwise monotonicity is retained.

The aggregate potential is supermodular, while monotonicity works
leg-by-leg. This distinction matters: we don't claim individual payment
is supermodular.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

open Real (exp)

variable {s : Setup} {p : s.Path} {c : ℝ}

namespace Path

/-- Absolute step. -/
def u (p : s.Path) (c : ℝ) (n : ℕ) := p.t n * c

variable (p)

lemma up (hc : 0 < c) (n) : 0 < p.u c n := mul_pos (p.tp n) hc

lemma u_lim (c) : Tendsto (p.u c) cold (𝓝 0) := by
  unfold u
  simpa using p.cool.mul_const c

lemma exp_lim (a c z : ℝ) :
    Tendsto (fun n => exp (a * (p.u c n * z))) cold (𝓝 1) := by
  simpa using (((p.u_lim c).mul_const z).const_mul a).rexp

end Path

def coeff₂ (m z : ℝ) :=
  if m = 0 then z^2/2 else (exp (m*z) - 1 - m*z)/m^2

def coeff₁ (m z : ℝ) := z + m * coeff₂ m z

lemma exp_coeff (m z) : exp (m*z) = 1 + m * coeff₁ m z := by
  by_cases h : m = 0
  · simp [h]
  rw [coeff₁, coeff₂, _root_.ite_eq_right h]
  field_simp
  ring

private lemma coeff₂_err {m z : ℝ} (hz : |m*z| ≤ 1) :
    |coeff₂ m z - z^2/2| ≤ |m| * |z|^3*(4/18) := by
  by_cases h : m = 0
  · simp [coeff₂, h]
  have he := Real.exp_bound hz (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero h)
  calc
    _ = |exp (m*z) - (1 + m*z + (m*z)^2/2)| := by
      rw [←abs_of_nonneg (sq_nonneg m), ←abs_mul]
      congr 1
      rw [exp_coeff, coeff₁]; ring
    _ ≤ _ := he.trans (by
      rw [←sq_abs m]
      exact le_of_eq (by ring))

lemma Path.coeff₂_lim (p : s.Path) (a c z : ℝ) :
    Tendsto (fun n => coeff₂ (a*p.u c n) z) cold (𝓝 (z^2/2)) := by
  have hm : Tendsto (fun n => a*p.u c n) cold (𝓝 0) := by
    simpa using (p.u_lim c).const_mul a
  have h := (hm.abs.mul_const (|z|^3)).mul_const (4/18)
  simp only [abs_zero, zero_mul] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [(hm.mul_const z).abs.eventually_le_const (show |0*z| < 1 by simp)]
    with n hn
  exact coeff₂_err hn

lemma Path.coeff₁_lim (p : s.Path) (a c z : ℝ) :
    Tendsto (fun n => coeff₁ (a*p.u c n) z) cold (𝓝 z) := by
  unfold coeff₁
  simpa using (tendsto_const_nhds (x := z)).add (((p.u_lim c).const_mul a).mul
    (p.coeff₂_lim a c z))

namespace Trial

variable (e : Trial p)

abbrev arm (c : ℝ) (n : ℕ) (T : Option s.I → SimpleScore s.probe.L) : s.Board :=
  (p.B n).append (e.U n) (e.R n) (p.u c n) T

def boost (l : Option s.I) (c : ℝ) (n) (T : SimpleScore s.probe.L) :=
  (e.R n).sum ((p.B n).X l) (T.scale (p.u c n))

variable (l : Option s.I)

def due (c : ℝ) (n) (T : SimpleScore s.probe.L) (x) :=
  (e.boost l c n T).localLaw (e.U n).vol x (s.ψ l)

lemma arm_X (c n T) : (e.arm c n T).X l = e.boost l c n (T l) := rfl

lemma arm_D (c n T x) : (e.arm c n T).D l x = e.due l c n (T l) x := rfl

lemma boost_zero (c n) : e.boost l c n 0 = (e.q.B n).X l := by
  rw [boost, zero_scale, Rect.sum_zero]

lemma due_zero (c n x) : e.due l c n 0 x = (e.q.B n).D l x := by
  rw [due, boost_zero]; rfl

def den (c : ℝ) (n) := (e.q.B n).d * p.u c n

lemma den_pos (hc : 0 < c) (n) : 0 < e.den c n :=
  mul_pos (e.q.B n).d_pos (p.up hc n)

def fee (c : ℝ) (n) (T : SimpleScore s.probe.L) (x) :=
  (e.due l c n T x - (e.q.B n).D l x) / e.den c n

@[simp] lemma fee_zero (c n x) : e.fee l c n 0 x = 0 := by
  simp [fee, due_zero]

@[simp] lemma fee_bot (c n T) : e.fee l c n T ⊥ = 0 := by
  rw [fee, Board.D_bot, due, localLaw_bot]
  simp

lemma fee_incr_of_due (hc : 0 < c) {n T T' x y}
    (h : e.due l c n T y - e.due l c n T x ≤
      e.due l c n T' y - e.due l c n T' x) :
    e.fee l c n T y - e.fee l c n T x ≤ e.fee l c n T' y - e.fee l c n T' x := by
  unfold fee
  linear_combination (div_le_div_of_nonneg_right h (e.den_pos hc n).le)

lemma fee_incr (hc : 0 < c) {n T T' x y} (h : T ≤ T') (h' : x ≤ y) :
    e.fee l c n T y - e.fee l c n T x ≤ e.fee l c n T' y - e.fee l c n T' x :=
  e.fee_incr_of_due l hc
    (localLaw_incr_le (e.U n).full.vol ((e.R n).sum_mono le_rfl (scale_mono _ h))
      (s.ψ_mono l) h')

lemma fee_le (hc : 0 < c) {T T'} (h : T ≤ T') (n x) :
    e.fee l c n T x ≤ e.fee l c n T' x := by
  simpa using e.fee_incr l hc h (bot_le (a := x))

/-- Translation of the fresh target. -/
lemma boost_shift (hc : 0 < c) (n T z) :
    e.boost l c n (T.shift z) = (e.boost l c n T).shift (p.u c n*z) := by
  rw [boost, boost, ←add_const, scale_add, scale_const (p.up hc n).le, add_const]
  simp [Rect.sum, add_shift]

lemma due_shift (hc : 0 < c) (n T z x) :
    e.due l c n (T.shift z) x =
      exp (s.a l * (p.u c n*z)) * e.due l c n T x := by
  rw [due, e.boost_shift l hc, localLaw_shift, FiniteLaw.map_apply, due,
    ←FiniteLaw.eval_const_mul]
  exact FiniteLaw.eval_congr _ fun y => by rw [ψ, φ_add, ψ, mul_div_assoc]

private lemma fee_alg (a u z v m d : ℝ) (ha : a ≠ 0) (hu : u ≠ 0) (hd : d ≠ 0) :
    (exp (a*(u*z))*v - m/a)/(d*u) =
      exp (a*(u*z))*((v-m/a)/(d*u)) + coeff₁ (a*u) z * (m/d) := by
  rw [←mul_assoc, exp_coeff]
  field_simp
  ring

lemma fee_shift (hc : 0 < c) (n T z x) :
    e.fee l c n (T.shift z) x =
      exp (s.a l * (p.u c n*z)) * e.fee l c n T x +
      coeff₁ (s.a l*p.u c n) z * ((e.q.B n).μ l x / (e.q.B n).d) := by
  rw [fee, e.due_shift l hc, fee, Board.D_eq]
  exact fee_alg _ _ _ _ _ _ (s.a_ne l) (p.up hc n).ne' (e.q.B n).d_pos.ne'

lemma fee_const_lim (hc : 0 < c) (z) (x : e.q.Raw) :
    Tendsto (fun n => e.fee l c n (const z) (x n)) cold (𝓝 (z * e.q.rawVol l x)) := by
  refine ((p.coeff₁_lim (s.a l) c z).mul (e.q.rawVol_lim l x)).congr fun n => ?_
  rw [←zero_shift, e.fee_shift l hc, fee_zero, mul_zero, zero_add]

def rawPay (c) (T : SimpleScore s.probe.L) (x : e.q.Raw) :=
  cold.limUnder (fun n => e.fee l c n T (x n))

lemma rawPay_lim (hc : 0 < c) (T) (x : e.q.Raw) :
    Tendsto (fun n => e.fee l c n T (x n)) cold (𝓝 (e.rawPay l c T x)) := by
  obtain ⟨a, b, h1, h2⟩ := T.bounded
  exact cold_tendsto (e.fee_const_lim l hc a x) (e.fee_const_lim l hc b x)
    (fun _ => e.fee_le l hc h1 _ _) (fun _ => e.fee_le l hc h2 _ _)

/-- Leg payment on the shadow, at a probe target. -/
def pay (c) (T : SimpleScore s.probe.L) (x : e.q.Shadow) :=
  e.rawPay l c T x.1

lemma pay_lim (hc : 0 < c) (T x) :
    Tendsto (fun n => e.fee l c n T (e.q.eval n x)) cold (𝓝 (e.pay l c T x)) :=
  e.rawPay_lim l hc ..

lemma pay_bot (hc : 0 < c) (T) : e.pay l c T ⊥ = 0 :=
  cold_eq (e.pay_lim l hc T ⊥) tendsto_const_nhds fun _ => e.fee_bot ..

lemma pay_zero (hc : 0 < c) (x) : e.pay l c 0 x = 0 :=
  cold_eq (e.pay_lim l hc 0 x) tendsto_const_nhds fun _ => e.fee_zero ..

lemma pay_const (hc : 0 < c) (z x) :
    e.pay l c (const z) x = z * e.q.ν l x :=
  tendsto_nhds_unique (e.pay_lim l hc _ x) (e.fee_const_lim l hc z _)

lemma pay_shift (hc : 0 < c) (T z x) :
    e.pay l c (T.shift z) x = e.pay l c T x + z * e.q.ν l x := by
  rw [← one_mul (e.pay l c T x)]
  refine cold_eq (e.pay_lim l hc (T.shift z) x)
    (((p.exp_lim (s.a l) c z).mul (e.pay_lim l hc T x)).add
      ((p.coeff₁_lim (s.a l) c z).mul (e.q.ν_lim l x))) ?_
  intro n
  exact e.fee_shift l hc ..

lemma pay_incr_of_due (hc : 0 < c) {T T' x y}
    (h : ∀ n, e.due l c n T (e.q.eval n y) - e.due l c n T (e.q.eval n x) ≤
      e.due l c n T' (e.q.eval n y) - e.due l c n T' (e.q.eval n x)) :
    e.pay l c T y - e.pay l c T x ≤ e.pay l c T' y - e.pay l c T' x := by
  refine le_of_tendsto_of_tendsto' ((e.pay_lim l hc T y).sub (e.pay_lim l hc T x))
    ((e.pay_lim l hc T' y).sub (e.pay_lim l hc T' x)) ?_
  exact fun n => e.fee_incr_of_due l hc (h n)

lemma pay_incr (hc : 0 < c) {T T' x y} (h : T ≤ T') (h' : x ≤ y) :
    e.pay l c T y - e.pay l c T x ≤ e.pay l c T' y - e.pay l c T' x :=
  le_of_tendsto_of_tendsto' ((e.pay_lim l hc T y).sub (e.pay_lim l hc T x))
    ((e.pay_lim l hc T' y).sub (e.pay_lim l hc T' x))
    fun n => e.fee_incr l hc h (e.q.eval_mono n h')

lemma pay_le (hc : 0 < c) {T T'} (h : T ≤ T') (x) :
    e.pay l c T x ≤ e.pay l c T' x :=
  le_of_tendsto_of_tendsto' (e.pay_lim l hc T x) (e.pay_lim l hc T' x) fun _ => e.fee_le l hc h ..

lemma pay_mono (hc : 0 < c) {T} (h : 0 ≤ T) : Monotone (e.pay l c T) := by
  intro x y h'
  simpa [e.pay_zero l hc] using e.pay_incr l hc h h'

lemma pay_inc_le (hc : 0 < c) {T z} (h : T ≤ const z) {x y} (h' : x ≤ y) :
    e.pay l c T y - e.pay l c T x ≤ z * (e.q.ν l y - e.q.ν l x) := by
  simpa [e.pay_const l hc, mul_sub] using e.pay_incr l hc h h'

/-- Scaling along a temperature ray. -/
lemma boost_scale (hc : 0 < c) {r} (hr : 0 < r) (n T) :
    e.boost l c n (T.scale r) = e.boost l (c*r) n T := by
  suffices (T.scale r).scale (p.u c n) = T.scale (p.u (c*r) n) by rw [boost, boost, this]
  ext x
  rw [level_scale _ (p.up hc n), level_scale _ hr, level_scale _ (p.up (mul_pos hc hr) n)]
  unfold Path.u
  congr 1
  ring

lemma pay_scale (hc : 0 < c) {r} (hr : 0 < r) (T x) :
    e.pay l c (T.scale r) x = r * e.pay l (c*r) T x := by
  refine cold_eq (e.pay_lim l hc (T.scale r) x)
    ((e.pay_lim l (mul_pos hc hr) T x).const_mul r) ?_
  intro n
  simp only [fee, due, e.boost_scale l hc hr, den, Path.u]
  field_simp

/-- Aggregate potential of a tuple. -/
def pot (c) (T : Option s.I → SimpleScore s.probe.L) (x) :=
  (∑ l, s.v l * e.pay l c (T l) x) - e.q.tax x / c

lemma fee_sum (c n T x) :
    ∑ l, s.v l * e.fee l c n (T l) x =
    ((e.arm c n T).F x - (e.q.B n).F x) / e.den c n := by
  simp only [Board.F, fee, e.arm_D, mul_div_assoc', mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_div]

lemma pot_lim (hc : 0 < c) (T x) :
    Tendsto (fun n => (e.arm c n T).F (e.q.eval n x) / e.den c n)
      cold (𝓝 (e.pot c T x)) := by
  refine ((tendsto_finsetSum Finset.univ
    (fun l _ => (e.pay_lim l hc (T l) x).const_mul (s.v l))).sub
    ((e.q.tax_lim x).div_const c)).congr ?_
  intro n
  simp only [e.fee_sum, Path.rate, den, Path.u]
  show _ - (-(e.q.B n).F _ / ((e.q.B n).d * p.t n)) / c = _
  ring

lemma pot_bot (hc : 0 < c) (T) : e.pot c T ⊥ = 0 := by
  unfold pot
  simp [e.pay_bot _ hc]

lemma pot_super (hc : 0 < c) (T) : IsSuper (e.pot c T) := by
  intro x y
  refine le_of_tendsto_of_tendsto' ((e.pot_lim hc T x).add (e.pot_lim hc T y))
    ((e.pot_lim hc T (x ⊓ y)).add (e.pot_lim hc T (x ⊔ y))) ?_
  intro n
  simp only [←add_div]
  exact div_le_div_of_nonneg_right ((e.arm c n T).F_super _ _) (e.den_pos hc n).le

/-- Nonnegative boosted balance implies cheapness. -/
lemma cheap_of_arm (hc : 0 < c) (T) (x : e.q.Raw)
    (h : ∀ n, 0 ≤ (e.arm c n T).F (x n)) :
    e.q.Cheap x := by
  refine e.q.cheap_of_le ((tendsto_finsetSum Finset.univ
    (fun l _ => (e.rawPay_lim l hc (T l) x).const_mul (s.v l))).mul_const c) ?_
  intro n
  simp only [e.fee_sum, Path.rate]
  rw [den, Path.u, ← mul_assoc, div_mul_eq_div_div _ _ c, div_mul_cancel₀ _ hc.ne']
  refine div_le_div_of_nonneg_right ?_ (e.q.den_pos n).le
  linear_combination h n

lemma arm_μ_lim (hc : 0 < c) (T x) :
    Tendsto (fun n => (e.arm c n T).μ l (e.q.eval n x) / (e.q.B n).d)
      cold (𝓝 (e.q.ν l x)) := by
  have h := (e.q.ν_lim l x).add (((p.u_lim c).const_mul (s.a l)).mul
    (e.pay_lim l hc (T l) x))
  rw [mul_zero, zero_mul, add_zero] at h
  refine h.congr fun n => ?_
  simp only [fee]
  rw [← e.arm_D l c n T, Board.D_eq, Board.D_eq, den]
  have := p.up hc n
  have := s.a_ne l
  field_simp
  ring

end Trial
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
