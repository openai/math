module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Offset

/-!
Error accounting for merging paths.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

structure ScaleRange (e : Engine) (p : ℝ) : Prop where
  charge : ∃ q, ShiftCost e q ∧ 100*q*q ≤ p

def Safe (e : Engine) (t : ℝ) (x : Pod' e) :=
  Ready e x ∧ ∀ i, offset e i x ≤ t * rho e

def Hook (e : Engine) (i : Bool) (t c : ℝ) (x : Pod' e) :=
  ∃ y, Ready e y ∧ offset e i y ≤ t * localShift e ∧
    debt e x y ≤ c * rho e + t * localShift e

namespace ScaleRange
variable {e : Engine} {p t : ℝ} (g : ScaleRange e p)
include g

private lemma setup : ∃ q, ShiftCost e q ∧ 100 * q * q ≤ p ∧ 0 ≤ q ∧ 8*q ≤ p := by
  obtain ⟨q,h,f⟩ := g.charge
  have h0 : 0 ≤ q := by linarith [h.high]
  exact ⟨q,h,f,h0,(mul_le_mul_of_nonneg_right (by linarith [h.high]) h0).trans f⟩

lemma price : 100000 ≤ p := by
  obtain ⟨_,h,_,_,f⟩ := g.setup; linarith [h.high]
lemma one : 1 ≤ p := by linarith [g.price]
lemma big : 1 ≤ rho e := by obtain ⟨_,h,_⟩ := g.charge; exact h.big
lemma fast : 1 ≤ localShift e := (scud_ineq g.big).1

lemma r0 : 0 ≤ rho e := zero_le_one.trans g.big
lemma s0 : 0 ≤ localShift e := zero_le_one.trans g.fast
lemma sr : localShift e ≤ rho e := (scud_ineq g.big).2.2.1

lemma base (i) : Safe e p (back e i) ∧ Hook e i p 0 (back e i) := by
  obtain ⟨q,h,_,h0,hp⟩ := g.setup
  let x := back e i
  have d := h.home i
  have hx := ready_back e i
  refine ⟨⟨hx,fun j => ?_⟩, x,hx, d.trans ?_, ?_⟩
  · refine (sq_tri x (beacon e i) _).trans ?_
    have f : 4*q ≤ p := by linarith
    unfold offset at d
    unfold x
    linear_combination 2 * d + 2 * (h.spread i j) +
      2 * (le_mul_of_one_le_right h0 g.big) +
      (mul_le_mul_of_nonneg_right f g.r0)
  · exact (le_mul_of_one_le_right h0 g.fast).trans
      (mul_le_mul_of_nonneg_right (by linarith) g.s0)
  · refine (low_debt (ready_good hx) (ready_good hx)).trans ?_
    rw [dist_self]
    linarith [g.price, le_mul_of_one_le_right (zero_le_one.trans g.one) g.fast]

lemma hook_any (ht : p ≤ t) {x} (hx : Safe e t x) (i) : Hook e i t (p*t) x := by
  obtain ⟨q,h,_,h0,hp⟩ := g.setup
  have ht0 := zero_le_one.trans (g.one.trans ht)
  have f : q ≤ t := by linarith
  have d := (h.home i).trans (f.trans (le_mul_of_one_le_right ht0 g.fast))
  refine ⟨_,ready_back e i,d, (low_debt (ready_good hx.1) (ready_good (ready_back e i))).trans ?_⟩
  have dx := hx.2 i
  have dy := d.trans (mul_le_mul_of_nonneg_left g.sr ht0)
  unfold offset at dx dy
  rw [dist_comm] at dy
  have k : 32 ≤ p := by linarith [g.price]
  linarith only [sq_tri x (beacon e i) (back e i), dx,dy,
    mul_le_mul_of_nonneg_right k (mul_nonneg ht0 g.r0), ht,
    le_mul_of_one_le_right ht0 g.fast, g.price]

variable (ht : p ≤ t) {x : Couple e}

private lemma bills (ht : p ≤ t) {q} (h : ShiftCost e q) {d : ℝ} (ds : localShift e ≤ d)
    (dr : d ≤ rho e) (hx : Tunable e x)
    (hx' : ∀ i, offset e i (x i) ≤ t*d) :
    (∀ i, offset e i (tune e x i) ≤ 3*q*t*d) ∧ fee e (tune e x) ≤ 3*q*t*localShift e := by
  have t1 := g.one.trans ht
  have td := ds.trans (le_mul_of_one_le_left (g.s0.trans ds) t1)
  have q0 : 0 ≤ q := by linarith [h.high]
  have price (i) := (h.motion hx i).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add td (hx' false)) (hx' true)) q0)
  rw [show q * (t*d+t*d+t*d) = 3*q*t*d by ring] at price
  refine ⟨fun i => (le_max_left ..).trans (price i),
    le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le g.fast)⟩
  refine ((le_max_right ..).trans (price false)).trans ?_
  rw [mul_assoc (3*q*t)]
  exact mul_le_mul_of_nonneg_left (dr.trans (scud_ineq g.big).2.2.2)
    (mul_nonneg (by positivity) (zero_le_one.trans t1))

include ht

lemma output (safe : ∀ i, Safe e t (x i)) :
    (∀ i, Safe e (p*t) (tune e x i)) ∧ fee e (tune e x) ≤ p*t*localShift e := by
  obtain ⟨q,h,_,h0,hp⟩ := g.setup
  have hx i := (safe i).1
  obtain ⟨d,f⟩ := g.bills ht h g.sr le_rfl hx (fun i => (safe i).2 i)
  have t1 := g.one.trans ht
  have t0 := zero_le_one.trans t1
  refine ⟨fun i => ⟨tunable_out hx i, fun j => ?_⟩,
    f.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) t0) g.s0)⟩
  unfold offset at d
  refine (sq_tri _ (beacon e i) _).trans ?_
  linear_combination 2 * (d i) + 2 * (h.spread i j) +
    2 * (le_mul_of_one_le_left (mul_nonneg h0 g.r0) t1) +
    (mul_le_mul_of_nonneg_right hp (mul_nonneg t0 g.r0))

lemma climb {y : Couple e} (hx : Tunable e x) (hy : Tunable e y)
    (cheap : ∀ i, flight e (x i) (y i) ≤ t*localShift e) (i) :
    flight e (tune e x i) (tune e y i) ≤ p*t*localShift e := by
  refine (flight_tune hx hy i).trans ?_
  have ts := le_mul_of_one_le_right (zero_le_one.trans (g.one.trans ht)) g.fast
  have k : 3 ≤ p := by linarith [g.price]
  linarith [mul_le_mul_of_nonneg_right k (zero_le_one.trans ((g.one.trans ht).trans ts)),
    cheap false, cheap true, g.price]

lemma link (safe : ∀ i, Safe e t (x i)) {c : Bool → ℝ}
    (hooks : ∀ i, Hook e i t (c i) (x i)) (i) :
    Hook e i (p*t) ((c false + c true)/2) (tune e x i) := by
  obtain ⟨q,h,qp,h0,hp⟩ := g.setup
  have hx i := (safe i).1
  choose y hy hy' hyc using hooks
  have t0 := zero_le_one.trans (g.one.trans ht)
  have ts := le_mul_of_one_le_right t0 g.fast
  obtain ⟨_,f⟩ := g.bills ht h g.sr le_rfl hx (fun i => (safe i).2 i)
  obtain ⟨d,k⟩ := g.bills ht h le_rfl g.sr hy hy'
  refine ⟨_,tunable_out hy i,(d i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) t0) g.s0), ?_⟩
  have f1 : 1 ≤ q*t*localShift e := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [h.high]) (g.one.trans ht)) g.fast
  have qp' : q * (q*t*localShift e + 3*q*t*localShift e + 3*q*t*localShift e) ≤ p*t*localShift e := by
    have z : 7*q*q ≤ p := by linarith [sq_nonneg q]
    linear_combination mul_le_mul_of_nonneg_right z (t0.trans ts)
  obtain ⟨l,r⟩ := abs_le.mp ((h.turn (tunable_out hx) (tunable_out hy)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add f1 f) k) h0).trans qp'))
  have save : 2*t*localShift e + 20000 ≤ p*t*localShift e := by
    have k : 3 ≤ p := by linarith [g.price]
    linarith only [mul_le_mul_of_nonneg_right k (t0.trans ts), g.price, ht, ts]
  cases i <;> linarith only [l,r,save,debt_tune hx hy, hyc false, hyc true]

end ScaleRange

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
