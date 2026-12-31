module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Radial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Motion
import OAI.MathematicalPhysics.NewtonianGravity.One.Kinematic.Launch
import OAI.MathematicalPhysics.NewtonianGravity.One.Occupation
import OAI.MathematicalPhysics.NewtonianGravity.One.SA.Record
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

/-!
# Selection of excessive records

Paper I, SA. This completes the radial speed limit argument on joint
levels (assuming the total mass is one), giving the result.

Suppose there is no uniform log exponent. Take a trajectory violating
the bound for a huge exponent. Rapid radial growth at some radius R
results in a rapid doubling; this implies some well-separated subset
achieved a huge speed (large even compared with R to power p/q).
We find a record in *effective* speeds: we look at speed u with
separation large compared to 1/u², scoring such a speed by u^q / radius^p;
see `SA.Record`.

This gives us a speed scale W to work at: just round the record speed
slightly up. It also gives us a spatial scale, comparable to the rescaled
radius at record time. Because the record speed has a large margin
over the power law, a generous occupation budget is available at these
scales (this is what determines the powers in the theorem).
Therefore we can apply protection: no much higher speeds can then be
attained at that separation scale. This is impossible since we have
such rapid doublings even at arbitrarily large radii on this trajectory.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SA
open Filter MeasureTheory Set

variable {n d p q : ℕ} {m : Mass (Fin n)}

/-! ## Doublings if violating the bound -/

lemma excess_pow (hq : 0 < q) {R U δ : ℝ} (hr : 0 < R) (hl : 0 < Real.log R)
    (hu : profile ((p : ℝ) / q) (δ / q) R ≤ U) :
    R ^ p * Real.exp (δ * Real.log (Real.log R)) ≤ U ^ q := by
  have pos : 0 ≤ profile ((p : ℝ) / q) (δ / q) R :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hl.le _)
  apply le_trans _ (pow_le_pow_left₀ pos hu q)
  have ne := (Nat.cast_pos (α := ℝ)).mpr hq
  rw [profile, mul_pow, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_mul_natCast hl.le,
    div_mul_cancel₀ _ ne.ne', div_mul_cancel₀ _ ne.ne', Real.rpow_natCast,
    Real.rpow_def_of_pos hl, mul_comm δ]

lemma displacement (hm : m.Pos) (total : m.total = 1)
    {x y : Config (Fin n) d} {R : ℝ} (hr : 0 < R)
    (hx : m.radius x = R) (hy : m.radius y = 2 * R) :
    R ≤ ‖y - x‖ := by
  have upper := hm.radius_le (y - x)
  rw [total, Real.sqrt_one, one_mul] at upper
  apply le_trans _ upper
  have b := (le_abs_self _).trans (hm.abs_pairing_le y (y - x))
  have c := (le_abs_self _).trans (hm.abs_pairing_le y x)
  rw [hy, hx] at c
  rw [map_sub, hy] at b
  have eq : m.pairing y y = (2 * R) ^ 2 := (hm.radius_sq y).symm.trans (by rw [hy])
  apply (mul_le_mul_iff_right₀ hr).mp
  est [b, c, eq]

lemma duration (hm : m.Pos)
    {z : Phase (Fin n) d} {t b R : ℝ} (htb : t ≤ b) (hR : 0 < R)
    (through : Icc t b ⊆ (m.vf d).times z)
    (ht : m.radius ((m.vf d).flow t z).1 = R)
    (hb : m.radius ((m.vf d).flow b z).1 = 2 * R)
    (kin : ∀ u ∈ Icc t b, -m.H z ≤ m.K ((m.vf d).flow u z).2) :
    (b - t) * m.radSpeed ((m.vf d).flow t z) ≤ 2 * R := by
  have cv := Mass.convex_of_derivs (convex_Icc t b)
    (fun u hu => m.hasDerivAt_inertia (through hu))
    (fun u hu => (m.hasDerivAt_pairing (through hu)).const_mul 2)
    (fun u hu => mul_nonneg zero_le_two (neg_le_iff_add_nonneg.mp (kin u hu)))
  have tan := Mass.convex_tangent cv (left_mem_Icc.mpr htb) (right_mem_Icc.mpr htb)
    (m.hasDerivAt_inertia (through (left_mem_Icc.mpr htb)))
  rw [← hm.radius_sq, hb, ← hm.radius_sq, ht] at tan
  rw [Mass.radSpeed, ht, ← mul_div_assoc, div_le_iff₀ hR]
  est [tan, sq_nonneg R]

section
variable [Nontrivial (Fin n)] {z : Phase (Fin n) d}

lemma doubling (hm : m.Pos) (h : m.Anomalous .future z)
    {t} (ht : t ∈ (m.vf d).times z) :
    ∃ b ∈ (m.vf d).times z, t ≤ b ∧
      m.radius ((m.vf d).flow b z).1 = 2 * m.radius ((m.vf d).flow t z).1 := by
  let R := m.radius ((m.vf d).flow t z).1
  obtain ⟨c, ⟨_, hc⟩, htc, big⟩ :=
    (((m.vf d).eventually_time_mem_times .future h.mem).and
      (((m.vf d).eventually_endFilter_gt ht).and
        ((h.tendsto_radius hm).eventually (eventually_ge_atTop (2 * R))))).exists
  have sub := ((m.vf d).ordConnected_times z).out ht hc
  have le : R ≤ 2 * R := le_mul_of_one_le_left (m.radius_nonneg _) one_le_two
  obtain ⟨b, hb, eq⟩ := intermediate_value_Icc htc.le
    (fun u hu => (hm.hasDerivAt_radius (sub hu)).continuousAt.continuousWithinAt)
    ⟨le, big⟩
  exact ⟨b, sub hb, hb.1, eq⟩

end

/-! ## Record with excess -/

open Ul
open scoped Gauge

section
variable [World]

lemma exp_pos (x : Ul ℝ) : 0 < exp x := by transfer; exact Real.exp_pos _

/-- At radius R, speed x has a large excess. The lower bound is
like (log Y)^X where Y also controls R and is itself as large as
requested (through parameter K). -/
def Excess (p q : ℕ) (X K R x : Ul ℝ) : Prop :=
  ∃ D Y, K ≤ D ∧ R ≼₀ Y ∧ 1 ≤ Y ∧ log Y = exp D ∧
    exp (X * D) ≼₀ x ^ q / R ^ p

@[ultra] def track (m : Mass (Fin n)) (z : Ul (Phase (Fin n) d)) (t : Ul ℝ) : Ul (Phase (Fin n) d) :=
  pack (fun t => m.uflow t z) t

@[ultra] def R (m : Mass (Fin n)) (z : Ul (Phase (Fin n) d)) (t : Ul ℝ) : Ul ℝ :=
  m.uR (track m z t).fst

@[ultra] def Late (m : Mass (Fin n)) (z : Ul (Phase (Fin n) d)) (a : Ul ℝ) (t : Ul ℝ) : Prop :=
  t ∈ m.utimes z ∧ a ≤ t

/-- Counterexample trajectory for the exponent X/q, on a monotone tail from a. -/
structure Out (m : Mass (Fin n)) (p q : ℕ) (X : Ul ℝ) (z : Ul (Phase (Fin n) d))
    (a : Ul ℝ) : Prop where
  masses : m.Pos
  total : m.total = 1
  pace : Pace n d p q
  pos : 0 < X
  big : 1 ≺₀ X
  centered : std (fun z => m.com z) z = 0
  fail : ¬ std (fun x => Bound (d := d) m ((p : ℝ) / q) (x / q)) X z
  start : a ∈ m.utimes z
  tail {t} (ht : Late m z a t) : 0 ≤ m.uRS (track m z t) ∧ 1 ≤ R m z t

variable {X a : Ul ℝ} {z : Ul (Phase (Fin n) d)}

namespace Out

variable (h : Out m p q X z a) {b : Ul ℝ} (hb : Late m z a b)
include h

/-- Unscaled arc up to `b`, with trajectory `track m z`. -/
def leg (h : Out m p q X z a) {b} (hb : Late m z a b) : UArc m d :=
  UArc.ofFlow h.masses z hb.2 h.start hb.1

lemma late {t} (ht : t ∈ (h.leg hb).I) : Late m z a t :=
  ⟨Mass.Icc_utimes h.start hb.1 ht, ht.1⟩

lemma radial (t) (ht : t ∈ (h.leg hb).I) : 0 ≤ m.uRS ((h.leg hb).z t) :=
  (h.tail (h.late hb ht)).1

variable [Nontrivial (Fin n)]

lemma radius_le {t} (ht : t ∈ (h.leg hb).I) : R m z t ≼₀ R m z b :=
  let A := h.leg hb
  Gauge.of_le _ (A.R_nonneg t) (A.monotoneOn_R (h.radial hb) ht A.hi_mem ht.2)

/-- Rapid radial doubling gives high speeds arbitrarily late.
`K` is arbitrary. -/
lemma find (hb : Late m z a b) (K : Ul ℝ) :
    ∃ r x, Late m z a r ∧ b ≤ r ∧ K ≤ x ∧ High m (track m z r) X x ∧
      Excess p q X K (R m z r) x := by
  have jump : ∃ t, ∃ u ∈ m.utimes z, t ∈ Icc b u ∧ ∃ D Y U,
      K ≤ D ∧ 1 ≤ Y ∧ log Y = exp D ∧ 0 < U ∧ X * K ≤ U ∧ X^2 ≤ Y ∧
      R m z u = 2 * Y ∧ Y ≤ un ((track m z u).fst - (track m z t).fst) ∧
      Y ^ p * exp (X * D) ≤ U ^ q ∧ (u - t) * U ≤ 2 * Y := by
    transfer [hb.1, h.fail]
    -- From a late violation, use the doubling to twice the radius.
    rename_i i
    generalize K.rep i = k, z.rep i = y, X.rep i = x
    have hq : 0 < q := by cases h.pace <;> decide
    intro hb fail
    obtain ⟨bad, no⟩ := Classical.not_imp.mp fail
    have high := bad.tendsto_radius h.masses
    obtain ⟨s, hs, _, kin⟩ := ((m.vf d).eventually_endFilter_iff bad.mem).mp
      ((bad.tendsto_K h.masses).eventually (eventually_ge_atTop (-m.H y)))
    refine ((not_eventually.mp no).mp ?_).exists
    filter_upwards [(m.vf d).eventually_time_mem_times _ bad.mem,
      (m.vf d).eventually_endFilter_gt hs, (m.vf d).eventually_endFilter_gt hb,
      (bad.tendsto_radSpeed h.masses).eventually (eventually_gt_atTop (max 0 (x * k))),
      high.eventually (eventually_ge_atTop (max 1 (x^2))),
      (Real.tendsto_log_atTop.comp high).eventually (eventually_ge_atTop (Real.exp k))]
      with t ⟨_, ht⟩ st bt speed large log fast
    obtain ⟨up, big⟩ := max_lt_iff.mp speed
    obtain ⟨yp, huge⟩ := max_le_iff.mp large
    have pos := zero_lt_one.trans_le yp
    have lp := (Real.exp_pos k).trans_le log
    obtain ⟨u, hu, tu, eq⟩ := doubling h.masses bad ht
    have sub := ((m.vf d).ordConnected_times y).out ht hu
    exact ⟨u, hu, ⟨bt.le, tu⟩, _, _, _, (Real.le_log_iff_exp_le lp).mpr log, yp,
      (Real.exp_log lp).symm, up, big.le, huge, eq, displacement h.masses h.total pos rfl eq,
      excess_pow hq pos lp (not_le.mp fast).le,
      duration h.masses tu pos sub rfl eq (fun v hv => kin v (sub hv) (st.le.trans hv.1))⟩

  -- Force a high speed on the doubling. Radius there still comparable.
  obtain ⟨t, u, hu, ht, D, Y, U, cost, yp, log, up, big, huge, size, gap, boost, dt⟩ := jump
  have le := hb.2.trans ht.1
  have late : Late m z a u := ⟨hu, le.trans ht.2⟩
  let A := h.leg late
  obtain ⟨r, hr, S, sep, move⟩ := Kinematic.move A ⟨le, ht.2⟩ A.hi_mem ht.2 h.pos
  let v := un (m.uc S (A.v r))
  have ux : U ≼₀ v := by
    change un (A.q u - A.q t) ≼₀ X + (u - t) * v at move
    change Y ≤ un (A.q u - A.q t) at gap
    trop [move, gap, huge, yp, h.big, dt, up, sub_nonneg.mpr ht.2]
  have mem : r ∈ A.I := ⟨le.trans hr.1, hr.2⟩
  have smaller : R m z r ≼₀ Y := by trop [size, h.radius_le late mem]
  have rb := h.late late mem
  refine ⟨r, v, rb, ht.1.trans hr.1, by utrop [ux, up, big, h.big, h.pos], ⟨S, sep, le_rfl⟩,
    D, Y, cost, smaller, yp, log, ?_⟩
  have high := (h.tail rb).2
  cases h.pace <;> trop [boost, ux, smaller, high, yp, exp_pos (X * D)]

/-! ### Maximizing -/

@[ultra] def Effective (m : Mass (Fin n)) (z : Ul (Phase (Fin n) d)) (X t x : Ul ℝ) : Prop :=
  0 < x ∧ High m (track m z t) (X / x ^ 2) x

/-- Record in raw units. -/
structure Raw (p q : ℕ) (m : Mass (Fin n)) (z : Ul (Phase (Fin n) d)) (a X r u : Ul ℝ) : Prop where
  late : Late m z a r
  effective : Effective m z X r u
  test {t x} (ht : t ∈ Icc a r) (hx : Effective m z X t x) :
    x ^ q / R m z t ^ p ≼₀ u ^ q / R m z r ^ p

omit [World] h in
lemma near_max {P : ℝ → ℝ → Prop} {f : ℝ → ℝ → ℝ}
    (bound : ∃ B, ∀ t x, P t x → f t x ≤ B)
    (pos : ∃ t x, P t x ∧ 0 < f t x) :
    ∃ r u, P r u ∧ ∀ t x, P t x → f t x ≤ 2 * f r u := by
  let s := {y | ∃ t x, P t x ∧ f t x = y}
  obtain ⟨B, hb⟩ := bound
  have bdd : BddAbove s := ⟨B, by rintro _ ⟨_, _, h, rfl⟩; exact hb _ _ h⟩
  obtain ⟨t, x, h, hp⟩ := pos
  have mem : f t x ∈ s := ⟨_, _, h, rfl⟩
  obtain ⟨_, ⟨r, u, pr, rfl⟩, hi⟩ := exists_lt_of_lt_csSup ⟨_, mem⟩
    (half_lt_self (hp.trans_le (le_csSup bdd mem)))
  refine ⟨r, u, pr, fun t x h => ?_⟩
  exact (le_csSup bdd (show f t x ∈ s from ⟨t, x, h, rfl⟩)).trans
    ((div_lt_iff₀' zero_lt_two).mp hi).le

/-- Finding a record with excess. An approximate maximum suffices. -/
lemma record {K : Ul ℝ} (cost : X ≤ K) :
    ∃ r u, Raw p q m z a X r u ∧ Excess p q X K (R m z r) u := by
  obtain ⟨b, v, hb, _, hv, high, D, Y, large, up, yp, log, margin⟩ :=
    h.find ⟨h.start, le_rfl⟩ K
  have dv := cost.trans hv
  have vp := h.pos.trans_le dv
  have eff : Effective m z X b v :=
    ⟨vp, high.weaken (by trop [h.pos, dv, h.big]) le_rfl⟩

  let A := h.leg hb
  let P := fun t x => t ∈ Icc a b ∧ Effective m z X t x
  let F := fun (t x : Ul ℝ) => x ^ q / R m z t ^ p
  have win : P b v := ⟨A.hi_mem, eff⟩
  have fp {t x} (hx : P t x) : 0 < F t x :=
    div_pos (pow_pos hx.2.1 q)
      (pow_pos (zero_lt_one.trans_le (h.tail (h.late hb hx.1)).2) p)
  have pos : ∃ t x, P t x ∧ 0 < F t x := ⟨_, _, win, fp win⟩
  have bound : ∃ B, ∀ t x, P t x → F t x ≤ B := by
    obtain ⟨t₀, _, top⟩ := umaxOn A.le (fun t ht => (A.deriv_v ht).continuous.un)
    refine ⟨un (A.v t₀) ^ q, ?_⟩
    rintro t x ⟨ht, xp, k, _, kx⟩
    have kv : x ≤ un (A.v t₀) :=
      kx.trans ((A.pos.uc_bound k (A.v t)).trans (top t ht))
    exact (div_le_self (pow_pos xp q).le (one_le_pow₀ (h.tail (h.late hb ht)).2)).trans
      (pow_le_pow_left₀ xp.le kv q)
  obtain ⟨r, u, hr, hi⟩ : ∃ r u, P r u ∧ ∀ t x, P t x → F t x ≤ 2 * F r u := by
    unfold P F at bound pos ⊢
    transfer [bound, pos]
    exact fun bound pos => near_max bound pos

  have late := h.late hb hr.1
  have test {t x} (hx : P t x) : F t x ≼₀ F r u := by trop [hi t x hx, fp hx]
  have raw : Raw p q m z a X r u :=
    ⟨late, hr.2, fun ht hx => test ⟨⟨ht.1, ht.2.trans hr.1.2⟩, hx⟩⟩
  exact ⟨r, u, raw, D, Y, large, (h.radius_le hb hr.1).trans up,
    yp, log, margin.trans (test win)⟩

/-! ### Changing units -/

variable {r u W : Ul ℝ} {c : SE.Context}

omit h [Nontrivial (Fin n)] in
lemma high_usim (pw : 0 < W) (z : Ul (Phase (Fin n) d)) (δ x : Ul ℝ) :
    High m (usim W z) δ x ↔ High m z (δ / W ^ 2) (x * W) := by
  have p := pow_pos pw 2
  simp only [High, USep, usim_fst, usim_snd, smul_at, ← smul_sub, m.uc_smul, un_smul,
    abs_of_pos p, abs_of_pos (inv_pos.mpr pw), ← div_le_iff₀' p, le_inv_mul_iff₀ pw]
  rw [mul_comm W x]

def overhead (m : Mass (Fin n)) (z : Ul (Phase (Fin n) d)) (a : Ul ℝ) :=
  |m.uH z| + un (track m z a).snd + |(uminSep (track m z a).fst)⁻¹|

/-- Implementing the scale change at a record.
Here b is any end time past the record time r. -/
lemma scaled (raw : Raw p q m z a X r u) (rb : r ≤ b)
    (de : c.X = X) (pw : 0 < W) (le : u ≤ W) (unit : W ≍₀ u)
    (radius : W ^ 2 * R m z r ≍₀ c.L)
    (fast : 1 ≺⟦c.g⟧ W) (cheap : overhead m z a ≼⟦c.g⟧ 1) :
    Record c ((h.leg hb).scale pw) (W ^ 3 * r) := by
  have up := raw.effective.1
  let A := h.leg hb
  have cen : A.Centered := UArc.ofFlow_centered _ _ _ _ h.centered
  change |A.energy| + un (A.v A.lo) + |(uminSep (A.q A.lo))⁻¹| ≼⟦c.g⟧ 1 at cheap
  change Record c (A.scale pw) _
  have cancel (x : Ul ℝ) := mul_div_cancel_left₀ x (pow_pos pw 3).ne'
  refine ⟨cen.scale pw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [A.scale_z, Mass.uRS_usim pw]
    exact mul_nonneg (inv_pos.mpr pw).le (h.radial hb _ ((A.mem_scale pw).mp ht))
  · rw [A.scale_energy]
    trop [cheap, fast]
  · rw [A.scale_v, A.scale_lo, cancel]
    trop [cheap, fast]
  · rw [A.scale_q, A.scale_lo, cancel, Flux.uminSep_smul]
    trop [cheap, fast, A.sep_pos A.lo_mem]
  · rw [A.mem_scale, cancel]
    exact ⟨raw.late.2, rb⟩
  · rw [A.scale_R, cancel]
    exact radius
  · have hit : High m ((A.scale pw).z (W^3 * r)) c.X (u/W) := by
      rw [A.scale_z, cancel, high_usim pw, div_mul_cancel₀ u pw.ne', de]
      exact raw.effective.2.weaken (by trop [h.pos, le, up]) le_rfl
    obtain ⟨S, sep, high⟩ := hit
    exact ⟨S, sep, (show 1 ≼₀ u/W by trop [up, unit]).trans
      (Gauge.of_le _ (div_pos up pw).le high)⟩
  · intro t x ht xp high
    rw [A.scale_z, de, high_usim pw, div_div, ← mul_pow] at high
    have pq := pow_pos pw 3
    have through : t / W ^ 3 ∈ Icc a r :=
      ⟨(le_div_iff₀' pq).mpr ht.1, (div_le_iff₀' pq).mpr ht.2⟩
    have test := raw.test through ⟨mul_pos xp pw, high⟩
    have smaller := h.radius_le raw.late through
    have pos := (h.tail (h.late raw.late through)).2
    rw [A.scale_R]
    change _ ∧ (_ → c.L ≼⟦c.f⟧ W ^ 2 * R m z _)
    cases h.pace <;> trop [test, smaller, pos, radius, unit, up]

end Out
end

/-! ## Scales and budget

Index speed W and spatial scale L (in W units) on exponential grids.
The budget is W^(q+2p) taxed by inverse polynomials in the indices.
We can ignore the tax as we can afford log losses.
-/

abbrev Index := ℕ × ℕ

def scale (i : Index) := Real.exp i.1
def extent (i : Index) := Real.exp i.2

def fee (n : ℕ) := 1 / ((n : ℝ) + 1) ^ 2
def tax (i : Index) := fee i.1 * fee i.2

lemma fee_pos (n) : 0 < fee n :=
  one_div_pos.mpr (pow_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) _)

lemma tax_pos (i) : 0 < tax i := mul_pos (fee_pos _) (fee_pos _)

lemma tax_sum : Summable tax := by
  have hs : Summable fee := by
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using! hs
  have nn : 0 ≤ fee := fun n => (fee_pos n).le
  exact hs.mul_of_nonneg hs nn nn

section
variable [World]

lemma grid {x : Ul ℝ} (hx : 1 ≤ x) :
    ∃ j : Ul ℕ, x ≤ exp (std (Nat.cast (R := ℝ)) j) ∧
      exp (std (Nat.cast (R := ℝ)) j) ≍₀ x := by
  obtain ⟨j, hlo, hhi⟩ : ∃ j : Ul ℕ, x ≤ exp (std (Nat.cast (R := ℝ)) j) ∧
      exp (std (Nat.cast (R := ℝ)) j) ≤ x * std (Real.exp 1) := by
    transfer [hx]
    rename_i k
    intro hx
    generalize x.rep k = y at *
    have xp := zero_lt_one.trans_le hx
    refine ⟨⌈Real.log y⌉₊, (Real.log_le_iff_le_exp xp).mp (Nat.le_ceil _), ?_⟩
    rw [← Real.exp_log xp, ← Real.exp_add, Real.log_exp, Real.exp_le_exp]
    exact (Nat.ceil_lt_add_one (Real.log_nonneg hx)).le
  exact ⟨j, hlo, by trop [hx, hlo, hhi]⟩

lemma tax_unit (i : Ul Index) (g : Gauge (Ul ℝ)) (w : log (std scale i) ≼⟦g⟧ 1)
    (l : log (std extent i) ≼⟦g⟧ 1) : std tax i ≍⟦g⟧ 1 := by
  have id : std tax i =
      (1 / (log (std scale i) + 1) ^ 2) * (1 / (log (std extent i) + 1) ^ 2) ∧
      0 ≤ log (std scale i) ∧ 0 ≤ log (std extent i) := by
    transfer
    rw [scale, extent, Real.log_exp, Real.log_exp]
    exact ⟨rfl, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  trop [id, w, l]

lemma round {u R : Ul ℝ} (up : 1 ≤ u) (r : 1 ≤ R) :
    ∃ i W L, std scale i = W ∧ std extent i = L ∧
      u ≤ W ∧ W ≍₀ u ∧ W ^ 2 * R ≍₀ L ∧ 1 ≤ L := by
  obtain ⟨j, le, w⟩ := grid up
  have high := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (up.trans le) (n := 2)) r
  obtain ⟨k, lb, l⟩ := grid high
  exact ⟨pair j k, _, _, by transfer; rfl, by transfer; rfl, le, w, l.symm, high.trans lb⟩

/-- With excess F, pick a gauge ignoring sub-polynomial losses in F.
Below D = log log Y where Y is the radius at a violation. We have excess
at least like (log Y)^X with X unlimited, so the gauge absorbs even
log Y. And we take D large enough also to absorb our start-up costs. -/
lemma coarse {X D F : Ul ℝ} (pos : 0 < X) (big : 1 ≺₀ X) (le : X ≤ D) (fp : 0 < F)
    (margin : exp (X * D) ≼₀ F) :
    ∃ g, 1 ≺⟦g⟧ F ∧ D ≼⟦g⟧ 1 ∧ exp D ≼⟦g⟧ 1 ∧ log F ≼⟦g⟧ 1 := by
  have gain : 1 ≺₀ exp (X * D) := (exp_large (mul_pos pos (pos.trans_le le))
    (by trop [pos, big, le])).mono bot_le
  have hi := gain.trans_le margin
  obtain ⟨gp, gi⟩ := log_inf ⟨fp, hi⟩

  have tiny : D ≺₀ log F := by
    have b : 1 ≤ exp (X * D) := by trop [exp_pos (X * D), gain]
    have bound := log_ratio_bound b ⟨fp, hi⟩ (n := 1) (by rwa [pow_one])
    have eq : log (exp (X * D)) = X * D := by transfer; exact Real.log_exp _
    trop [eq, bound, big, gi]

  have cheap := (Gauge.Scale.height_unit gp gi).1
  exact ⟨fog (log F), fog_log ⟨fp, hi⟩, (tiny.le.mono bot_le).trans cheap,
    (Gauge.Scale.exp_tiny gp gi tiny).1, cheap⟩

lemma margins (pace : Pace n d p q)
    {u R Y F W L : Ul ℝ} (up : 0 < u) (floor : 1 ≤ R) (small : R ≼₀ Y) (yp : 1 ≤ Y)
    (eq : F = u ^ q / R ^ p) (fp : 0 < F)
    (unit : W ≍₀ u) (size : W ^ 2 * R ≍₀ L) :
    W ≼₀ (max F Y)^10 ∧ L ≼₀ (max F Y)^10 ∧
      W ^ (q + 2 * p) ≍₀ F * L ^ p := by
  rw [pow_add, pow_mul]
  cases pace <;> trop [up, floor, small, yp, eq, fp, unit, size]

omit [World] in
lemma exponent (pace : Pace n d p q) :
    jointExp (Fintype.card (Fin n)) d = ↑(q + 2 * p) := by
  rw [Fintype.card_fin]
  cases pace <;> rfl

/-- From excess speed u at radius R to scales W, L. Startup cost K
is cheap, and budget beats L^p. -/
lemma compatible (pace : Pace n d p q)
    {X u R K : Ul ℝ} (pos : 0 < X) (big : 1 ≺₀ X) (xk : X ≤ K)
    (up : 0 < u) (floor : 1 ≤ R) (excess : Excess p q X K R u) :
    ∃ i W, ∃ c : SE.Context, std scale i = W ∧ std extent i = c.L ∧ c.X = X ∧
      u ≤ W ∧ W ≍₀ u ∧ W ^ 2 * R ≍₀ c.L ∧ 1 ≺⟦c.g⟧ W ∧ K ≼⟦c.g⟧ 1 ∧
      c.L ^ p ≺⟦c.g⟧ std tax i * W ^ jointExp (Fintype.card (Fin n)) d := by
  obtain ⟨D, Y, highD, small, yp, logY, margin⟩ := excess
  have le := xk.trans highD
  let F := u ^ q / R ^ p
  have fp := div_pos (pow_pos up q) (pow_pos (zero_lt_one.trans_le floor) p)
  obtain ⟨g, high, cheap, cheapY, cheapF⟩ := coarse pos big le fp margin
  have fast : 1 ≺⟦g⟧ u := by cases pace <;> trop [floor, high]
  have one : 1 ≤ u := by trop [fast, up]

  obtain ⟨i, W, L, ew, el, ge, unit, size, lp⟩ := round one floor
  have wp := one.trans ge
  obtain ⟨w, l, cost⟩ := margins pace up floor small yp (F := F) rfl fp unit size
  have denom : 0 < max F Y ∧ 1 ≺₀ max F Y := by utrop [fp, high]
  have bound : log (max F Y) ≼⟦g⟧ 1 := by
    rcases max_choice F Y with h | h
    · exact h.symm ▸ cheapF
    · rwa [h, logY]
  have lw := ((log_ratio_bound wp denom w).mono bot_le).trans bound
  have ll := ((log_ratio_bound lp denom l).mono bot_le).trans bound
  have fee := tax_unit i g (ew ▸ lw) (el ▸ ll)
  have budget : L ^ p ≺⟦g⟧ std tax i * W ^ (q + 2 * p) := by
    utrop [cost, fee, high, pow_pos (zero_lt_one.trans_le lp) p]

  -- Fill in the Context (fine scale sees X as large but not log X).
  obtain ⟨bp, bi⟩ := log_inf ⟨pos, big⟩
  have bx := fog_log ⟨pos, big⟩
  have low : X ≼⟦g⟧ 1 := by trop [cheap, le, pos]
  have cash : K ≼⟦g⟧ 1 := by trop [cheap, pos, xk, highD]
  have wf : 1 ≺⟦g⟧ W := by trop [unit, fast]
  rw [exponent pace]
  simp only [zpow_natCast]
  exact ⟨i, W,
    { f := fog (log X)
      g := g
      fg := by trop [low, bx]
      L := L
      L_pos := zero_lt_one.trans_le lp
      large := by trop [size, wf, floor]
      log_le := ll
      B := log X
      B_pos := bp
      B_big := bi
      B_le := (Gauge.Scale.height_unit bp bi).1
      X := X
      X_pos := pos
      X_big := bx
      X_le := low },
    ew, el, rfl, ge, unit, size, wf, cash, budget⟩

/-! ## Conclusion -/

open Occupation Out

lemma impossible [Nontrivial (Fin n)] {X a : Ul ℝ} {z : Ul (Phase (Fin n) d)}
    (h : Out m p q X z a) {tag : Type} {P : tag → ℝ → Probe (Phase (Fin n) d × ℝ)}
    (protect : Protects p m P)
    (k : Ul ℝ) (good : ∀ i, k ≤ std scale i →
      USolvent m univ (std scale i) (std tax i) (fun j => std (P j) (std extent i)) z) : False := by
  -- Get a record and scales we can afford.
  let K := max X (max k (overhead m z a))
  have xk : X ≤ K := le_max_left ..
  obtain ⟨r, u, raw, excess⟩ := h.record xk
  obtain ⟨i, W, c, ew, el, de, le, unit, radius, fast, cash, budget⟩ :=
    compatible h.pace h.pos h.big xk raw.effective.1 (h.tail raw.late).2 excess
  have pw := raw.effective.1.trans_le le
  have threshold : k ≤ W :=
    ((le_max_left ..).trans (le_max_right ..) : k ≤ K).trans (by trop [cash, pw, fast])
  have cover : overhead m z a ≼⟦c.g⟧ 1 := by
    have le : overhead m z a ≤ K := (le_max_right ..).trans (le_max_right ..)
    have nn : 0 ≤ overhead m z a := by unfold overhead; trop
    trop [le, nn, cash]

  -- Extend to a much higher speed.
  obtain ⟨b, x, hb, rb, hx, hi, _⟩ := h.find raw.late (c.B * W)
  have recd := h.scaled hb raw rb de pw le unit radius fast cover

  -- This contradicts protection (solvency → funding).
  specialize good i
  rw [ew, el] at good
  have follow : Follows univ z (h.leg hb) := by
    intro t ht
    exact ⟨by transfer; trivial, (h.late hb ht).1, by rw [leg, UArc.ofFlow_z]⟩
  have fund := (good threshold).scale h.masses h.total pw (by transfer; exact tax_pos _) follow
  apply protect recd budget fund.1 fund.2
  rw [UArc.scale_z, UArc.scale_hi, mul_div_cancel_left₀ _ (pow_pos pw 3).ne',
    high_usim pw, de]
  exact hi.weaken (by trop [fast, h.pos, pw]) hx

end

open Occupation

lemma jointSpeeds : JointSpeeds := by
  intro n d p q pace m hm total
  have : Nontrivial (Fin n) := by cases pace <;> infer_instance
  obtain ⟨tag, P, _, protect⟩ := exists_protection pace total
  have pos (i) : 0 < scale i := Real.exp_pos _
  by_contra fail
  let := World.standard
  obtain ⟨X, xp, big⟩ := exists_unlimited

  -- Violate with a huge log exponent and a generic trajectory.
  obtain ⟨z, cen, out, k, good⟩ :
      ∃ z : Ul (Phase (Fin n) d),
        std (fun z => m.com z) z = 0 ∧
        ¬ std (fun x => Bound (d := d) m ((p : ℝ) / q) (x / q)) X z ∧
        ∃ k, ∀ i, k ≤ std scale i →
          USolvent m univ (std scale i) (std tax i) (fun j => std (P j) (std extent i)) z := by
    transfer [xp]
    rename_i i
    generalize X.rep i = x
    intro xp
    have hn : 0 ≤ x / q := div_nonneg xp.le (Nat.cast_nonneg q)
    obtain ⟨e, ne⟩ := not_forall.mp (mt (And.intro hn) (not_exists.mp fail _))
    obtain ⟨j, nj⟩ := not_forall.mp ne
    have solvent := ae_solvent hm e j pos tax_pos tax_sum (fun i k => P k (extent i)) scale
    obtain ⟨z, out, hz, funded⟩ := ((not_eventually.mp nj).and_eventually
      ((m.ae_mem_locus _).and solvent)).exists
    simp only [← funext_iff, exists_eq_left]
    exact ⟨z, (m.mem_locus_joint.mp hz).2.1, out, funded (Classical.not_imp.mp out).1⟩

  obtain ⟨a, ha, tail⟩ : ∃ a ∈ m.utimes z, ∀ {t}, Late m z a t →
      0 ≤ m.uRS (track m z t) ∧ 1 ≤ R m z t := by
    transfer [out]
    intro out
    have h := (Classical.not_imp.mp out).1
    obtain ⟨a, ha, _, tail⟩ := ((m.vf d).eventually_endFilter_iff h.mem).mp
      (((h.tendsto_radSpeed hm).eventually (eventually_ge_atTop 0)).and
        ((h.tendsto_radius hm).eventually (eventually_ge_atTop 1)))
    exact ⟨a, ha, fun t ht => tail t ht.1 ht.2⟩
  exact impossible ⟨hm, total, pace, xp, big, cen, out, ha, tail⟩ protect k good

/-- The radial speed limit of Paper I (SA:S). -/
public theorem speedLimits : SpeedLimits := jointSpeeds.limits

end OAI.MathematicalPhysics.NewtonianGravity.One.SA
