module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinFar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Sampling, interpolation and angular cancellation

Part of the reflecting proof: `PlayLaw` and `SpinFar`.

For play, our main estimate here is about ordinary finite interpolation
on an arithmetic progression (`newton`). It's important that it
is stable **without loss**, at any chosen radius.

* First we deduce uniqueness and bounds from clock samples.
  Around zero we can find a progression of clock ticks sized at
  any radius (up to the native clock resolution).
* Then come several arguments about patching or approximating arcs,
  to which such bounds are crucial. For instance, uniform limits of
  plays are plays: by norming on samples, *the interpolants themselves*
  converge. For antidifference we patch smaller windows, on each of
  which elementary polynomial primitives suffice.
* Finally for the rotation argument:
  - On the angle alone, slow play after rotation amounts to sampling
    with period **inside** the play window. Thus the arc interpolant
    equals a constant, since the multiples of this period already
    suffice by norming and analytic continuation. So the function
    does not change if the angle advances by any number of ticks
    within the window. A small residual angle reached this way lives
    inside the angular regularity radius. Apply arc uniqueness again
    in the angle variable, then FTC.
  - Apply this argument to a sum over the whole lattice: shifting by
    n sites permits dialing back the angle at all sites that move.
    We handle edges by taking an angular difference (supported on
    moving sites), and recover the result by periodic averaging.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section
section
open ZoomCalc

namespace Sampling

variable [Zoom]

/-! ## Stable interpolation -/

/-- Stable interpolation at t, from k samples spaced by s.
To prove it, reconstruct f(0) exactly and apply induction to the
remaining arc divided by its variable (Newton interpolation).
At the remaining nodes division by the variable costs no net loss,
since we get back a factor of t. -/
theorem newton [ArcTheory] {r : ℝ} (hr : 0 < r) {s t : K}
    (hs : ExactPrice r s) (ht : Price r t) (k : ℕ) :
    ∃ w : Fin k → K, (∀ j, Price 0 (w j)) ∧ (k ≠ 0 → ∑ j, w j = 1) ∧
      ∀ (f : K → K) (q : ℝ), Arc f → (∀ z, Price (r/2) z → Price q (f z)) →
        Price (q + k * (r/2)) (f t - ∑ j, w j * f (s * j.val)) := by
  induction k generalizing t with
  | zero =>
    refine ⟨fun _ => 0, fun _ => .zero, fun h => (h rfl).elim, fun f q _ h => ?_⟩
    simpa using h t (ht.mono (half_le_self hr.le))
  | succ k ih =>
    obtain ⟨w, hw, _, he⟩ := ih (ht.sub hs.price)
    let x (j : Fin k) := s * j.succ.val
    have hx (j) : ExactPrice r (x j) := by
      have hp : (j.succ.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simpa only [add_zero, map_natCast] using hs.mul (ExactPrice.real hp)
    let v (j : Fin k) := w j * (t / x j)
    have hv (j) : Price 0 (v j) := by simpa using (hw j).mul (ht.div (hx j).low)
    refine ⟨Fin.cons (1 - ∑ j, v j) v, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases
      · simpa only [Fin.cons_zero] using Price.one.sub (.sum (fun j _ => hv j))
      · simp only [Fin.cons_succ]
        exact hv _
    · intro _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
    · intro f q hf h
      have e := he (fun z => shiftZ f (z + s)) (q - r/2)
        (hf.shift.comp (.add .id (.const _)) (fun _ hz => High.add hz (hs.price.high hr)))
        (fun z hz => hf.price_shift_of_bound (half_pos hr) h _
          (hz.add (hs.price.mono (half_le_self hr.le))))
      simp only [sub_add_cancel] at e
      have e' := ht.mul e
      rw [show r + (q - r/2 + k*(r/2)) = q + (↑(k+1 : ℕ) : ℝ) * (r/2) by
            rw [Nat.cast_add, Nat.cast_one]; ring,
          mul_sub, Finset.mul_sum] at e'
      have sx (z) : z * shiftZ f z = f z - f 0 := smul_shiftZ f z
      rw [sx] at e'
      have step (j : Fin k) :
          t * (w j * shiftZ f (s * j.val + s)) = v j * f (x j) - v j * f 0 := by
        rw [show s * j.val + s = x j by simp [x, mul_add], ← mul_sub, ← sx]
        unfold v
        rw [mul_assoc, ← mul_assoc (t / x j), div_mul_cancel₀ _ (hx j).ne_zero, mul_left_comm]
      simp only [step, Finset.sum_sub_distrib, ← Finset.sum_mul] at e'
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
        Nat.cast_zero, mul_zero, sub_mul, one_mul]
      convert e' using 1
      abel

variable [ArcTheory] {r p : ℝ} {s t : K}

omit [Zoom] [ArcTheory] in
private theorem enough (hr : 0 < r) (p q : ℝ) :
    ∃ k : ℕ, k ≠ 0 ∧ p ≤ q + k * (r/2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((p-q)/(r/2))
  refine ⟨k+1, Nat.succ_ne_zero _, ?_⟩
  rw [← sub_le_iff_le_add', ← div_le_iff₀ (half_pos hr)]
  exact hk.le.trans (Nat.cast_le.mpr (Nat.le_succ _))

/-- Gauss norming from infinitely many samples. -/
private theorem norming {f : K → K}
    (hr : 0 < r) (hs : ExactPrice r s) (hf : Arc f)
    (h : ∀ n : ℕ, Price p (f (s*n))) (ht : Price r t) :
    Price p (f t) := by
  obtain ⟨q, hq⟩ := hf.exists_price (half_pos hr)
  obtain ⟨k, _, hk⟩ := enough hr p q
  obtain ⟨w, hw, _, e⟩ := newton hr hs ht k
  have hs' : Price p (∑ j, w j * f (s * j.val)) :=
    .sum fun j _ => by simpa using (hw j).mul (h j.val)
  simpa only [sub_add_cancel] using ((e f q hf hq).mono hk).add hs'

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]

private theorem identity {f g : K → E} (hf : Arc f) (hg : Arc g) (hne : s ≠ 0)
    (hs : s ∈ delta) (h : ∀ n : ℕ, f (s * n) = g (s * n)) :
    Set.EqOn f g delta := by
  obtain ⟨r, he⟩ := exists_exact hne
  have hr : 0 < r := lt_of_not_ge fun hle => he.low ((mem_delta.mp hs).mono hle)
  intro t ht
  apply eq_of_price
  intro q
  refine Gauze.price fun e => ?_
  have same : e (f t) = e (g t) := by
    apply (e.arc hf).eqOn_of_eventuallyEq (e.arc hg) _ ht
    apply mem_nhdsZ.mpr
    refine ⟨r, fun u hu => eq_of_price (fun p => ?_)⟩
    have hu' : Price r u := by simpa using (mem_disc.mp hu).price
    exact norming (t := u) (f := fun z => e (f z) - e (g z)) hr he ((e.arc hf).sub (e.arc hg))
      (fun n => by simp only [h n, sub_self]; exact .zero) hu'
  rw [e.sub, same, sub_self]
  exact .zero

/-! ## Clock samples -/

omit [ArcTheory] in
theorem tick_floor (hp : p < 0) : ExactPrice p (K.floor (mon p)) := by
  have bd : Price 0 (mon p - K.floor (mon p)) := by
    apply Price.one.of_abs_le
    rw [abs_of_nonneg (sub_nonneg.mpr (K.floor_le _)), abs_one]
    exact sub_le_iff_le_add'.mpr (K.lt_floor_add_one _).le
  simpa only [sub_sub_cancel] using (ExactPrice.mon p).sub (bd.high hp)

omit [ArcTheory] in
private theorem progression (hp : 0 < p) (ht : t ∈ delta) :
    ∃ (r : ℝ) (m : K), 0 < r ∧ Price r t ∧ ExactPrice r (mon p * m) ∧
      ∀ n : ℕ, IntK (m * n) ∧ High (-p) (m * n) := by
  obtain ⟨s, hs, ht⟩ := mem_delta.mp ht
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hp hs)
  let m := K.floor (mon (r-p))
  have he : ExactPrice (r-p) m := tick_floor (sub_neg.mpr (lt_min_iff.mp hr').1)
  refine ⟨r, m, hr, ht.mono (lt_min_iff.mp hr').2.le, ?_, fun n => ⟨.mul (.floor _) (.natCast _), ?_⟩⟩
  · simpa using (ExactPrice.mon p).mul he
  · apply (he.price.mul (.natCast n)).high
    simpa using hr

private theorem sample_price {f : K → E} (hf : Arc f) (hp : 0 < p)
    (h : ∀ n, IntK n → High (-p) n → Price r (f (mon p * n))) (t : K) (ht : t ∈ delta) :
    Price r (f t) := by
  obtain ⟨s, m, hs, ht, he, hm⟩ := progression hp ht
  refine Gauze.price fun e => norming (f := fun z => e (f z)) hs he (e.arc hf) ?_ ht
  intro n
  simpa only [mul_assoc] using e.price (h _ (hm n).1 (hm n).2)

/-- Approximation weights are universal across targets and arcs. -/
private theorem interpolate (hp : 0 < p) (ht : t ∈ delta) (r q : ℝ) :
    ∃ (k : ℕ) (n w : Fin k → K),
      (∀ j, IntK (n j)) ∧ (∀ j, High (-p) (n j)) ∧ (∀ j, Price 0 (w j)) ∧
      (∑ j, w j) = 1 ∧
      ∀ {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
        {f : K → E}, Plays p f →
        (∀ n, IntK n → High (-p) n → Price r (f n)) →
        Price q (playArc p f t - ∑ j, w j • f (n j)) := by
  obtain ⟨s, m, hs, ht, he, hm⟩ := progression hp ht
  obtain ⟨k, hk, hs'⟩ := enough hs q r
  obtain ⟨w, hw, hu, hy⟩ := newton hs he ht k
  refine ⟨k, (fun j => m * j.val), w, fun _ => (hm _).1, fun _ => (hm _).2, hw, hu hk, ?_⟩
  intro F _ _ _ _ _ f hf h
  have ha : ∀ z ∈ delta, Price r (playArc p f z) := by
    refine sample_price hf.arc hp ?_
    intro n hn hh
    rw [hf.samples n hn hh]
    exact h n hn hh
  have sam (n : ℕ) := hf.samples _ (hm n).1 (hm n).2
  refine Gauze.price fun e => ?_
  have g := hy _ r (e.arc hf.arc) (fun _ hz => e.price (ha _ (hz.high (half_pos hs))))
  simpa only [mul_assoc, sam, e.sub, e.sum, e.smul, smul_eq_mul] using g.mono hs'

omit [Gauze E] in
private theorem lifted [Cart E]
    {A R S : Type} [Reps A R] [Reps E S] [AddCommGroup S] [Module ℝ S] [RepsCart E S]
    {f : A → K → E} {U : Set A}
    (hp : 0 < p) (hf : ∀ x ∈ U, Plays p (f x))
    (hb : ∀ x ∈ U, ∀ n, IntK n → High (-p) n → Price r (f x n))
    (hl : ∀ n, IntK n → High (-p) n → LiftsOn (fun x => f x n) U)
    (ht : t ∈ delta) :
    LiftsOn (fun x => playArc p (f x) t) U := by
  apply LiftsOn.limit
  intro q
  obtain ⟨k, n, w, hi, hn, _, _, h⟩ := interpolate hp ht r q
  exact ⟨_, LiftsOn.sum (fun j _ => .smul (.const (w j)) (hl _ (hi j) (hn j))),
    fun x hx => (h (hf x hx) (hb x hx)).sub_symm⟩

/-! ## Closure and continuation -/

private theorem approximation {f : K → E} (hp : 0 < p)
    (h : ∀ q : ℝ, ∃ g, Plays p g ∧ ∀ n, IntK n → High (-p) n → Price q (f n - g n)) :
    Plays p f := by
  choose g hg he using (fun i : ℕ => h i)
  let a (i : ℕ) := playArc p (g i)
  have ha (i) : Arc (a i) := (hg i).arc
  have hs (i) : PlaySamples p (g i) (a i) := (hg i).samples
  have ex (t : K) (ht : t ∈ delta) : ∃ x, Convs (fun i => a i t) x := by
    apply PriceCauchy.complete
    intro q
    obtain ⟨k, hk⟩ := exists_nat_gt q
    refine ⟨k, fun i hi j hj =>
      sample_price (f := fun t => a i t - a j t) ?_ hp ?_ t ht⟩
    · refine Gauze.arc fun e => ?_
      simp only [e.sub]
      exact (e.arc (ha i)).sub (e.arc (ha j))
    · intro n hn hh
      rw [hs i n hn hh, hs j n hn hh]
      exact ((he i n hn hh).sub_symm.mono (hk.le.trans (Nat.cast_le.mpr hi))).sub_trans
        ((he j n hn hh).mono (hk.le.trans (Nat.cast_le.mpr hj)))
  choose! b hb using ex
  refine ⟨b, Gauze.arc (fun e => ?_), fun n hn hh => ?_⟩
  · exact arc_of_convs (fun i => e.arc (ha i)) (fun t ht => e.convs (hb t ht))
  · apply (hb _ (playTick hh)).uniq
    intro q
    obtain ⟨k, hk⟩ := exists_nat_gt q
    refine (Filter.eventually_ge_atTop k).mono ?_
    intro i hi
    change Price q (a i _ - _)
    rw [hs i n hn hh]
    exact (he i n hn hh).sub_symm.mono (hk.le.trans (Nat.cast_le.mpr hi))

private theorem compatibility {f : K → E} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hf : Plays p f) (hg : Plays q f)
    (n : K) (hn : High (-p) n) :
    playArc p f (mon p * n) = playArc q f (mon q * n) := by
  have tick (x : K) : mon (q - p) * (mon p * x) = mon q * x := by
    rw [← mul_assoc, ← mon_add, sub_add_cancel]
  have ha : Arc (fun t => playArc q f (mon (q - p) * t)) := by
    have hm := (Price.mon (q-p)).mono (sub_nonneg.mpr hpq)
    refine Gauze.arc fun e => (e.arc hg.arc).comp (.mul (.const _) .id) ?_
    intro t ht
    change High 0 _
    simpa using hm.mul_high (mem_delta.mp ht)
  rw [← tick]
  refine identity hf.arc ha (mon_pos p).ne' ((Price.mon p).high hp) ?_ (playTick hn)
  intro k
  have hk := (Price.natCast (A := K) k).high (neg_neg_of_pos hp)
  rw [tick, hf.samples _ (.natCast _) hk, hg.samples _ (.natCast _) (hk.mono (neg_le_neg hpq))]

omit [Zoom] [ArcTheory] in
private theorem closer (hp : 0 < p) (hr : -p < r) :
    ∃ q, 0 < q ∧ q < p ∧ -q < r := by
  obtain ⟨q, hq, hqp⟩ := exists_between (max_lt hp (neg_lt.mp hr))
  exact ⟨q, (max_lt_iff.mp hq).1, hqp, neg_lt.mp (max_lt_iff.mp hq).2⟩

private theorem shrink {f : K → E} (hp : 0 < p)
    (h : ∀ q, 0 < q → q < p → Plays q f) : Plays p f := by
  -- First glue the extensions in the original variable n.
  have near (n : K) (hn : High (-p) n) : ∃ q, 0 < q ∧ q < p ∧ High (-q) n := by
    obtain ⟨r, hr, hn⟩ := hn
    obtain ⟨q, hq, hqp, hqr⟩ := closer hp hr
    exact ⟨q, hq, hqp, hn.high hqr⟩
  have ex (n : K) : ∃ x, ∀ q, 0 < q → q < p → High (-q) n → x = playArc q f (mon q * n) := by
    by_cases hn : High (-p) n
    · obtain ⟨r, hr, hrp, hrn⟩ := near n hn
      refine ⟨playArc r f (mon r * n), fun q hq hqp hqn => ?_⟩
      rcases le_total r q with d | d
      · exact compatibility hr d (h r hr hrp) (h q hq hqp) _ hrn
      · exact (compatibility hq d (h q hq hqp) (h r hr hrp) _ hqn).symm
    · exact ⟨0, fun _ _ hqp hqn => (hn (hqn.mono (neg_le_neg hqp.le))).elim⟩
  choose g hg using ex
  refine ⟨fun t => g (mon (-p) * t), Gauze.arc (fun e => ?_), fun n hi hn => ?_⟩
  · -- Scalar observation on a closed disk: use the arc at an intermediate rate.
    intro r hr m
    obtain ⟨q, hq, hqp, hqr⟩ := closer hp (lt_add_of_pos_right (-p) hr)
    obtain ⟨P, hP⟩ := (e.arc (h q hq hqp).arc) (q + (-p + r)) (neg_lt_iff_pos_add'.mp hqr) m
    refine ⟨P.comp (Polynomial.C (mon q * mon (-p)) * Polynomial.X), fun t ht => ?_⟩
    have hn := (Price.mon (-p)).mul ht
    beta_reduce
    rw [hg _ q hq hqp (hn.high hqr), Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_assoc]
    exact hP _ ((Price.mon q).mul hn)
  · obtain ⟨q, hq, hqp, hqn⟩ := near n hn
    beta_reduce
    rw [← mul_assoc, ← mon_add, neg_add_cancel, mon_zero, one_mul, hg n q hq hqp hqn]
    exact (h q hq hqp).samples n hi hqn

/-! ## Antidifference

It will suffice to work at arbitrarily slightly smaller clock windows.
There we can uniformly approximate the given difference, to arbitrarily
high price, by a polynomial. Then simply take a polynomial antidifference.
No estimate on its coefficients is needed, since on samples we can
telescope, and then we finish by closure.
-/

section
open Polynomial

omit [ArcTheory]

private theorem anti_pow (n : ℕ) :
    ∃ Q : Polynomial K, ∀ x : K, Q.eval (x + 1) - Q.eval x = x ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    choose! Q hQ using ih
    let c (j) : K := ↑((n+1).choose j)
    let R := ∑ j ∈ Finset.range n, Q j * C (c j)
    have hne : c n ≠ 0 := by
      simp only [c, Nat.choose_succ_self_right]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine ⟨(X ^ (n+1) - R) * C (c n)⁻¹, fun x => ?_⟩
    have hR : R.eval (x+1) - R.eval x = ∑ j ∈ Finset.range n, x^j * c j := by
      simp only [R, eval_finsetSum, eval_mul, eval_C, ← Finset.sum_sub_distrib, ← sub_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [hQ j (Finset.mem_range.mp hj)])
    have e := add_pow x 1 (n+1)
    simp only [one_pow, mul_one, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at e
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, ← sub_mul]
    rw [sub_sub_sub_comm, hR, e, add_sub_cancel_right, add_sub_cancel_left, mul_inv_cancel_right₀ hne]

private theorem anti (P : Polynomial K) :
    ∃ Q : Polynomial K, ∀ x, Q.eval (x + 1) - Q.eval x = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add P R ip ir =>
    obtain ⟨Q, hQ⟩ := ip
    obtain ⟨S, hS⟩ := ir
    exact ⟨Q + S, fun x => by rw [eval_add, eval_add, eval_add, add_sub_add_comm, hQ, hS]⟩
  | monomial n a =>
    obtain ⟨Q, hQ⟩ := anti_pow n
    exact ⟨C a * Q, fun x => by rw [eval_mul, eval_mul, eval_C, eval_C, ← mul_sub, hQ, eval_monomial]⟩

private theorem lifts_poly (P : Polynomial K) : Lifts (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h g =>
    simp only [eval_add]
    exact h.add g
  | monomial n a =>
    simp only [eval_monomial]
    exact .mul (.const _) (.pow .id n)

end

section
open Ultra
omit [ArcTheory]

omit [Zoom] in
private theorem step (g : ℝ → ℝ) (N : ℤ) :
    ∃ J : ℤ, |(J : ℝ)| ≤ |(N : ℝ)| ∧
      |g N - g 0| ≤ |(N : ℝ) * (g (J + 1 : ℝ) - g J)| := by
  let d (j : ℤ) := |g (j + 1 : ℝ) - g j|
  obtain ⟨j, hj, hd⟩ := Finset.exists_max_image (Finset.Icc (-|N|) |N|) d
    (Finset.nonempty_Icc.mpr (neg_le_self (abs_nonneg _)))
  have aux (a b : ℤ) (ha : -|N| ≤ a) (hab : a ≤ b) (hb : b ≤ |N|) :
      |g b - g a| ≤ ((b : ℝ) - a) * d j := by
    induction b, hab using Int.leInduction with
    | base => simp
    | succ b hab ih =>
      rw [Int.cast_add, Int.cast_one, add_sub_right_comm, add_mul, one_mul, add_comm _ (d j)]
      have hb' : b ≤ |N| := (Int.le_add_one (h := le_rfl)).trans hb
      exact (abs_sub_le _ (g b) _).trans
        (add_le_add (hd b (Finset.mem_Icc.mpr ⟨ha.trans hab, hb'⟩)) (ih hb'))
  refine ⟨j, ?_, ?_⟩
  · exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hj)
  · rw [abs_mul]
    rcases le_total 0 N with h | h
    · rw [abs_of_nonneg (show 0 ≤ (N : ℝ) by exact_mod_cast h)]
      simpa using aux 0 N (neg_nonpos.mpr (abs_nonneg _)) h (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonpos (Int.cast_nonpos.mpr h)]
      simpa using aux N 0 (neg_abs_le _) h (abs_nonneg _)

/-- Telescope with lattice shifts over the integer window. -/
theorem telescope {f : K → K} (hp : 0 < p)
    (hl : LiftsOn f {n | IntK n ∧ High (-p) n})
    (hr : ∀ n, IntK n → High (-p) n → Price r (f (n+1) - f n))
    {n : K} (hn : IntK n) (hh : High (-p) n) :
    Price (r - p) (f n - f 0) := by
  obtain ⟨g, hg⟩ := hl
  obtain ⟨N, hN⟩ := hn
  let J : Hy ℤ := (step g N).choose
  have bd : Ev (|(J : ℝ)| ≤ |(N : ℝ)|) := .of_forall (step g N).choose_spec.1
  have hv : Moderate (↑J) := hN.moderate.of_bound (.of_abs_le bd)
  obtain ⟨j, hj⟩ := hv.exists_value
  have hi : IntK j := ⟨_, hj⟩
  have hj' := hh.of_abs_le (hj.abs.le hN.abs bd)
  have hj₁ := hj'.add ((Price.one (A := K)).high (neg_neg_of_pos hp))
  have hjg := (hg (a := j+1) ⟨hi.add .one, hj₁⟩ (hj.add .one)).sub (hg ⟨hi, hj'⟩ hj)
  have hng := (hg (a := n) ⟨⟨_, hN⟩, hh⟩ hN).sub (hg (a := 0) ⟨.zero, .zero⟩ .zero)
  rw [sub_eq_neg_add]
  exact (hh.price.mul (hr j hi hj')).of_abs_le
    (hng.abs.le (hN.mul hjg).abs (.of_forall (step g N).choose_spec.2))

end

open Polynomial in
private theorem difference {f : K → K} (hp : 0 < p)
    (hl : LiftsOn f {n | IntK n ∧ High (-p) n})
    (hd : Plays p (fun n => f (n+1) - f n)) :
    Plays p f := by
  refine shrink hp (fun q hq hqp => approximation hq (fun m => ?_))
  obtain ⟨P, hP⟩ := hd.arc (p + -q) (sub_pos.mpr hqp) (m+q)
  obtain ⟨Q, hQ⟩ := anti (P.comp (C (mon p) * X))
  let err n := f n - Q.eval n
  have hsmall {n : K} (hh : High (-q) n) := hh.mono (neg_le_neg hqp.le)
  have lift : LiftsOn err {n | IntK n ∧ High (-q) n} :=
    (hl.mono (fun _ h => ⟨h.1, hsmall h.2⟩)).sub
      ((lifts_poly Q).mono (Set.subset_univ _))
  have dif (n) (hn : IntK n) (hh : High (-q) n) : Price (m+q) (err (n+1) - err n) := by
    have h := hP _ ((Price.mon p).mul hh.price)
    rw [hd.samples n hn (hsmall hh)] at h
    unfold err
    rw [sub_sub_sub_comm, hQ, eval_comp, eval_mul, eval_C, eval_X]
    exact h
  refine ⟨fun n => Q.eval n + err 0, ?_, fun n hn hh => ?_⟩
  · apply Plays.add _ (.const _)
    refine ⟨_, Arc.poly (Q.comp (C (mon q)⁻¹ * X)), fun n _ _ => ?_⟩
    beta_reduce
    rw [eval_comp, eval_mul, eval_C, eval_X, inv_mul_cancel_left₀ (mon_pos q).ne']
  · have h := telescope hq lift dif hn hh
    rw [add_sub_cancel_right] at h
    simpa only [sub_add_eq_sub_sub] using h

end Sampling

open Sampling in
theorem playLaw [ArcTheory] : PlayLaw where
  arc_unique := identity
  arc_price := sample_price
  interp := interpolate
  shrink := shrink
  of_approx := approximation
  lift := lifted
  difference := difference

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.playLaw

section
open ZoomCalc

namespace Sampling

variable [Request] [Design] [Block]

/-! ## The two relevant rotation times

For the turning play we dial back the angle by `turnStep` per tick.
There are sufficiently many integer ticks in one arc to see both

* exact periodicity (twice the rotation period),
* a shift by a tiny angle (at tick 8).

The tiny angle itself lives strictly inside the assumed angular
regularity halo — only slightly smaller than the halo, and much
larger than, say, the reciprocal of the number of sites.
-/

private abbrev rate : ℝ := 0.01 * Jj
private abbrev width : ℝ := 0.004 * Jj
private abbrev tiny : K := 4 * K.pi / turnPeriod

omit [Block] in
private theorem jpos : 0 < Jj := Nat.cast_pos.mpr (c_pos (by decide))

omit [Block] in
private theorem rpos : 0 < rate := mul_pos (by norm_num) jpos

private theorem four : ExactPrice 0 (4 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (show (4 : ℝ) ≠ 0 by norm_num)

private theorem period_price : ExactPrice (-Jj / 200) turnPeriod := by
  have hn : -Jj / 200 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos jpos) (by norm_num)
  have hs := four.mul (tick_floor hn)
  rw [zero_add] at hs
  exact hs.add (Price.one.high hn)

private theorem period_high : High (-rate) (2 * turnPeriod) :=
  ((Price.ofNat 2).mul period_price.price).high (by unfold rate; linarith only [jpos])

private theorem period_int : IntK (2 * turnPeriod) := by
  have h4 : IntK (4 : K) := by exact_mod_cast IntK.natCast 4
  have h2 : IntK (2 : K) := by exact_mod_cast IntK.natCast 2
  exact h2.mul ((h4.mul (.floor _)).add .one)

private theorem tiny_scale : tiny / mon width ∈ delta :=
  (((four.mul .pi_const).div period_price).div (.mon width)).price.high
    (by unfold width; linarith only [jpos])

private theorem step_period :
    -(turnStep * (2 * turnPeriod)) = 4 * K.pi * -turnSeed := by
  have hn := period_price.ne_zero
  unfold turnStep
  field_simp
  ring

private theorem step_eight :
    turnStep * 8 = 4 * K.pi - tiny := by
  have hn := period_price.ne_zero
  unfold turnStep tiny
  field_simp
  unfold turnPeriod
  ring

/-! ## Angle-only cancellation -/

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
variable [PlayLaw]

private theorem tiny_eq {f : K → E}
    (hp : ∀ θ n, IntK n → f (θ + 4 * K.pi * n) = f θ)
    {θ : K} (hs : Plays rate (fun n => f (θ - turnStep * n))) (k : ℕ) :
    f (θ + tiny * k) = f θ := by
  obtain ⟨a, ha, he⟩ := hs
  have jump : ∀ n : ℕ, a (mon rate * (2 * turnPeriod) * n) = f θ := by
    intro n
    have hh := period_high.mul_price (Price.natCast n)
    rw [add_zero] at hh
    rw [mul_assoc, he _ (period_int.mul (.natCast n)) hh]
    beta_reduce
    rw [sub_eq_add_neg, ← mul_assoc, ← neg_mul, step_period, mul_assoc]
    exact hp _ _ ((IntK.floor _).neg.mul (.natCast _))
  have hi : IntK (8 : K) := by exact_mod_cast IntK.natCast 8
  have hh : High (-rate) (8 * (k : K)) :=
    ((Price.ofNat 8).mul (Price.natCast k)).high (by simpa using rpos)
  have eq := PlayLaw.arc_unique ha (.const (f θ))
    (mul_ne_zero (mon_pos rate).ne' (mul_ne_zero (by norm_num) period_price.ne_zero))
    (playTick period_high) jump (playTick hh)
  rw [he _ (hi.mul (.natCast k)) hh] at eq
  rw [← hp _ (-(k : K)) (.neg (.natCast _))]
  convert eq using 2
  rw [← mul_assoc, step_eight]
  ring

variable [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
variable [IntegrationTheory]

private theorem one {f : K → E} (hl : Lifts f)
    (hp : ∀ θ n, IntK n → f (θ + 4 * K.pi * n) = f θ)
    (ha : ∀ θ, Arc (fun z => f (θ + mon width * z)))
    (hs : ∀ θ, Plays rate (fun n => f (θ - turnStep * n))) (θ : K) :
    f θ = f 0 := by
  have hne : tiny / mon width ≠ 0 :=
    div_ne_zero (div_ne_zero (mul_ne_zero four.ne_zero K.pi_pos.ne') period_price.ne_zero)
      (mon_pos width).ne'
  have hd (x : K) : HasDifZ f x 1 0 := by
    apply (HasDifZ.const (f x)).congr
    apply mem_nhdsZ.mpr
    refine ⟨width, fun y hy => ?_⟩
    have sam (k : ℕ) : f (x + mon width * (tiny / mon width * k)) = f x := by
      rw [← mul_assoc, mul_div_cancel₀ _ (mon_pos width).ne']
      exact tiny_eq hp (hs _) k
    have ht : (y-x) / mon width ∈ delta := by
      change High 0 _
      rw [div_eq_mul_inv]
      simpa using (mem_disc.mp hy).mul_price (ExactPrice.mon width).inv.price
    have eq := PlayLaw.arc_unique (ha x) (.const (f x)) hne tiny_scale sam ht
    change f x = f y
    simpa only [mul_div_cancel₀ _ (mon_pos width).ne', add_sub_cancel] using eq.symm
  have e : ∫ᶻ _ : K, (0 : E) ∂boxZ 0 θ = f θ - f 0 :=
    integralZ_eq_sub (hl.mono (Set.subset_univ _)) (.const _) (fun x _ => hd x)
  apply sub_eq_zero.mp
  simpa using e.symm

/-! ## Reindexing with edge collars -/

variable [Loom] [SiteTheory] [GenericTheory]

private def Inside (i : Site) : Prop :=
  mon (-rate) ≤ (i : K) ∧ (i : K) + mon (-rate) ≤ Loom.N

section
omit [PlayLaw] [IntegrationTheory]

omit [SiteTheory] [GenericTheory] in
private theorem no_zero : ¬ Inside 0 :=
  fun h => (mon_pos _).not_ge h.1

omit [SiteTheory] [GenericTheory] in
private theorem actual {n : K} (hn : IntK n) (i : Site) (hi : Inside (i.offset n)) :
    (i.offset n : K) = (i : K) + n := by
  by_cases h : 0 ≤ (i : K) + n ∧ (i : K) + n ≤ Loom.N
  · exact Site.offset_coe_ok hn h.1 h.2
  · rw [Site.offset, Site.pick_missing h] at hi
    exact (no_zero hi).elim

/-- Slide a sum with support protected by collars. We swap sums
against a translation kernel, much as for a permutation in `SiteBridge`.
Here we only need to check unique preimages in the interior. -/
private theorem slide {f : Site → E}
    (hl : Lifts f) (h : ∀ i, ¬ Inside i → f i = 0)
    {n : K} (hn : IntK n) (nh : High (-rate) n) :
    ∫ᶻ i, f (i.offset n) ∂siteZ = ∫ᶻ i, f i ∂siteZ := by
  let g (i j : Site) := if i.offset n = j then f j else 0
  calc
    _ = ∫ᶻ i, (∫ᶻ j, g i j ∂siteZ) ∂siteZ := integralZ_congr fun i _ => by
      rw [siteZ_single (i.offset n) (fun _ ne => ite_eq_right (Ne.symm ne))]
      exact (ite_eq_left rfl).symm
    _ = ∫ᶻ j, (∫ᶻ i, g i j ∂siteZ) ∂siteZ := by
      apply integralZ_swap_finite
      obtain ⟨F, hf⟩ := hl
      obtain ⟨J, hj⟩ := Site.lifts_offset hn
      exact ⟨fun x => if round (J x.1) = round x.2 then F x.2 else 0,
        fun _ hp _ hx => reads_ite (Site.eq_ev (hj hp.1 hx.fst) hx.snd)
          (hf hp.2 hx.snd) .zero⟩
    _ = _ := integralZ_congr fun j _ => by
      by_cases hj : Inside j
      · have hval := Site.offset_coe_high hj.1 hj.2 hn.neg nh.neg
        rw [siteZ_single (j.offset (-n))]
        · apply ite_eq_left
          rw [Site.offset_assoc hval, neg_add_cancel, Site.offset_zero]
        · intro i hi
          apply ite_eq_right
          intro e
          apply hi
          apply Site.ext
          rw [hval, ← e, actual hn i (e.symm ▸ hj), add_neg_cancel_right]
      · simp [g, h j hj]

end

variable [ArcTheory]

omit [PlayLaw] [IntegrationTheory] [SiteTheory] [GenericTheory] in
/-- When supported on the moving sites, automatically plays to the
rotating clock even seen from other centres. -/
private theorem plays_all {f : Site → K → E} {moving : Site → Prop}
    (hz : ∀ i, ¬ moving i → ∀ θ, f i θ = 0)
    (he : ∀ i, moving i → Inside i)
    (hs : ∀ i, moving i → ∀ θ, Plays rate (fun n => f (i.offset n) (θ - turnStep * n)))
    (i : Site) (θ : K) :
    Plays rate (fun n => f (i.offset n) (θ - turnStep * n)) := by
  by_cases h : ∃ m, IntK m ∧ High (-rate) m ∧ moving (i.offset m)
  · obtain ⟨m, hm, mh, hv⟩ := h
    have hval := actual hm i (he _ hv)
    apply ((hs _ hv (θ - turnStep * m)).shift hm.neg mh.neg).congr
    intro n _ _
    rw [Site.offset_assoc hval, add_neg_cancel_left,
      mul_add, mul_neg, ← sub_sub, sub_neg_eq_add, sub_add_cancel]
  · exact (Plays.const 0).congr fun n hn nh => (hz _ (fun e => h ⟨n, hn, nh, e⟩) _).symm

private theorem moving_sum {f : Site → K → E} {moving : Site → Prop}
    {q : ℝ} (hl : Lifts (Function.uncurry f)) (hq : Price q f)
    (hp : ∀ i θ n, IntK n → f i (θ + 4 * K.pi * n) = f i θ)
    (ha : ∀ i θ, Arc (fun z => f i (θ + mon width * z)))
    (hz : ∀ i, ¬ moving i → ∀ θ, f i θ = 0)
    (he : ∀ i, moving i → Inside i)
    (hs : ∀ i, moving i → ∀ θ, Plays rate (fun n => f (i.offset n) (θ - turnStep * n))) :
    ∀ θ, ∫ᶻ i, f i θ ∂siteZ = ∫ᶻ i, f i 0 ∂siteZ := by
  have lift (θ) : Lifts (fun i => f i θ) :=
    hl.comp (.pair .id (.const θ)) (Set.mapsTo_univ _ _)
  apply one (f := fun θ => ∫ᶻ i, f i θ ∂siteZ)
  · apply liftsOn_siteZ
    exact hl.comp (.pair (.snd .id) (.fst .id)) (Set.mapsTo_univ _ _)
  · exact fun θ n hn => integralZ_congr (fun i _ => hp i θ n hn)
  · exact fun θ => arc_integralZ_finite (fun i _ => ha i θ) (fun _ _ => lift _)
  · intro θ
    let g := fun n i => f (Site.offset i n) (θ - turnStep * n)
    have play : Plays rate (fun n => ∫ᶻ i, g n i ∂siteZ) :=
      .siteZ rpos (fun i => plays_all hz he hs i θ)
        (fun _ _ _ _ => hq _ _) (fun _ hn _ =>
          (lift _).comp (Site.lifts_offset hn) (Set.mapsTo_univ _ _))
    exact play.congr fun n hn nh =>
      slide (lift _) (fun i hi => hz i (fun hv => hi (he i hv)) _) hn nh

/-! ## General case by taking a difference -/

private theorem sum {f : Site → K → E} {q : ℝ} (moving : Site → Prop)
    (hl : Lifts (Function.uncurry f)) (hq : Price q f)
    (hp : ∀ i θ n, IntK n → f i (θ + 4 * K.pi * n) = f i θ)
    (ha : ∀ i θ, Arc (fun z => f i (θ + mon width * z)))
    (hz : ∀ i, ¬ moving i → ∀ θ, f i θ = f i 0)
    (he : ∀ i, moving i → Inside i)
    (hs : ∀ i, moving i → ∀ θ, Plays rate (fun n => f (i.offset n) (θ - turnStep * n)))
    (u : K) :
    ∫ᶻ i, f i u ∂siteZ = ∫ᶻ i, f i 0 ∂siteZ := by
  -- The difference profile is supported on moving sites. Apply
  -- the theorem to see its sum is independent of angle.
  let d i θ := f i (u + θ) - f i θ
  have hd : ∀ θ, ∫ᶻ i, d i θ ∂siteZ = ∫ᶻ i, d i 0 ∂siteZ := by
    apply moving_sum (q := q) _ _ _ _ _ he
    · intro i hi θ
      simpa only [d, ← add_sub_assoc] using (hs i hi (u + θ)).sub (hs i hi θ)
    · exact (hl.comp (.pair (.fst .id) (.add (.const u) (.snd .id)))
        (Set.mapsTo_univ _ _)).sub hl
    · exact fun _ _ => (hq _ _).sub (hq _ _)
    · intro i θ n hn
      simp only [d, ← add_assoc, hp _ _ _ hn]
    · intro i θ
      simpa only [d, ← add_assoc] using (ha i (u + θ)).sub (ha i θ)
    · intro i hi θ
      exact sub_eq_zero.mpr ((hz i hi _).trans (hz i hi θ).symm)
  -- Now average over the angle: this kills a difference.
  let y := fun x => ∫ᶻ i, f i (4 * K.pi * x) ∂siteZ
  have hy : PeriodicZ y := fun x n hn => integralZ_congr fun i _ => by
    simpa only [mul_add] using hp i (4 * K.pi * x) n (cartInt_k.mp hn)
  have yl : Lifts y := by
    apply liftsOn_siteZ
    exact hl.comp (.pair (.snd .id) (.mul (.const _) (.fst .id))) (Set.mapsTo_univ _ _)
  have avg := unitZ_translate (u / (4*K.pi)) hy yl
  have gap : ∀ x, y (x + u / (4*K.pi)) - y x =
      (∫ᶻ i, f i u ∂siteZ) - (∫ᶻ i, f i 0 ∂siteZ) := by
    intro x
    dsimp only [y]
    rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero four.ne_zero K.pi_pos.ne'),
      add_comm _ u]
    simpa only [d, add_zero, integralZ_sub] using hd (4*K.pi*x)
  have e : (∫ᶻ x, y (x + u / (4*K.pi)) - y x ∂unitZ) = 0 := by
    rw [integralZ_sub, avg, sub_self]
  simpa only [gap, integralZ_const, unitZ_mass, one_smul, sub_eq_zero] using e

end Sampling

theorem spinFar [ArcTheory] [PlayLaw] [GenericTheory] [IntegrationTheory] [SiteTheory]
    [Request] [Design] [Block] [Loom] : SpinFar where
  one := Sampling.one
  sum := Sampling.sum

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.spinFar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
