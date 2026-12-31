module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockSteps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockArrays
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Wick bootstrap

Propagating slow interpolation through the locking solves of the
reflecting proof (`ADS`, station equations).

Here is the obstacle. For a fixed-point solve whose contraction
factor is real, even linear convergence need not give increasing *price*;
we cannot propagate slowness by standard-many iterations. Nor do we
want nonstandard-many iterations, with their possible delocalization.

Instead:

* Prove a local error estimate using a barrier. Multiply a growing
  penalty by the maximum error *relative* to that penalty; near a hypothetical
  maximizing site it is almost constant, enabling contraction.
* For slowness (`PlaysAt`), use a **pointwise** Newton iteration on slowly
  varying errors. Combined with the barrier, this gives actual price gain
  at each step. We only need one scalar unknown per site. The Newton
  denominator uses response to a *constant* increment, not the diagonal
  of the Jacobian.

See `Wick.playsAt` and `Damps.barrier`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc

variable [Request] [Design] [Block] [Loom]
variable {p q r θ g : ℝ} {i j : Site}

/-- Radius r in logarithmic units. -/
def window (r : ℝ) (i : Site) := {j : Site | i.steps j ≤ mon (-r)}

theorem price_window (h : j ∈ window r i) : Price (-r) (i.steps j) :=
  (Price.mon _).of_le (Site.steps_nonneg _ _) h

theorem touch_window (h : j ∈ window r i) (hr : r < p) : Site.Touch p i j :=
  (price_window h).high (neg_lt_neg hr)

theorem window_of_touch (h : Site.Touch p i j) : j ∈ window p i :=
  (le_abs_self _).trans h.abs_lt_mon.le

theorem window_self (r : ℝ) (i : Site) : i ∈ window r i :=
  window_of_touch (Site.touch_self ..)

theorem lifts_window (r : ℝ) (i : Site) : Lifts (· ∈ window r i) :=
  (Site.lifts_steps_left i).int_le_const (fun _ _ => Site.steps_int ..) _

variable {T : (Site → K) → Site → K} {s : Set (Site → K)}
variable {x y z : Site → K} {W : Set Site}

/-- Condition for splicing arrays on a liftable predicate. -/
def Splices (s : Set (Site → K)) : Prop :=
  ∀ ⦃x y z⦄, x ∈ s → y ∈ s → Lifts z → (∀ k, z k = x k ∨ z k = y k) → z ∈ s

/-- The step at j gains g on differences supported away from W. -/
def Forgets (T : (Site → K) → Site → K) (s : Set (Site → K))
    (j : Site) (W : Set Site) (g : ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → ∀ ⦃q⦄, Price q (x - y) → Set.EqOn x y W →
    Price (q+g) (T x j - T y j)

theorem Forgets.enlarge (h : Forgets T s j W g) {W'} (hw : W ⊆ W') :
    Forgets T s j W' g :=
  fun _ _ hx hy _ hq he => h hx hy hq (he.mono hw)

theorem Forgets.mono (h : Forgets T s j W g) {s' g'} (hs : s' ⊆ s) (hg : g' ≤ g) :
    Forgets T s' j W g' :=
  fun _ _ hx hy _ hq he => (h (hs hx) (hs hy) hq he).mono (by karith [hg])

variable [GenericTheory]

theorem Damps.patch (d : Damps θ T s) (hs : Splices s)
    (hw : Lifts (· ∈ W)) (ne : W.Nonempty) (f : Forgets T s j W g)
    (hx : x ∈ s) (hy : y ∈ s) (qxy : Price q (x - y)) :
    ∃ k ∈ W, ∃ e, Price (q+g) (T x j - T y j - e) ∧
      |e| ≤ K.real θ * |x k - y k| := by
  classical
  let z k := if k ∈ W then y k else x k
  have hz : z ∈ s := hs hx hy (hw.if_then_else (d.input hy) (d.input hx))
    (fun k => by dsimp [z]; split <;> simp)
  have p : Price (q+g) (T z j - T y j) := by
    apply f hz hy _ (fun _ h => ite_eq_left h)
    intro k
    rw [Pi.sub_apply]
    dsimp [z]
    split
    · rw [sub_self]; exact .zero
    exact qxy k
  obtain ⟨k, hk, hb⟩ : ∃ k ∈ W, size (x-z) ≤ |x k - y k| := by
    obtain ⟨k, e⟩ := exists_size (x-z)
    rw [← e, Pi.sub_apply]
    by_cases hk : k ∈ W
    · exact ⟨k, hk, by rw [show z k = y k from ite_eq_left hk]⟩
    obtain ⟨u, hu⟩ := ne
    exact ⟨u, hu, by rw [show z k = x k from ite_eq_right hk, sub_self, abs_zero]; exact abs_nonneg _⟩
  exact ⟨k, hk, _, by rwa [sub_sub_sub_cancel_left],
    (d.abs_bound hx hz j).trans (mul_le_mul_of_nonneg_left hb d.nonnegK)⟩

theorem Damps.locality (d : Damps θ T s) (hs : Splices s)
    (hw : Lifts (· ∈ W)) (ne : W.Nonempty) (f : Forgets T s j W g)
    (hx : x ∈ s) (hy : y ∈ s) (qxy : Price q (x - y))
    (here : ∀ k ∈ W, Price (q+g) (x k - y k)) :
    Price (q+g) (T x j - T y j) := by
  obtain ⟨k, hk, e, he, le⟩ := d.patch hs hw ne f hx hy qxy
  have p := (Price.real θ).mul (here k hk).abs
  rw [zero_add] at p
  have pe := p.of_abs_le (le.trans (le_abs_self _))
  simpa only [sub_add_cancel] using he.add pe

/-! ## Barrier -/

/-- Relative-error barrier. The premise at a candidate dangerous site j:
absorb its error up to price q+g against a neighbor's error times θ. A
neighbor of the center i also counts: this allows coupling to the primary
row in a comparison centered there. -/
theorem barrier_estimate (hz : Lifts z) (qz : Price q z)
    (nn : 0 ≤ θ) (lt : θ < 1) (width : r + g < p)
    (near : ∀ j, Site.Touch p i j →
      ∃ k ∈ window r j ∪ window r i, ∃ e, Price (q+g) (z j - e) ∧
        |e| ≤ K.real θ * |z k|) :
    Price (q+g) (z i) := by
  let s := p-g
  let w k := 1 + mon s * i.steps k
  have nn' : 0 ≤ K.real θ := by simpa using K.real_strictMono.monotone nn
  have ge k : 1 ≤ w k :=
    le_add_of_nonneg_right (mul_nonneg (mon_pos s).le (Site.steps_nonneg ..))
  have pos k := one_pos.trans_le (ge k)
  have lw : Lifts w := .add (.const _) (.mul (.const _) (Site.lifts_steps_left i))
  obtain ⟨j, -, max⟩ := Site.compact.exists_isMaxOn Set.univ_nonempty
    (hz.abs.div lw (fun k _ => (pos k).ne'))
  let m := |z j| / w j
  have mn : 0 ≤ m := div_nonneg (abs_nonneg _) (pos _).le
  have mw k : |z k| ≤ m * w k := (div_le_iff₀ (pos k)).mp (max (Set.mem_univ k))
  suffices hm : Price (q+g) m by
    apply hm.of_abs_le
    simpa only [w, Site.steps_self, mul_zero, add_zero, mul_one, abs_of_nonneg mn] using mw i
  by_cases far : Low (-p) (i.steps j)
  · have lo : Low (-g) (w j) := by
      have h := (ExactPrice.mon s).low.mul far
      rw [show s + -p = -g by dsimp [s]; karith] at h
      apply h.of_abs_le
      rw [abs_of_nonneg (mul_nonneg (mon_pos _).le (Site.steps_nonneg ..))]
      exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)
    simpa only [sub_neg_eq_add] using (qz j).abs.div lo
  obtain ⟨k, hk, e, hp, he⟩ := near j (not_not.mp far)
  let ε := mon s * mon (-r)
  have wk : w k ≤ w j + ε := by
    dsimp [w, ε]
    rw [add_assoc, ← mul_add, add_le_add_iff_left]
    apply mul_le_mul_of_nonneg_left _ (mon_pos s).le
    rcases hk with h|h
    · exact (Site.steps_triangle ..).trans (add_le_add_right h _)
    · exact h.trans (le_add_of_nonneg_left (Site.steps_nonneg ..))
  have high : High 0 (K.real θ * ε) := ((Price.real θ).mul ((Price.mon s).mul (.mon (-r)))).high
    (by dsimp [s]; karith [width])
  let b := K.real (1-θ) + -(K.real θ * ε)
  have lp : Low 0 (K.real (1-θ)) := (ExactPrice.real (sub_pos.mpr lt).ne').low
  have nn1 : 0 < K.real (1-θ) := by
    simpa only [map_zero] using K.real_strictMono (sub_pos.mpr lt)
  have bp : 0 < b := by
    rw [show b = _ from (sub_eq_add_neg _ _).symm]
    exact sub_pos.mpr
      ((le_abs_self _).trans_lt ((high.abs_lt lp).trans_eq (abs_of_pos nn1)))
  have lo : Low 0 b := lp.add high.neg
  have cost := hp.abs.div lo
  rw [sub_zero] at cost
  apply cost.of_le mn
  rw [le_div_iff₀ bp]
  have l : b ≤ w j - K.real θ * w k := by
    dsimp [b]
    rw [map_sub, map_one] at nn1 ⊢
    karith [nn1 * ge j, nn' * wk]
  apply (mul_le_mul_of_nonneg_left l mn).trans
  rw [mul_sub, show m * w j = |z j| from div_mul_cancel₀ _ (pos j).ne']
  karith [nn' * mw k, he, abs_sub_abs_le_abs_sub (z j) e]

/-! ### Application to local contractions -/

/-- Local stability of a fixed point, assuming a price gain g away from
neighbors (radius r). Compare a test array with small residual near i
(radius p in log units), where p>r+g. -/
theorem Damps.barrier (d : Damps θ T s) (hs : Splices s)
    (hx : x ∈ s) (fix : T x = x) (hy : y ∈ s)
    (qxy : Price q (x - y)) (width : r + g < p)
    (forget : ∀ j, Site.Touch p i j → Forgets T s j (window r j ∪ window r i) g)
    (res : ∀ j, Site.Touch p i j → Price (q+g) (T y j - y j)) :
    Price (q+g) (x i - y i) := by
  refine barrier_estimate (z := x-y) ((d.input hx).sub (d.input hy)) qxy d.nonneg d.lt width
    (fun j hj => ?_)
  obtain ⟨k, hk, e, hp, he⟩ := d.patch hs ((lifts_window ..).or (lifts_window ..))
    ⟨j, Or.inl (window_self ..)⟩ (forget j hj) hx hy qxy
  refine ⟨k, hk, e, ?_, he⟩
  rw [fix, sub_right_comm] at hp
  rw [Pi.sub_apply, sub_right_comm]
  exact hp.sub_trans (res j hj)

/-! ## Wick iteration -/

/-- Structural hypotheses for the bootstrap.

* `x` fixed array; `s` admissible domain, typically liftable arrays
  in some box.
* `p` target Play exponent, `i` center; `r` smaller radius exponent
  for forgetting.
* `a` exponent of an interior ball about `x` and of the common
  increment used in the arc test.
* `g` price gain. We will need a slow seed agreeing with `x` on the
  halo to price strictly better than `a+g`. -/
structure Wick (T : (Site → K) → Site → K) (s : Set (Site → K)) (θ : ℝ)
    (x : Site → K) (i : Site) (p r a g : ℝ) : Prop where
  ppos : 0 < p
  interior : Site.Inner p i
  gain : 0 < g
  width : r + g < p
  splices : Splices s
  damps : Damps θ T s
  mem : x ∈ s
  fix : T x = x
  ball ⦃y : Site → K⦄ : Lifts y → Price a (x-y) → y ∈ s
  forget ⦃j : Site⦄ : Site.Touch p i j → Forgets T s j (window r j) g
  step ⦃y : Site → K⦄ : y ∈ s → Price a (x-y) → PlaysAt p i y → PlaysAt p i (T y)
  arc ⦃y : Site → K⦄ : y ∈ s → Price a (x-y) → Arc (fun t => T (fun j => y j + mon a * t))

namespace Wick

variable {a : ℝ}

section
variable [ArcTheory]

omit [GenericTheory] [Loom] in
private theorem secant {f : K → K} (ha : Arc f)
    (hp : ∀ t ∈ delta, Price a (f t)) (aq : a < q) {e : K} (he : Price q e) :
    Price (q + (q-a)) (f (e / mon a) - f 0 - (f (mon q / mon a) - f 0) / mon q * e) := by
  let u := e / mon a
  let v := mon q / mon a
  have lo := (ExactPrice.mon a).low
  have hu : Price (q-a) u := he.div lo
  have hv : Price (q-a) v := (Price.mon q).div lo
  have pos := sub_pos.mpr aq
  have h := ha.shift.price_sub (ha.price_shift hp) (hu.high pos) (hv.high pos) (hu.sub hv)
  have du : f u - f 0 = shiftZ f u * u := (mul_comm _ _ |>.trans (smul_shiftZ _ _)).symm
  have dv : (f v - f 0) / mon q * e = shiftZ f v * u := by
    rw [← smul_shiftZ, smul_eq_mul, mul_comm v, mul_div_assoc]
    simp only [u, v, mul_assoc, div_right_comm (mon q), div_self (mon_pos q).ne',
      one_div, inv_mul_eq_div]
  rw [du, dv, ← sub_mul]
  simpa only [add_sub_cancel] using h.mul hu

end

/-- Improve a slow approximant. -/
private theorem improve [ArcTheory] [PlayLaw] (h : Wick T s θ x i p r a g)
    (ly : Lifts y) (py : PlaysAt p i y) (ey : Price q (x-y)) (hq : a+g ≤ q) :
    ∃ z, Lifts z ∧ PlaysAt p i z ∧ ∀ j, Site.Touch p i j → Price (q+g) (x j - z j) := by
  have aq : a < q := by karith [hq, h.gain]
  have ay := ey.mono aq.le
  have my := h.ball ly ay
  let rise c (j : Site) := y j + c
  have rise_sub (c j) : rise c j - y j = c := add_sub_cancel_left ..
  have close {c b} (hc : Price b c) : Price b (rise c - y) :=
    fun j => by rw [Pi.sub_apply, rise_sub]; exact hc
  have er {c} (hc : Price a c) : Price a (x - rise c) :=
    ay.sub_trans (close hc).sub_symm
  have mr {c} (hc : Price a c) : rise c ∈ s := h.ball (ly.add (.const c)) (er hc)
  have power {b} {z} (mz : z ∈ s) (ez : Price b (x-z)) : Price b (T z - x) := by
    simpa only [h.fix] using h.damps.price mz h.mem ez.sub_symm
  have eTy := (power my ey).sub_trans ey
  have pTy := h.step my ay py

  -- Response to a constant increment; Newton denominator.
  let m (j : Site) := (T (rise (mon q)) j - T y j) / mon q
  have pq := (Price.mon q).mono aq.le
  have mq := mr pq
  have lD : Lifts (fun j => 1 - m j) :=
    .sub (.const _) (.div ((h.damps.output mq).sub (h.damps.output my))
      (.const _) (fun _ _ => (mon_pos _).ne'))
  have pm : PlaysAt p i m := by
    have g := h.step mq (er pq) (py.add (.const _))
    simp only [m, div_eq_mul_inv]
    exact (g.sub pTy).mul (.const _)
  have bm (j) : |m j| ≤ K.real θ := by
    rw [show |m j| = _ from abs_div _ _, abs_of_pos (mon_pos q), div_le_iff₀ (mon_pos q)]
    apply (h.damps.abs_bound mq my j).trans
    apply mul_le_mul_of_nonneg_left _ h.damps.nonnegK
    exact size_le fun k => by rw [Pi.sub_apply, rise_sub, abs_of_pos (mon_pos q)]
  have pd (j) : Price 0 (1 - m j) :=
    Price.one.sub ((Price.real θ).of_abs_le ((bm j).trans (le_abs_self _)))
  have low (j) : Low 0 (1 - m j) := by
    apply (ExactPrice.real (sub_pos.mpr h.damps.lt).ne').low.of_abs_le
    rw [map_sub, map_one, abs_of_pos (sub_pos.mpr h.damps.ltK)]
    exact (sub_le_sub_left ((le_abs_self _).trans (bm j)) _).trans (le_abs_self _)

  -- Correction and resulting array.
  let e (j : Site) := (T y j - y j) / (1 - m j)
  have le' : Lifts e :=
    .div ((h.damps.output my).sub ly) lD (fun j _ => (low j).ne_zero)
  have pe : PlaysAt p i e :=
    (pTy.sub py).div ((Plays.const 1).sub pm) h.ppos (fun _ _ _ => pd _) (low _)
  have qe (j) : Price q (e j) := by
    simpa only [sub_zero, e, Pi.sub_apply] using (eTy j).div (low j)
  let z := y + e
  have slope (j) : T y j + m j * e j = z j := by
    have u : e j * (1 - m j) = T y j - y j := div_mul_cancel₀ _ (low j).ne_zero
    dsimp only [z, Pi.add_apply]
    karith [u]
  have lz : Lifts z := ly.add le'
  have zy : Price q (z-y) := by simpa only [z, add_sub_cancel_left] using (show Price q e from qe)
  have xz := ey.sub_trans zy.sub_symm
  have mz := h.ball lz (xz.mono aq.le)
  refine ⟨z, lz, py.add pe, fun k tk => ?_⟩
  refine h.damps.barrier h.splices h.mem h.fix mz xz h.width
    (fun _ tj => (h.forget (tk.trans tj)).enlarge Set.subset_union_left) ?_
  intro j tj'
  have tj := tk.trans tj'

  -- Residual bound at j. First replace the correction by its constant central value.
  have zer : Price q (z - rise (e j)) := zy.sub_trans (close (qe j)).sub_symm
  have dif := h.damps.locality h.splices (lifts_window r j) ⟨j, window_self ..⟩ (h.forget tj)
    mz (mr ((qe j).mono aq.le)) zer
  have near (l) (hl : l ∈ window r j) : Price (q+g) (z l - rise (e j) l) := by
    have touch := tj.trans (touch_window hl (by karith [h.width, h.gain]))
    have price := pe.price_touch h.ppos h.interior (fun l _ => qe l) tj touch (price_window hl)
    rw [show z l - _ = e l - e j from add_sub_add_left_eq_sub ..]
    exact price.sub_symm.mono (by karith [h.width])
  refine (dif near).sub_trans ?_

  -- Constant case via the arc test.
  let f t := T (rise (mon a * t)) j - y j
  have af : Arc f := (h.arc my ay j).sub (.const _)
  have pf (t) (ht : t ∈ delta) : Price a (f t) := by
    have hc : Price a (mon a * t) := by
      simpa only [add_zero] using (Price.mon a).mul (mem_delta.mp ht).price
    exact ((power (mr hc) (er hc)).sub_trans ay) j
  have val (b) : f (b / mon a) = T (rise b) j - y j := by
    simp only [f, mul_div_cancel₀ _ (mon_pos a).ne']
  have zero : f 0 = T y j - y j := by
    dsimp only [f]
    rw [mul_zero, show rise 0 = y from funext fun _ => add_zero _]
  have u := secant af pf aq (qe j)
  rw [val, zero, val, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at u
  rw [← slope, ← sub_sub]
  exact u.mono (by karith [hq])

omit [GenericTheory] in
private theorem clip (h : Wick T s θ x i p r a g)
    (ly : Lifts y) (py : PlaysAt p i y)
    (ey : ∀ j, Site.Touch p i j → High q (x j - y j)) :
    ∃ z, Lifts z ∧ PlaysAt p i z ∧ Price q (x-z) := by
  let b := mon q
  let d (j) := max (-b) (min b (x j - y j))
  have lx := h.damps.input h.mem
  have ld : Lifts d := .max (.const _) (.min (.const _) (lx.sub ly))
  refine ⟨x - d, lx.sub ld, py.congr_touch h.interior (fun j tj => ?_), ?_⟩
  · have bound := abs_le.mp (ey j tj).abs_lt_mon.le
    simp only [Pi.sub_apply, d, b, min_eq_right bound.2, max_eq_right bound.1, sub_sub_cancel]
  rw [sub_sub_cancel]
  have le : -b ≤ b := neg_le_self (mon_pos q).le
  intro j
  exact (Price.mon q).of_abs_le ((abs_le.mpr
    ⟨le_max_left _ _, max_le le (min_le_left _ _)⟩).trans (le_abs_self _))

/-- Bootstrap exact slowness from a coarse approximation on the halo. -/
theorem playsAt [ArcTheory] [PlayLaw] (h : Wick T s θ x i p r a g)
    (ly : Lifts y) (py : PlaysAt p i y)
    (ey : ∀ j, Site.Touch p i j → High (a+g) (x j - y j)) :
    PlaysAt p i x := by
  have step (n : ℕ) :
      ∃ z, Lifts z ∧ PlaysAt p i z ∧ Price (a+g + n*(g/2)) (x-z) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero] using h.clip ly py ey
    | succ n ih =>
      obtain ⟨z, lz, pz, ez⟩ := ih
      obtain ⟨w, lw, pw, ew⟩ := h.improve lz pz ez (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (by karith [h.gain])))
      rw [Nat.cast_succ]
      exact h.clip lw pw fun j tj => (ew j tj).high (by karith [h.gain])
  apply Plays.of_approx h.ppos
  intro q
  obtain ⟨n, hn⟩ := exists_nat_gt ((q - (a+g))/(g/2))
  rw [div_lt_iff₀ (by karith [h.gain] : 0 < g/2)] at hn
  obtain ⟨_, _, hz, ez⟩ := step n
  exact ⟨_, hz, fun _ _ _ => (ez _).mono (by karith [hn])⟩

end Wick

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock
