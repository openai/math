module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure.LanternMeasureSolver
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure.LanternMeasureSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize

/-!
# Interval arithmetic with slot powers

This brings the weight-bounds tactic to arch calculations. We can verify many of the finite power
inequalities in our zoom field by signed interval arithmetic. In
particular the interval endpoints may involve powers and products of
the slot scales. We also use KSize's vector rules and add a few small matrix
estimates.

## Usage

```
open ADS ZoomCalc Ext.Relay.Arch
variable [Zoom] [Request] [Design] [Block]
variable (d : K) (hd : 0 < d ∧ d ≤ 0.5)
include hd

example (x : K) (h : |x| ≤ d ^ s 600) : x < d ^ s 599 := by
  rodprobe hd [h]
```

See the usage notes; the solving strategy and
limitations there apply here too. This file adds a plugin. It's
**heuristic**: we aim to automate routine cases, not to be complete.
Stick to ordinary syntax with shared expressions syntactically identical
throughout. We expect standard notation in K,
consistent instances, no metavariables, and a single ambient Zoom
(here also Block).

* `rodprobe hd [hints]`. Goals: K scalar comparisons `≤ ≥ < > = ≠`
  or conjunctions of these, possibly after unfolding. Hints explicitly
  give the hypotheses to use (same, except no disequalities). They
  contribute **only to interval bound propagation**; for example a
  hint `x ≤ y` helps upper-bound x if we have an interval estimate on
  y, but it's not directly used even for proving `x ≤ y` itself!
* `hd` as above, or a `KSolve.Dial d f` (so f behaves like d-to-a-power).
  Syntax for slot powers:
  * `d ^ s q` (q literal slot number on a 0.00001-step grid)
  * `f (s q)`
  * `f (s q / n)` (n literal ≥2 dividing 10000000).
  So for example powers `(d ^ s q) ^ 1000` also work.
  We use solver scale units satisfying u^10000000 = 1/(slot power),
  so there's room for square roots.
  There's no automatic inference on d itself or on general
  f expressions.
* Or use a `Probe.Scale d m` (for a common arch scale, m>0 with
  m^1000 = d ^ s 400); works as with plain hd but also seeds m.
* Vectors (assume `[GenericTheory]`). We try KSize's supporting
  estimates for vector and matrix sizes, and add some estimates on
  determinants, adjugates and inverses (Fin 2 through Fin 6).
  Notably, subtraction can trigger difference estimates. Use clear,
  matching syntax as in KSize. Here we also relate size(x-y) to
  size(y-x).
* Full syntax example:
  `rodprobe +show +scalar +slow (unfold := [A, B]) (flare := hv) (aux := hq) hd [h, g] with [x-y]`
  * `+show`, `with [..]`: extra terms to show estimates on and/or
    suggest to the solver.
  * `+scalar`: skip the vector and matrix parts.
  * `+slow`: try slower, less coarse inference for powers through 16
    instead of through 7.
  * `(unfold := [..])`: unfold these definitions in the inputs before
    running (for simple nonrecursive defs).
  * `(flare := hv)`: hv a `Probe.Flare d v`, for an extra large
    scale v (can be useful e.g. to absorb constants from an
    application of a stability theorem).
  * `(aux := hq)`: use an extra parameter 0<q≤1 (e.g. for a
    lower or upper bound with |x| as an extra factor, assuming
    you have 0<|x|≤1).

## Tips and limitations

* No guarantees about head normalization, including the reductions
  mentioned in KSize (the solver might merge expressions, not using
  the reduced forms). Prefer manifest constructors. Written order
  matters. Unexpected or inconsistent syntax/instances can also
  result in errors caught as late as kernel checking.
* Use ordinary homogeneous arithmetic, literal numerals
  (including for powers; exponents and coefficients not
  exotic expressions like coordinates of a vector sum).
  For `Dial`, prefer `f` a variable. Put explicit casts
  in `f ((s q : ℝ) / n)`.
* The aux mode can miss things even for bounds on the aux
  parameter itself: if the parameter q happens to be ≤0.01,
  hinting this may not help as the solver can regard 0.01
  as incomparable to the bound q. Perhaps use an aux
  parameter v ≤ 1 with a hint q = v/100 instead.
* Not for huge numerals (including after powers, etc.). Prefer
  coefficients modest compared with 10^400; that's the solver's
  default unit of slack.
* Not tracking unsigned lower bounds systematically. It may help
  to give hints like `sq_abs x` and `abs_mul x y`.
* Large expressions, many hints, or vectors can become expensive.
  Aim for smallish intermediate steps and pay attention to CPU
  times. Consider `open scoped ZoomCalc.Fast`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open ZoomCalc KSolve

/-!
## A grid of scales

The solver needs monomial coordinates, not just large slots:
certificates use a single fixed set of units for an invocation,
including for the estimates it transports through hints. So
put the slots on a sufficiently fine fixed grid.

Coordinate 0 is a warmup. Coordinates 1, 2, ... correspond
to slots starting at 0. There are also dummy coordinates
higher up to make an infinite sequence.
-/

def key (n : ℕ) : ℚ := (n : ℚ) / 100000

private abbrev last : ℕ := 100000000

private theorem valid {n : ℕ} (hn : n ≤ last) : Slot.Valid (key n) := by
  refine ⟨by unfold key; positivity, ?_, le_trans (b := 17) ?_ (by decide)⟩
  · rw [key, div_le_iff₀ (by norm_num)]
    exact_mod_cast hn
  · apply le_of_lt
    rw [Nat.log2_lt (key n).den_ne_zero]
    rw [show key n = Rat.divInt n 100000 by simp [key, Rat.divInt_eq_div],
      Rat.den_divInt, ite_eq_right (by decide)]
    exact (Nat.div_le_self ..).trans_lt (by decide)

private theorem key_lt (n : ℕ) : key n < key (n+1) :=
  (div_lt_div_iff_of_pos_right (by norm_num)).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))

def jumps : ℕ := 10^500 + 1
def mesh : ℕ := 10000000

private theorem bounds :
    jumps ≤ 2^4096 ∧ jumps * 2000 * mesh ≤ 2^4096 := by
  unfold jumps
  rw [show 500 = 100*5 by rfl, show 4096 = 128*32 by rfl, pow_mul, pow_mul]
  decide

section
variable [Request] [Design] [Block]

/-- The slot exponents with dummy padding to the right.
Opaque here so that even large concrete coordinate references
do not encourage reductions of the padded powers. -/
@[no_expose] def rank (n : ℕ) : ℕ :=
  s (key (min n last)) * jumps ^ (n - last)

private theorem rank_key {n : ℕ} (hn : n ≤ last) : rank n = s (key n) := by
  rw [rank, min_eq_left hn, Nat.sub_eq_zero_of_le hn, pow_zero, mul_one]

private theorem slot_lower {n : ℕ} (hn : n ≤ last) : 2^4096 ≤ s (key n) :=
  (Slot.base_step _).le.trans (s_start (valid hn))

private theorem rank_step (n : ℕ) : rank n * jumps ≤ rank (n+1) := by
  rcases le_or_gt (n+1) last with h | h
  · have hn : n ≤ last := le_of_lt h
    rw [rank_key hn, rank_key h]
    apply le_trans _ (s_step (valid hn) (valid h) (key_lt n))
    apply le_trans _ (Slot.pow_step _).le
    calc _ ≤ s (key n) ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul_left _ (bounds.1.trans (slot_lower hn))
         _ ≤ _ := Nat.pow_le_pow_right (s_pos (valid hn)) (by omega)
  · rw [rank, rank, min_eq_right h.le, min_eq_right (Nat.lt_succ_iff.mp h),
      show n+1-last = n-last + 1 by omega, pow_succ, mul_assoc]
end

variable [Zoom]

/-- Optional warmup scale. -/
structure Flare (d v : K) : Prop where
  lo : (10:K)^400 ≤ v
  hi : v ≤ d⁻¹ ^ 2000

theorem defaultFlare {d : K} (hd : 0 < d ∧ d ≤ 0.5) : Flare d (d⁻¹ ^ 2000) := by
  refine ⟨?_, le_rfl⟩
  have h : (2:K) ≤ d⁻¹ :=
    (le_inv_comm₀ (by norm_num) hd.1).mpr (hd.2.trans (by norm_num))
  calc (10:K)^400 ≤ (2^5)^400 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
       _ ≤ _ := by
         rw [← pow_mul]
         exact pow_le_pow_left₀ (by norm_num) h _

section
variable [Request] [Design] [Block]

@[no_expose] def step (f : ℝ → K) (v : K) (i : ℕ) : K :=
  if i = 0 then v else f (-(rank (i-1) : ℝ) / mesh)

theorem step_zero (f : ℝ → K) (v : K) : step f v 0 = v := by rw [step, ite_eq_left rfl]

private theorem step_succ (f : ℝ → K) (v : K) (n : ℕ) :
    step f v (n+1) = f (-(rank n : ℝ) / mesh) := by
  rw [step, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]

variable {d : K} {f : ℝ → K} {v : K}

omit [Zoom] [Request] [Design] [Block] in
private theorem mesh_pos : (0:ℝ) < mesh := Nat.cast_pos.mpr (by decide)

private theorem step_growth (hd : Dial d f) (hv : Flare d v) (i : ℕ) :
    step f v i ^ jumps ≤ step f v (i+1) := by
  cases i with
  | zero =>
    rw [step_zero, step_succ]
    refine le_trans (pow_le_pow_left₀
      ((pow_nonneg (by norm_num) _).trans hv.lo) hv.hi _) ?_
    rw [← hd.one, ← hd.neg, ← hd.npow, ← hd.npow]
    apply hd.anti
    rw [mul_neg_one, mul_neg, div_le_iff₀ mesh_pos, neg_mul, neg_le_neg_iff,
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    exact bounds.2.trans (by rw [rank_key (Nat.zero_le _)]; exact slot_lower (Nat.zero_le _))
  | succ n =>
    rw [step_succ, step_succ, ← hd.npow, ← mul_div_assoc, mul_neg, ← Nat.cast_mul]
    apply hd.anti
    refine (div_le_div_iff_of_pos_right mesh_pos).mpr
      (neg_le_neg (Nat.cast_le.mpr ?_))
    exact Nat.mul_comm .. ▸ rank_step n

theorem step_slot (hd : Dial d f) (v : K) (n : ℕ) (hn : (n.ble 100000000) = true) :
    f (s (key n)) = ((step f v (n+1)) ^ mesh)⁻¹ := by
  have hn : n ≤ last := Nat.ble_eq.mp hn
  rw [step_succ, ← hd.npow, rank_key hn, mul_div_cancel₀ _ mesh_pos.ne', hd.neg, inv_inv]

omit [Request] [Design] [Block] in
private theorem gap_one : 1 ≤ (10:K)^400 := one_le_pow₀ (by norm_num)

omit [Zoom] [Request] [Design] [Block] in
private theorem jump_one : 0 < jumps := by
  unfold jumps; generalize 10^500 = n; exact Nat.succ_pos n

private theorem step_lo (hd : Dial d f) (hv : Flare d v) (i : ℕ) :
    (10:K)^400 ≤ step f v i := by
  induction i with
  | zero => rw [step_zero]; exact hv.lo
  | succ i ih =>
    exact (ih.trans (le_self_pow₀ (gap_one.trans ih) jump_one.ne')).trans (step_growth hd hv i)

private theorem step_sep (hd : Dial d f) (hv : Flare d v)
    (i j : ℕ) (h : i < j) :
    (10:K)^400 * step f v i ^ (10^500 : ℕ) ≤ step f v j := by
  have lo := step_lo hd hv
  have one k := gap_one.trans (lo k)
  have mono := monotone_nat_of_le_succ fun k =>
    (le_self_pow₀ (one k) jump_one.ne').trans (step_growth hd hv k)
  apply le_trans _ ((step_growth hd hv i).trans (mono h))
  rw [jumps, pow_succ' (step f v i) (10^500)]
  exact mul_le_mul_of_nonneg_right (lo i) (pow_nonneg (zero_le_one.trans (one i)) _)

private theorem step_div (hd : Dial d f) (v : K) (n : ℕ) (hn : (n.ble 100000000) = true)
    (a k : ℕ) (h : (a.mul k).beq mesh = true) :
    f ((s (key n) : ℝ) / a) = ((step f v (n+1)) ^ k)⁻¹ := by
  have hn : n ≤ last := Nat.ble_eq.mp hn
  have h : (a:ℝ)*k = mesh := by exact_mod_cast Nat.eq_of_beq_eq_true h
  have ha : (a:ℝ) ≠ 0 := left_ne_zero_of_mul (h ▸ mesh_pos.ne')
  rw [step_succ, ← hd.npow, rank_key hn, neg_div, mul_neg, hd.neg, inv_inv]
  congr 1
  rw [← mul_div_assoc, div_eq_div_iff ha mesh_pos.ne', ← h]
  ring

private theorem step_pow (hd : Dial d f) (v : K) (n : ℕ) (hn : (n.ble 100000000) = true) :
    d ^ s (key n) = ((step f v (n+1)) ^ mesh)⁻¹ := by
  rw [← step_slot hd v n hn, ← hd.one, ← hd.npow, mul_one]

/-- Common arch scales, to also seed m. -/
structure Scale (d m : K) : Prop where
  small : 0 < d ∧ d ≤ 0.5
  pos : 0 < m
  eqn : m^1000 = d^s 400

theorem Scale.hint (hd : Dial d f) {m : K} (h : Scale d m) :
    m = f ((s 400 : ℝ)/1000) := by
  apply (pow_left_strictMonoOn₀ (by decide : 1000 ≠ 0)).injOn h.pos.le (hd.pos _).le
  beta_reduce
  rw [h.eqn, ← hd.one, ← hd.npow, ← hd.npow, mul_one]
  congr 1
  norm_num; ring

open Bridge

omit [Request] [Design] [Block] in
private theorem gap_eq : (Measure.gap : K) = (10:K)^400 := by
  rw [show 400 = 200+200 by rfl, pow_add, Measure.gap]
  change (((10:ℕ)^200*10^200:ℕ):K) = _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

omit [Zoom] [Request] [Design] [Block] in
private theorem cap_eq : Measure.cap = 10^500 := by
  rw [show 500 = 250+250 by rfl, pow_add]
  rfl

variable (d f v) (q : K) (hd : Dial d f) (hv : Flare d v) (hq : 0 < q ∧ q ≤ 1)

@[no_expose] def basis : Measure.Basis where
  u := step f v
  one i := gap_one.trans (step_lo hd hv i)
  start i := gap_eq.le.trans (step_lo hd hv i)
  sep i j h := by rw [gap_eq, cap_eq]; exact step_sep hd hv i j h
  q := q
  pos := hq.1
  le := hq.2

-- Certificates for seeding bounds. For speed we directly give both
-- endpoints their weights, rather than adding an expression using
-- inv, pow and Basis.u as a hint.

def inverse (n : ℕ) : Measure.Scale := ⟨.term (n+1) (-1) .nil,0⟩
def atSlot (B : Measure.Basis) (x : K) (n k : ℕ) : Prop :=
  let a := ((inverse n).power k).w
  Measure.Bound B x a ∧ Measure.Bound B (-x) a.neg

omit [Request] [Design] [Block] in
open Bridge.Measure in
private theorem at_inverse (B : Basis) (x : K) (n k : ℕ)
    (e : x = (B.u (n+1) ^ k)⁻¹) : atSlot B x n k := by
  let i := n+1
  let a : Weight := ⟨.integer 1,.term i 1 .nil,0⟩
  let b := (inverse n).w
  have cancel : a.s.times b.s = .one := by
    simp [a,b,i,inverse,Measure.Scale.times,Measure.Scale.one,
      Measure.Scale.w,Degree.plus,Degree.push]
  have lo : Bound B (-(B.u i)⁻¹) b.neg := by
    rw [← inv_neg]
    apply invAbove B _ (neg_neg_of_pos (B.u_pos i)) a
    · rw [neg_neg]
      exact both _ _ _ (unit ..)
    · have h := times B a.neg b.neg (.integer 1) rfl
      rw [show a.neg.s.times b.neg.s = .one from cancel] at h
      exact h
  have hi : Bound B (B.u i)⁻¹ b := by
    apply invHi B _ a.neg
    · exact bothNeg _ _ _ (unit ..)
    · have h := times B a b (.integer 1) rfl
      rw [cancel] at h
      exact h
    · rfl
  rw [e, ←inv_pow]
  exact ⟨upPower _ _ _ _ hi (Measure.trans _ _ _ _ lo (fitsZero _ _ _ rfl rfl)),
    lowPower _ _ _ _ lo⟩

theorem slotHint (n : ℕ) (hn : n.ble 100000000 = true)
    (x : K) (h : x = f (s (key n))) :
    atSlot (basis d f v q hd hv hq) x n 10000000 :=
  by apply at_inverse; rw [h, basis]; exact step_slot hd v n hn

theorem powerHint (n : ℕ) (hn : n.ble 100000000 = true)
    (x : K) (h : x = d ^ s (key n)) :
    atSlot (basis d f v q hd hv hq) x n 10000000 :=
  by apply at_inverse; rw [h, basis]; exact step_pow hd v n hn

theorem splitHint (n : ℕ) (hn : n.ble 100000000 = true)
    (a k : ℕ) (hk : (a.mul k).beq mesh = true) (x : K)
    (h : x = f ((s (key n) : ℝ) / a)) :
    atSlot (basis d f v q hd hv hq) x n k :=
  by apply at_inverse; rw [h, basis]; exact step_div hd v n hn a k hk

theorem scaleHint (x : K) (h : Scale d x) :
    atSlot (basis d f v q hd hv hq) x 40000000 10000 :=
  splitHint d f v q hd hv hq _ rfl 1000 10000 rfl x (by
    rw [show key 40000000 = 400 by norm_num [key], Nat.cast_ofNat]; exact h.hint hd)

theorem flareHint : v = (basis d f v q hd hv hq).u 0 := by rw [basis]; exact (step_zero f v).symm
theorem auxHint : q = (basis d f v q hd hv hq).q := by rw [basis]

omit [Request] [Design] [Block] in
include hd in
theorem dial_flare : Flare d (d⁻¹ ^ 2000) :=
  defaultFlare ⟨hd.one ▸ hd.pos 1,hd.small⟩

omit [Request] [Design] [Block] in
theorem aux_one : 0 < (1 : K) ∧ (1 : K) ≤ 1 := ⟨zero_lt_one,le_rfl⟩
end

/-! ## Some supporting estimates for matrices -/

section Matrices
open ZoomCalc.Cart ZoomCalc.BigZ
open scoped Matrix

private theorem prod_bound {ι : Type} (s : Finset ι) {a : ι → K} {M : K}
    (h : ∀ i, |a i| ≤ M) : |∏ i ∈ s, a i| ≤ M ^ s.card := by
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h i)

private theorem prod_sub_bound {ι : Type} (s : Finset ι) {a b : ι → K} {M r : K}
    (hM : 1 ≤ M) (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M)
    (hab : ∀ i, |a i - b i| ≤ r) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ s.card * r * M ^ s.card := by
  classical
  have hm := zero_le_one.trans hM
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∏ i ∈ s, a i; set B := ∏ i ∈ s, b i
    rw [show a i * A - b i * B = a i * (A - B) + (a i - b i) * B from by
      rw [mul_sub, sub_mul, ← add_sub_assoc, sub_add_cancel]]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    have hr := (abs_nonneg _).trans (hab i)
    have hB : |B| ≤ M ^ s.card * M := (prod_bound s hb).trans
      (le_mul_of_one_le_right (pow_nonneg hm _) hM)
    apply (add_le_add (mul_le_mul (ha i) ih (abs_nonneg _) hm)
      (mul_le_mul (hab i) hB (abs_nonneg _) hr)).trans
    rw [mul_comm M, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, pow_succ]
    exact le_of_eq (congrArg (· + _) (mul_assoc ..))

variable {ι : Type} [DecidableEq ι] [Fintype ι]
local notation "n" => Fintype.card ι
variable [GenericTheory]

theorem det_bound (A : Matrix ι ι K) {M : K} (h : size A ≤ M) :
    |A.det| ≤ Nat.factorial n * M ^ n := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [← Fintype.card_perm, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum; intro σ _
  rw [abs_mul, abs_unit_intCast, one_mul]
  exact prod_bound _ (fun i => (abs_entry_le_size A _ _).trans h)

private theorem det_sub_aux (A B : Matrix ι ι K) {M r : K}
    (hM : 1 ≤ M) (hA : size A ≤ M) (hB : size B ≤ M) (h : size (A-B) ≤ r) :
    |A.det - B.det| ≤ Nat.factorial n * (n * r * M ^ n) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [← Fintype.card_perm, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum; intro σ _
  rw [← mul_sub, abs_mul, abs_unit_intCast, one_mul]
  exact prod_sub_bound _ hM (fun i => (abs_entry_le_size A _ _).trans hA)
    (fun i => (abs_entry_le_size B _ _).trans hB)
    (fun i => (abs_entry_le_size (A-B) _ _).trans h)

private theorem update_le (A : Matrix ι ι K) (i j : ι) :
    size (A.updateRow j (Pi.single i 1)) ≤ max 1 (size A) := by
  apply size_matrixK_le (zero_le_one.trans (le_max_left ..))
  intro k l
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split
  · apply le_trans _ (le_max_left ..)
    split
    · exact abs_one.le
    · rw [abs_zero]; exact zero_le_one
  · exact (abs_entry_le_size ..).trans (le_max_right ..)

private theorem update_sub_le (A B : Matrix ι ι K) (i j : ι) :
    size (A.updateRow j (Pi.single i 1) - B.updateRow j (Pi.single i 1)) ≤ size (A-B) := by
  apply size_matrixK_le (size_nonneg _)
  intro k l
  rw [Matrix.sub_apply, Matrix.updateRow_apply, Matrix.updateRow_apply]
  split
  · rw [sub_self, abs_zero]; exact size_nonneg _
  · exact abs_entry_le_size (A-B) _ _

theorem adj_le (A : Matrix ι ι K) :
    size A.adjugate ≤ Nat.factorial n * max 1 (size A) ^ n := by
  apply size_matrixK_le (by positivity)
  intro i j
  rw [Matrix.adjugate_apply]
  exact det_bound _ (update_le A i j)

theorem adj_sub_le (A B : Matrix ι ι K) :
    size (A.adjugate - B.adjugate) ≤
      Nat.factorial n * (n * size (A-B) * max 1 (max (size A) (size B)) ^ n) := by
  have := size_nonneg (A-B)
  apply size_matrixK_le (by positivity)
  intro i j
  rw [Matrix.sub_apply, Matrix.adjugate_apply, Matrix.adjugate_apply]
  apply det_sub_aux _ _ (le_max_left ..) _ _ (update_sub_le ..)
  · exact (update_le ..).trans (max_le_max le_rfl (le_max_left ..))
  · exact (update_le ..).trans (max_le_max le_rfl (le_max_right ..))

/-- Quantitative nondegeneracy from a bound tested on unit vectors.
The first bound here can also be passed to `rodprobe` (dimensions
Fin 2 through Fin 6) as a hint. -/
theorem capacity (A : Matrix ι ι K) (C : K) (hC : 0 ≤ C)
    (h : ∀ v, size v = 1 → 1 ≤ C * size (A *ᵥ v)) :
    (Nat.factorial n * C ^ n)⁻¹ ≤ |A.det| ∧ size A⁻¹ ≤ C ∧ A.det ≠ 0 := by
  have lower v : size v ≤ C * size (A *ᵥ v) := by
    rcases (size_nonneg v).eq_or_lt with hv | hv
    · rw [← hv]
      exact mul_nonneg hC (size_nonneg _)
    have hp := inv_pos.mpr hv
    have hunit : size ((size v)⁻¹ • v) = 1 := by
      rw [size_smul, abs_of_pos hp, inv_mul_cancel₀ hv.ne']
    have g := h _ hunit
    rw [Matrix.mulVec_smul, size_smul, abs_of_pos hp, mul_left_comm,
      ← div_eq_inv_mul, one_le_div hv] at g
    exact g
  have hdet : IsUnit A.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w e
    have g := lower (v-w)
    rw [Matrix.mulVec_sub, e, sub_self, size_zero, mul_zero] at g
    exact sub_eq_zero.mp (size_eq_zero.mp (g.antisymm (size_nonneg _)))
  have hs : size A⁻¹ ≤ C := by
    apply size_matrixK_le hC
    intro i j
    have g := lower (A⁻¹ *ᵥ Pi.single j 1)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      size_single, size_k, abs_one, mul_one, Matrix.mulVec_single_one] at g
    exact (abs_apply_le_size _ i).trans g
  refine ⟨?_,hs,hdet.ne_zero⟩

  have hi := det_bound _ hs
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv] at hi
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (abs_pos.mpr hdet.ne_zero)) hi

theorem det_le (A : Matrix ι ι K) : |A.det| ≤ Nat.factorial n * size A ^ n :=
  det_bound A le_rfl

theorem det_sub_le (A B : Matrix ι ι K) :
    |A.det - B.det| ≤
      Nat.factorial n * (n * size (A-B) * max 1 (max (size A) (size B)) ^ n) :=
  det_sub_aux _ _ (le_max_left ..)
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)) le_rfl

theorem inv_size (A : Matrix ι ι K) :
    size A⁻¹ = |A.det|⁻¹ * size A.adjugate := by
  rw [Matrix.inv_def, size_smul, Ring.inverse_eq_inv, abs_inv]

omit [GenericTheory] in
theorem inv_sub_size (A B : Matrix ι ι K) :
    size (A⁻¹ - B⁻¹) = size (A.det⁻¹ • A.adjugate - B.det⁻¹ • B.adjugate) := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]

end Matrices

/-! ## Plugin configuration -/

abbrev shield (x : K) : K := x

theorem absDiff (x y : K) : abs (|x| - |y|) ≤ |x-y| := abs_abs_sub_abs_le_abs_sub ..

theorem absInv (x : K) : |x⁻¹| = |x|⁻¹ := abs_inv _

end
end

public meta section

open Lean Meta Elab Tactic
open ZoomCalc

structure Options where
  showLinks : Bool := false
  scalar : Bool := false
  slow : Bool := false
  unfoldNames : Array Name := #[]
  flare : Option Expr := none
  aux : Option Expr := none

private def Options.expand (opts : Options) (x : Expr) : MetaM Expr := do
  if opts.unfoldNames.isEmpty then return x
  Meta.transform x (skipConstInApp := true) (pre := fun y => do
    if y.isHeadBetaTarget then return .visit y.headBeta
    if opts.unfoldNames.contains y.getAppFn.constName then
      if let some z ← unfoldDefinition? y then return .visit z
    return .continue)

-- Normalize propositions to conjunctions of comparisons, e.g.
-- for interval membership. Also allow the setup hints.

private partial def openProp (p : Expr) : MetaM Expr := withIncRecDepth do
  let p ← whnfHeadPred p fun x => return !(x.isAppOf ``And || compareHead x || setupHead x)
  if p.isAppOf ``And then
    return mkAnd (← openProp p.appFn!.appArg!) (← openProp p.appArg!)
  if setupHead p then return p
  unless compareHead p && (← whnf (p.getArg! 0)).isAppOf ``K do
    throwError "rodprobe: expected comparisons of K scalars, not {p}"
  return p
where
  compareHead (x : Expr) : Bool :=
    #[``LE.le,``LT.lt,``GE.ge,``GT.gt,``Eq,``Ne].contains x.getAppFn.constName
  setupHead (x : Expr) : Bool :=
    #[``Scale,``Flare,``KSolve.Dial].contains x.getAppFn.constName

private def Options.expandProp (opts : Options) (x : Expr) : MetaM Expr := do
  opts.expand (← openProp x)
private def Options.expandHint (opts : Options) (h : Expr) : MetaM Expr := do
  let t ← inferType h
  let u ← opts.expandProp t
  return if t == u then h else mkExpectedPropHint h u

private def finCard? (x : Expr) : MetaM (Option Nat) := do
  unless x.isAppOfArity ``Fintype.card 2 do return none
  let i ← whnf (x.getArg! 0)
  unless i.isAppOfArity ``Fin 1 do return none
  let some n := i.appArg!.rawNatLit? <|> i.appArg!.nat? | return none
  return if 2 ≤ n && n ≤ 6 then some n else none

-- Expose vector constructors at the head as for KSize. Asking it
-- directly can miss hints: its bridges are less useful here because
-- our solver can merge atoms up to definitional equality.

open Ultra.Auction in
private partial def head (x : Expr) : MetaM Expr := withIncRecDepth do
  let x := Build.head x
  let some y ← (Build.reduce? x).run' { settings := {} } | return x
  head y

private def sizeHead (x : Expr) : MetaM Expr := do
  if (← whnfR (x.getArg! 0)).isAppOf ``K then return x
  let y ← head x.appArg!
  if y.isAppOfArity ``HSub.hSub 6 then
    let z ← head y.appFn!.appArg!
    let w ← head y.appArg!
    return mkApp x.appFn! (mkApp2 y.appFn!.appFn! z w)
  return mkApp x.appFn! y

-- Filter the solver's quadratic atom comparisons for size expressions,
-- by the vector head at which the size rule triggers. Like the rest of
-- the tactic this prefers consistent syntax and can miss connections.
-- Use a beta redex as wrapper so that the head expression serves as a
-- bucket key; the solver keeps separate atoms per head.

private def bucket (zoom x : Expr) : Expr :=
  let y := x.appArg!
  let key (u : Expr) := (u.getAppFn.constName,u.getAppNumArgs)
  let k :=
    if y.isAppOfArity ``HSub.hSub 6 then
      hash (key y.appFn!.appArg!, key y.appArg!)
    else hash (key y)
  let type := mkApp (mkLambda `key .default (mkConst ``Nat)
    (mkApp (mkConst ``K) zoom)) (mkRawNatLit k.toNat)
  mkApp (mkLambda `x .default type (.bvar 0)) x

private def normalize (zoom : Expr) (x : Expr) : MetaM Expr := do
  let x := SmoothBranching.Ultra.Auction.Build.head x
  if x.isAppOfArity ``Cart.size 8 then return bucket zoom (← sizeHead x)
  let n := x.getAppFn.constName
  if x.isAppOfArity ``HPow.hPow 6 then
    if let some k ← finCard? x.appArg! then
      let y := mkApp x.appFn! (mkRawNatLit k)
      if ← withTransparency .all (isDefEq x.appArg! y.appArg!) then return y
  if n == ``Nat.cast && x.isApp then
    let c := x.appArg!
    let fact := c.isAppOfArity ``Nat.factorial 1
    if let some k ← finCard? (if fact then c.appArg! else c) then
      let y ← mkNumeral (mkApp (mkConst ``K) zoom) (if fact then k.factorial else k)
      if ← withTransparency .all (isDefEq x y) then return y
  let limit :=
    if #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow].contains n then 6
    else if #[``Neg.neg, ``Inv.inv, ``OfNat.ofNat].contains n then 3
    else if #[``Max.max, ``Min.min, ``abs].contains n then 4
    else if n == ``OfScientific.ofScientific then 5
    else 0
  -- Shield pre-computed vector terms followed by an index.
  return if limit != 0 && x.getAppNumArgs > limit then
    mkApp2 (mkConst ``shield) zoom x
  else x

private def unshield (x : Expr) := if x.isAppOf ``shield then x.appArg! else x

private def readIndex? (x : Expr) : MetaM (Option Nat) := do
  let x := x.headBeta.consumeMData
  unless x.isAppOf ``Block.s do return none
  if let some k := x.appArg!.nat? then
    return if k ≤ 1000 then some (k * 100000) else none
  let some q ← Market.readKey? x.appArg! | return none
  let q := q * 100000
  return if q.den == 1 then some q.num.toNat else none

private def readCast? (x : Expr) : MetaM (Option Nat) :=
  if x.isAppOfArity ``Nat.cast 3 then readIndex? x.appArg! else pure none

private inductive SlotForm
  | slot (n : Nat)
  | power (n : Nat)
  | split (n a : Nat)

private def readSlot? (d f x : Expr) : MetaM (Option SlotForm) := do
  if x.isAppOfArity ``HPow.hPow 6 then
    if let some n ← readIndex? x.appArg! then
      return if ← isDefEq x.appFn!.appArg! d then some (.power n) else none
  unless x.isApp && x.appFn! == f do return none
  let e := x.appArg!
  if e.isAppOfArity ``HDiv.hDiv 6 then
    if let some a := e.appArg!.nat? then
      if a ≥ 2 && 10000000 % a == 0 then
        return (← readCast? e.appFn!.appArg!).map (.split · a)
    return none
  return (← readCast? e).map .slot

open Bridge

open Bridge.Measure in
private def seed (z : Node) (n k : Nat) (pf : Expr) : Measure.M Unit := do
  let w : W := ⟨1,.term (n+1) (-(k:Int)) .nil,0⟩
  rule #[] z.p fun _ => some ⟨w, Expr.proj ``And 0 pf⟩
  rule #[] z.n fun _ => some ⟨w.negative, Expr.proj ``And 1 pf⟩

private def seedSlot (bas d f : Expr) (z : Measure.Node) : Measure.M Unit := do
  let x := z.p.x
  let some form ← readSlot? d f x | return
  let refl ← mkEqRefl x
  let pf (lem : Name) (n : Nat) (args : Array Expr) :=
    mkAppN (mkConst lem) (bas.getAppArgs ++ #[mkRawNatLit n, Measure.yes] ++ args ++ #[x,refl])
  match form with
  | .slot n => seed z n 10000000 (pf ``slotHint n #[])
  | .power n => seed z n 10000000 (pf ``powerHint n #[])
  | .split n a =>
    let k := 10000000/a
    seed z n k (pf ``splitHint n #[mkRawNatLit a,mkRawNatLit k, Measure.yes])

open Bridge.Measure in
private def runProof (opts : Measure.Options) (z bas goalType : Expr)
    (hints links : Array Expr) (scale : Option (Expr × Expr))
    (observe : Bool) : MetaM Expr := withImplicit do
  -- Like Measure.prove, additionally seeding the scale nodes directly.
  let _ : Frame := ⟨z,bas⟩
  let _ : Measure.Config := ⟨opts⟩
  let ((want,ns),g) ← StateRefT'.run (do
    let ns ← links.mapM readNode
    let want ← Measure.goal goalType
    if let some (x,h) := scale then
      let pf := mkAppN (mkConst ``scaleHint) (bas.getAppArgs ++ #[x,h])
      seed (← readNode x) 40000000 10000 pf
    for h in hints do factExpr (← inferType h) h true
    build
    -- Put these rules first so propagation starts with them.
    let old ← modifyGet fun g : Graph => (g.rules,{g with rules := #[]})
    for u in (← get).nodes do seedSlot bas (bas.getArg! 4) (bas.getArg! 5) u
    modify fun g => {g with rules := g.rules ++ old}
    return (want,ns)) {}
  let d ← propagate g
  if observe then
    for n in ns do logInfo (n.desc d)
  match want d with
  | .ok t => return t
  | .error err => throwError err

private def vectorExtra (x : Expr) : MetaM (Array Expr) := do
  let x := unshield x.headBeta
  if x.isAppOfArity ``Matrix.det 6 then
    return ← hints ``det_le #[x.appArg!]
  if x.isAppOfArity ``HSub.hSub 6 then
    let y := x.appFn!.appArg!
    let z := x.appArg!
    if y.isAppOfArity ``Matrix.det 6 && z.isAppOfArity ``Matrix.det 6 then
      return ← hints ``det_sub_le #[y.appArg!,z.appArg!]
  let mut out ← KSize.extra x
  if x.isAppOfArity ``Cart.size 8 then
    let t := x.appArg!.consumeMData.headBeta
    if t.isAppOfArity ``HSub.hSub 6 then
      let y := t.appFn!.appArg!
      let z := t.appArg!
      out := out ++ (← hints ``BigZ.size_sub_rev #[y,z])
      if y.isAppOfArity ``Matrix.adjugate 6 && z.isAppOfArity ``Matrix.adjugate 6 then
        out := out ++ (← hints ``adj_sub_le #[y.appArg!,z.appArg!])
      if y.isAppOfArity ``Inv.inv 3 && z.isAppOfArity ``Inv.inv 3 then
        out := out ++ (← hints ``inv_sub_size #[y.appArg!,z.appArg!])
    if t.isAppOfArity ``Matrix.adjugate 6 then out := out ++ (← hints ``adj_le #[t.appArg!])
    if t.isAppOfArity ``Inv.inv 3 then out := out ++ (← hints ``inv_size #[t.appArg!])
  return out
where
  hints (lemmaName : Name) (args : Array Expr) : MetaM (Array Expr) := do
    return (← observing? (mkAppM lemmaName args)).toArray

private def setup (P : Expr) : MetaM (Expr × Option (Expr × Expr)) := do
  let type ← inferType P
  if type.isAppOf ``Scale then
    let sm ← mkAppM ``Scale.small #[P]
    let hd ← mkAppOptM ``KSolve.auto #[none, none, sm]
    return (hd, some (type.appArg!, P))
  if type.isAppOf ``KSolve.Dial then return (P, none)
  return (← mkAppOptM ``KSolve.auto #[none, none, P], none)

private def prove (opts : Options) (P target : Expr) (hints links : Array Expr) :
    MetaM Expr := do
  let (hd, m) ← setup (← opts.expandHint P)
  let zoom := (← inferType hd).getArg! 0
  let hv ← match opts.flare with
    | some x => opts.expandHint x
    | none => mkAppOptM ``dial_flare #[none, none, none, hd]
  let hq ← match opts.aux with
    | some x => opts.expandHint x
    | none => pure <| mkApp (mkConst ``aux_one) zoom
  let bas ← mkAppOptM ``basis
    #[none, none, none, none, none, none, none, none, hd, hv, hq]
  let mut hs ← hints.mapM opts.expandHint
  if opts.flare.isSome then hs := hs.push <| mkAppN (mkConst ``flareHint) bas.getAppArgs
  if opts.aux.isSome then hs := hs.push <| mkAppN (mkConst ``auxHint) bas.getAppArgs
  let config : Measure.Options := {
    normalize := normalize zoom
    extra := fun x => do
      let mut a := #[]
      if x.isAppOf ``Inv.inv && !(x.appArg!.isAppOf ``abs) then
        a := a.push (mkApp2 (mkConst ``absInv) zoom x.appArg!)
      if x.isAppOf ``HSub.hSub then
        let y := x.appFn!.appArg!
        let z := x.appArg!
        -- Also link the absolute values of two quantities we invert.
        if ((y.isAppOfArity ``Inv.inv 3 && z.isAppOfArity ``Inv.inv 3) ||
            (y.isAppOfArity ``abs 4 && z.isAppOfArity ``abs 4)) then
          a := a.push (mkApp3 (mkConst ``absDiff) zoom y.appArg! z.appArg!)
      if opts.scalar then return a
      return a ++ (← vectorExtra x)
    quickPower := fun _ n => n ≥ (if opts.slow then 17 else 8)
  }
  runProof config zoom bas (← opts.expandProp target) hs
    (← links.mapM opts.expand) m opts.showLinks

/-- Try checking K inequalities using signed interval arithmetic with scales.
See module docstring of Probe for syntax and limitations. -/
scoped syntax &"rodprobe " ("+show ")? (atomic("+" &"scalar "))? (atomic("+" &"slow "))?
   (atomic("(" "unfold" " := ") "[" ident,* "]" ") ")?
   (atomic("(" &"flare" " := ") term ") ")?
   (atomic("(" &"aux" " := ") term ") ")?
   term:max (" [" term,* "]")? (" with " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic|rodprobe $[+show%$sh]? $[+scalar%$scalar]? $[+slow%$slow]?
     $[(unfold := [$ns,*])]? $[(flare := $flare)]? $[(aux := $aux)]?
     $P $[[$hs,*]]? $[with [$ls,*]]?) =>
    closeMainGoalUsing `rodprobe fun t _ => do
      let opts : Options ← pure {
        showLinks := sh.isSome
        scalar := scalar.isSome
        slow := slow.isSome
        unfoldNames := ← ((ns.map (·.getElems)).getD #[]).mapM fun i =>
          realizeGlobalConstNoOverloadWithInfo i
        flare := ← flare.mapM fun x => elabTerm x none >>= instantiateMVars
        aux := ← aux.mapM fun x => elabTerm x none >>= instantiateMVars
      }
      let p ← elabTerm P none >>= instantiateMVars
      let zoom ← synthInstance (mkConst ``Zoom)
      let hints ← ((hs.map (·.getElems)).getD #[]).mapM fun x =>
        elabTerm x none >>= instantiateMVars
      let links ← ((ls.map (·.getElems)).getD #[]).mapM fun x =>
        elabTerm x (some (mkApp (mkConst ``K) zoom)) >>= instantiateMVars
      prove opts p (← instantiateMVars t) hints links

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe
