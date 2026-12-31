module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutCircuit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
import Mathlib.Tactic.ScopedNS
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Charge circuits

Construction for `CircuitTheory`:

1. A thin-link network (`Net`) with integer relations arranged around
   a winding knot
2. A balanced schedule (`Dial`) for each row
3. Compilation into the circuit of stations and connectors
-/

/-!
# 1. Winding knot

ADS “The integer relations between stations” (`demit`).

We want a loop of integer relations winding from charge `G` back
to charge `G`. The total desired multiplicative change is tiny but
nonzero, and the discrepancy times G is of subpower size (including
a lower bound). We obtain such a list of low-height near-unit ratios
by iterating multiplicative finite differences. We round along the
loop keeping adjacent wires a unit apart.

We obtain a `Net` of three-wire relations. The second part
of the file builds a balanced schedule (`Dial`) preparing to
compile these relations into gates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.CCP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.KRing KArith

section
open ZoomCalc Ultra

/-! ## Multiplicative differences

For positive arguments, log derivative of `R k` is
`- k! / (x (x+1) ... (x+k))`.
-/

section Rat

variable {F : Type} [Field F]

def R : ℕ → F → F
  | 0, x => x⁻¹
  | k+1, x => R k x / R k (x+1)

/-- Rising factorial, k+1 factors starting at x. -/
def rise : ℕ → F → F
  | 0, x => x
  | k+1, x => x * rise k (x+1)

theorem rise_succ (k : ℕ) (x : F) :
    rise (k+1) x = rise k x * (x+k+1) := by
  induction k generalizing x with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise, ih, rise]
    push_cast
    ring

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem r_pos (k : ℕ) {x : F} (hx : 0 < x) : 0 < R k x := by
  induction k generalizing x with
  | zero => simpa [R] using hx
  | succ k ih => rw [R]; exact div_pos (ih hx) (ih (add_pos hx one_pos))

theorem rise_pos (k : ℕ) {x : F} (hx : 0 < x) : 0 < rise k x := by
  induction k generalizing x with
  | zero => simpa [rise]
  | succ k ih => rw [rise]; exact mul_pos hx (ih (add_pos hx one_pos))

end Rat

theorem deriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (R k) (-R k x * k.factorial / rise k x) x := by
  induction k generalizing x with
  | zero =>
    simp only [R, rise, Nat.factorial_zero, Nat.cast_one]
    refine (hasDerivAt_inv hx.ne').congr_deriv ?_
    ring
  | succ k ih =>
    have hx' := add_pos hx one_pos
    have h : HasDerivAt (fun t => R k (t+1)) (-R k (x+1) * k.factorial / rise k (x+1)) x := by
      exact ((ih hx').comp x ((hasDerivAt_id' x).add_const 1)).congr_deriv (mul_one _)
    rw [R]
    rw [show R (k+1) = R k / fun t : ℝ => R k (t+1) by
      ext; rw [Pi.div_apply, R]]
    have nn := (r_pos k hx').ne'
    refine ((ih hx).div h nn).congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    have aux {a b : ℝ} (c : ℝ) (ha : a ≠ 0) (h : rise (k+1) x = a*b) :
        c/a = c*b/rise (k+1) x := by
      rw [div_eq_div_iff ha (rise_pos _ hx).ne', h]
      ring
    rw [aux _ (rise_pos _ hx).ne' (rise_succ k x),
      aux _ (rise_pos _ hx').ne' (show rise (k+1) x = rise k (x+1) * x by rw [rise, mul_comm])]
    field_simp
    ring

theorem mean (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      R k (x+1) - R k x = -R k (x+d) * k.factorial / rise k (x+d) := by
  obtain ⟨y, ⟨h1, h2⟩, h⟩ :=
    exists_hasDerivAt_eq_slope (R k) _ (lt_add_one x)
      (fun t ht => (deriv k (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => deriv k (hx.trans ht.1))
  rw [add_sub_cancel_left, div_one] at h
  exact ⟨y-x, sub_nonneg.mpr h1.le, (sub_le_iff_le_add'.mpr h2.le), by rw [add_sub_cancel, h]⟩

variable [Zoom]

theorem reads_rise (k : ℕ) {x : K} {X : Hy ℝ} (h : Reads x X) :
    Reads (rise k x) (rise k X) := by
  induction k generalizing x X with
  | zero => simpa only [rise]
  | succ k ih =>
    simp only [rise]
    exact h.mul (ih (h.add .one))

theorem reads_r (k : ℕ) {x : K} {X : Hy ℝ} (h : Reads x X) (hx : 0 < x) :
    Reads (R k x) (R k X) := by
  induction k generalizing x X with
  | zero =>
    simp only [R]
    exact h.inv hx.ne'
  | succ k ih =>
    have hx' := add_pos hx one_pos
    simp only [R]
    exact (ih h hx).div (ih (h.add .one) hx') (r_pos k hx').ne'

theorem meanK (k : ℕ) {x : K} (hx : 0 < x) :
    ∃ d : K, 0 ≤ d ∧ d ≤ 1 ∧
      R k (x+1) - R k x = -R k (x+d) * k.factorial / rise k (x+d) := by
  let X : Hy ℝ := rep x
  have h : Reads x X := .rep x
  have e : Ev (∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      R k (X+1) - R k X = -R k (X+d) * k.factorial / rise k (X+d)) := by
    filter_upwards [h.ev_pos hx] using fun _ h => mean k h
  obtain ⟨D, e⟩ := ev_exists.mp e
  obtain ⟨e1, e⟩ := ev_and.mp e
  obtain ⟨e2, e⟩ := ev_and.mp e
  let d : K := K.of D
  have g : Reads d D := ((Moderate.const 1).of_bound (.of_le e1 e2)).reads
  have hn := g.nonneg e1
  have hd := add_pos_of_pos_of_nonneg hx hn
  exact ⟨d, hn, g.le .one e2, ((reads_r k (h.add .one) (add_pos hx one_pos)).sub
    (reads_r k h hx)).eq (((reads_r k (h.add g) hd).neg.mul (.natCast _)).div
      (reads_rise k (h.add g)) (rise_pos k hd).ne') e⟩

section
variable {x : K} {v : ℝ} (hv : 0 < v)
include hv

theorem step_add (hx : ExactPrice (-v) x) : ExactPrice (-v) (x+1) :=
  hx.add (Price.one.high (neg_lt_zero.mpr hv))

theorem rise_price (k : ℕ) (hx : ExactPrice (-v) x) :
    ExactPrice (-((k+1)*v)) (rise k x) := by
  induction k generalizing x with
  | zero => simpa [rise]
  | succ k ih =>
    rw [rise]
    push_cast
    rw [show -(((k : ℝ) + 1 + 1) * v) = -v + -((k+1)*v) by ring]
    exact hx.mul (ih (step_add hv hx))

/-- The iterated ratios have prices independent of x in this regime. -/
theorem r_price (k : ℕ) :
    ∃ r, ∀ x, ExactPrice (-v) x → ExactPrice r (R k (x : K)) := by
  induction k with
  | zero =>
    exact ⟨_, fun x hx => by rw [R]; exact hx.inv⟩
  | succ k ih =>
    obtain ⟨r, h⟩ := ih
    exact ⟨_, fun x hx => by rw [R]; exact (h x hx).div (h _ (step_add hv hx))⟩

/-- Crucial: the order of the tiny gap, *exactly*. -/
theorem gap_price (k : ℕ) (hx : ExactPrice (-v) x) (hpos : 0 < x) :
    ExactPrice ((k+1)*v) (1 - R (k+1) x) := by
  obtain ⟨r, h⟩ := r_price hv k
  obtain ⟨d, hd, hd', hdiff⟩ := meanK k hpos
  have pd := hx.add ((Price.one.of_le hd hd').high (neg_lt_zero.mpr hv))
  have pf : ExactPrice 0 (k.factorial : K) := by
    have t : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    simpa only [map_natCast] using ExactPrice.real t
  have pr := h _ (step_add hv hx)
  have t := (((h _ pd).neg.mul pf).div (rise_price hv k pd)).div pr
  rw [← hdiff, sub_div, div_self pr.ne_zero,
      show r+0 - -((k+1)*v) - r = (k+1)*v by ring] at t
  rwa [R]

end

/-! ## Low-height factorization -/

structure Factor (v : ℝ) where
  num : K
  den : K
  intN : IntK num
  intD : IntK den
  costN : ExactPrice (-v) num
  costD : ExactPrice (-v) den
  diff : Price 0 (num-den)

section

variable {v : ℝ}

def ratio (f : Factor v) := f.num / f.den

def total (l : List (Factor v)) := (l.map ratio).prod

theorem total_append (l l' : List (Factor v)) :
    total (l ++ l') = total l * total l' := by
  simp only [total, List.map_append, List.prod_append]

def flip (f : Factor v) : Factor v :=
  ⟨_, _, f.intD, f.intN, f.costD, f.costN, f.diff.sub_symm⟩

theorem total_flip (l : List (Factor v)) :
    total (l.map flip) = (total l)⁻¹ := by
  induction l with
  | nil => simp [total]
  | cons f l ih =>
    rw [List.map_cons]
    change ratio (flip f) * total (l.map flip) = (ratio f * total l)⁻¹
    simp only [ih, mul_inv, ratio, flip, inv_div]

theorem ratio_price (f : Factor v) : Price 0 (ratio f) :=
  (f.costN.price.div f.costD.low).mono (by simp)

theorem close (hv : 0 < v) (l : List (Factor v)) :
    High 0 (total l - 1) := by
  induction l with
  | nil => simp [total]
  | cons f l ih =>
    have h : High 0 (ratio f - 1) := by
      have t := (f.diff.div f.costD.low).high (show 0 < 0 - -v by simpa)
      rw [sub_div, div_self f.costD.ne_zero] at t
      exact t
    refine High.sub_trans ?_ h
    change High 0 (ratio f * total l - ratio f)
    simpa only [mul_sub, mul_one, add_zero] using (ratio_price f).mul_high ih

theorem factor (hv : 0 < v) {x : K} (hx : ExactPrice (-v) x)
    (hi : IntK x) (k : ℕ) :
    ∃ l : List (Factor v), total l = R (k+1) x := by
  induction k generalizing x with
  | zero =>
    refine ⟨[⟨_, _, hi.add .one, hi, step_add hv hx, hx, ?_⟩], ?_⟩
    · rw [add_sub_cancel_left]
      exact Price.one
    · change (x+1)/x*1 = _
      rw [R, R, R, mul_one, inv_div_inv]
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih hx hi
    obtain ⟨l', hl'⟩ := ih (step_add hv hx) (hi.add .one)
    refine ⟨l ++ l'.map flip, ?_⟩
    rw [R, total_append, total_flip, hl, hl', ← div_eq_mul_inv]

end

theorem floor_price (x : K) : Price 0 (x.floor - x) :=
  (Price.one.of_le (sub_nonneg.mpr x.floor_le)
    (sub_le_iff_le_add'.mpr x.lt_floor_add_one.le)).sub_symm

theorem tall {v : ℝ} (hv : 0 < v) :
    ∃ x : K, ExactPrice (-v) x ∧ IntK x ∧ 0 < x := by
  have cost := (ExactPrice.mon (-v)).add
    ((floor_price (mon (-v))).high (neg_lt_zero.mpr hv))
  rw [add_sub_cancel] at cost
  exact ⟨_, cost, .floor _, lt_of_le_of_ne
    (IntK.zero.le_floor_iff.mpr (mon_pos _).le) (Ne.symm cost.ne_zero)⟩

theorem winding {G : K}
    {p : ℝ} (hp : 0 < p) (hl : Low (-p) G) :
    ∃ v : ℝ, 0 < v ∧ v ≤ p ∧ ∃ l : List (Factor v), ExactPrice 0 ((1-total l)*G) := by
  obtain ⟨r, hr⟩ := exists_exact hl.ne_zero
  have rn := lt_of_le_of_lt (hr.price.le hl) (neg_lt_zero.mpr hp)
  obtain ⟨k, hk⟩ := exists_nat_gt (-r/p)
  let v := -r / ((k:ℝ)+1)
  have kn : 0 < (k:ℝ)+1 := by positivity
  have hv : 0 < v := div_pos (neg_pos.mpr rn) kn
  obtain ⟨x, hx, hi, hpos⟩ := tall hv
  obtain ⟨l, ht⟩ := factor hv hx hi k
  refine ⟨v, hv, (div_le_iff₀ kn).mpr ?_, l, ?_⟩

  · exact ((div_lt_iff₀' hp).mp (hk.trans (lt_add_one _))).le
  · rw [ht]
    simpa only [v, mul_div_cancel₀ _ kn.ne', neg_add_cancel]
      using (gap_price hv k hx hpos).mul hr

/-! ## Three-wire relations -/

section

/-- An integer relation between a pair of adjacent charges and
another charge. -/
structure Link (W : Type) where
  x : W
  y : W
  z : W
  α : K
  β : K
  γ : K

variable {W : Type}

def Link.eval (e : Link W) (θ : W → K) : K :=
  e.α * θ e.x + e.β * θ e.y - e.γ * θ e.z

structure Link.Sound (e : Link W) (u : ℝ) (qty : W → K) : Prop where
  intα : IntK e.α
  intβ : IntK e.β
  intγ : IntK e.γ
  costα : Price (-u) e.α
  costβ : Price (-u) e.β
  costγ : Price (-u) e.γ
  live : e.γ ≠ 0
  pair : qty e.y = qty e.x + 1
  lock : e.eval qty = 0

end

variable {W : Type}

theorem Link.eval_scale (e : Link W) (c : K) (θ : W → K) :
    e.eval (fun i => c * θ i) = c * e.eval θ := by unfold Link.eval; kring

theorem Link.eval_add (e : Link W) (θ θ' : W → K) :
    e.eval (fun i => θ i + θ' i) = e.eval θ + e.eval θ' := by unfold Link.eval; kring

/-! ## Knot

Standard finitely many stages. Ideal charge a unit factor
times G, actual rounded to an integer. -/

structure Knot (u : ℝ) (G : K) where
  pos : 0 < G
  int : IntK G
  low : Low (-u) G
  n : ℕ
  v : ℝ
  hv : 0 < v
  hu : v ≤ u
  f : Fin n → Factor v
  amp : Fin (n+1) → K
  small (i) : High 0 (amp i - 1)
  start : amp 0 = 1
  step (i : Fin n) : amp i.succ = amp i.castSucc * ratio (f i)
  gap : ExactPrice 0 ((1-amp (Fin.last n))*G)

variable {u : ℝ} {G : K}

theorem knot (hp : 0 < G) (hi : IntK G) (hu : 0 < u) (hl : Low (-u) G) :
    Nonempty (Knot u G) := by
  obtain ⟨v, hv, hvu, l, ht⟩ := winding hu hl
  refine ⟨⟨hp, hi, hl, l.length, v, hv, hvu, l.get, fun i => total (l.take i),
    fun _ => close hv _, ?_, ?_, ?_⟩⟩
  · simp [total]
  · intro i
    rw [Fin.val_succ, List.take_succ_eq_append_getElem i.isLt, total_append]
    simp only [total, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  · simpa

namespace Knot
variable (k : Knot u G)

abbrev Strand := Fin (k.n+1) × Bool
abbrev Pin := (Fin k.n × Bool) ⊕ Unit

def ideal (i : Fin (k.n+1)) := k.amp i * G

def charge (i : Fin (k.n+1)) :=
  if i = 0 ∨ i = Fin.last k.n then G else (k.ideal i).floor

def qty (w : k.Strand) :=
  if w.2 then k.charge w.1 + 1 else k.charge w.1

/-- The wobble: rounding error, a rotation that solves all the
step relations but has mismatch of exact valuation zero around
the loop. -/
def wobble (w : k.Strand) := k.qty w - k.ideal w.1

theorem qty_int (w : k.Strand) : IntK (k.qty w) := by
  have : IntK (k.charge w.1) := by
    unfold charge
    split
    · exact k.int
    · exact .floor _
  unfold qty
  split
  · exact this.add .one
  · exact this

theorem first : k.qty (0, false) = G := by simp [qty, charge]
theorem last : k.qty (Fin.last k.n, false) = G := by simp [qty, charge]

theorem wobble_pair (i) : k.wobble (i, true) = k.wobble (i, false) + 1 := by
  change k.charge i + 1 - k.ideal i = k.charge i - k.ideal i + 1
  kring

theorem wobble_first : k.wobble (0, false) = 0 := by
  simp only [wobble, first, ideal, k.start, one_mul, sub_self]

theorem wobble_last : ExactPrice 0 (k.wobble (Fin.last k.n, false)) := by
  unfold wobble
  rw [k.last]
  simpa only [ideal, sub_mul, one_mul] using k.gap

theorem wobble_price (w : k.Strand) : Price 0 (k.wobble w) := by
  obtain ⟨i, b⟩ := w
  have : Price 0 (k.wobble (i, false)) := by
    by_cases h : i = 0 ∨ i = Fin.last k.n
    · rcases h with rfl|rfl
      · rw [k.wobble_first]; exact .zero
      · exact k.wobble_last.price
    change Price 0 (k.charge i - _)
    rw [charge, ite_eq_right h]
    exact floor_price _
  cases b
  · exact this
  · rw [k.wobble_pair]; exact this.add .one

include k in theorem upos : 0 < u := k.hv.trans_le k.hu

theorem near (w : k.Strand) :
    G ≤ 2 * k.qty w ∧ k.qty w ≤ 2 * G := by
  obtain ⟨r, pr⟩ := exists_exact k.pos.ne'
  have diff : High r (k.qty w - G) := by
    refine ((k.wobble_price w).high
      ((pr.price.le k.low).trans_lt (neg_lt_zero.mpr k.upos))).sub_trans ?_
    simpa only [ideal, sub_mul, one_mul, zero_add] using (k.small w.1).mul_price pr.price
  have lt : |2*(k.qty w-G)| < G := by
    have m := (Price.ofNat 2).mul_high diff
    rw [zero_add] at m
    exact (m.abs_lt pr.low).trans_eq (abs_of_pos k.pos)
  obtain ⟨l, h⟩ := abs_lt.mp lt
  constructor <;> linarith only [l, h, k.pos]

/-! ### The step relations -/

def err (i : Fin k.n) (b : Bool) :=
  (k.f i).den * k.qty (i.succ, b) - (k.f i).num * k.qty (i.castSucc, false)

def crossing (i : Fin k.n) (b : Bool) : Link k.Strand where
  x := (i.castSucc, false)
  y := (i.castSucc, true)
  z := (i.succ, b)
  α := (k.f i).num - k.err i b
  β := k.err i b
  γ := (k.f i).den

def clasp : Link k.Strand where
  x := (Fin.last k.n, false)
  y := (Fin.last k.n, true)
  z := (0, false)
  α := 1
  β := 0
  γ := 1

def link : k.Pin → Link k.Strand :=
  Sum.elim (Function.uncurry k.crossing) (fun _ => k.clasp)

theorem eval_clasp (θ) :
    k.clasp.eval θ = θ (Fin.last k.n, false) - θ (0, false) := by
  simp [Link.eval, clasp]

theorem err_eq (i : Fin k.n) (b : Bool) :
    k.err i b =
      (k.f i).den * k.wobble (i.succ, b) - (k.f i).num * k.wobble (i.castSucc, false) := by
  simp only [err, wobble, ideal, k.step, ratio]
  kring [(k.f i).costD.ne_zero]

theorem costβ (i : Fin k.n) (b : Bool) :
    Price (-k.v) (k.err i b) := by
  rw [k.err_eq]
  have h := ((k.f i).costD.price.mul (k.wobble_price (i.succ, b))).sub
    ((k.f i).costN.price.mul (k.wobble_price (i.castSucc, false)))
  rwa [add_zero] at h

theorem costα (i : Fin k.n) (b : Bool) :
    Price (-k.v) (k.crossing i b).α :=
  (k.f i).costN.price.sub (k.costβ i b)

theorem eval_wobble (i : Fin k.n) (b : Bool) :
    (k.crossing i b).eval k.wobble = 0 := by
  simp only [Link.eval, crossing, k.err_eq, k.wobble_pair]
  kring

theorem sound (j : k.Pin) : (k.link j).Sound u k.qty := by
  rcases j with ⟨i, b⟩|_
  · have h : IntK (k.err i b) :=
      ((k.f i).intD.mul (k.qty_int _)).sub ((k.f i).intN.mul (k.qty_int _))
    have le := neg_le_neg k.hu
    change (k.crossing i b).Sound _ _
    refine ⟨(k.f i).intN.sub h, h, (k.f i).intD,
      (k.costα i b).mono le, (k.costβ i b).mono le, (k.f i).costD.price.mono le,
      (k.f i).costD.ne_zero, rfl, ?_⟩
    simp only [Link.eval, crossing, err,
      show k.qty (i.castSucc, true) = k.qty (i.castSucc, false)+1 from rfl]
    kring
  · have h : Price (-u) (1 : K) := Price.one.mono (neg_nonpos.mpr k.upos.le)
    change k.clasp.Sound _ _
    refine ⟨.one, .zero, .one, h, .zero, h, one_ne_zero, rfl, ?_⟩
    rw [k.eval_clasp, k.last, k.first, sub_self]

/-! ### Linear algebra

Uniqueness for the step relations given both initial values.
The clasp condition eliminates the wobble and leaves only a
multiple of the charge vector. -/

theorem unique {θ φ : k.Strand → K} (hi : ∀ b, θ (0, b) = φ (0, b))
    (h : ∀ i b, (k.crossing i b).eval θ = (k.crossing i b).eval φ) :
    θ = φ := by
  funext ⟨i, b⟩
  induction i using Fin.induction generalizing b with
  | zero => exact hi b
  | succ i ih =>
    have e := h i b
    simp only [Link.eval, crossing, ih] at e
    exact mul_left_cancel₀ (k.f i).costD.ne_zero (sub_right_inj.mp e)

theorem clasp_price : ExactPrice 0 (k.clasp.eval k.wobble) := by
  rw [k.eval_clasp, k.wobble_first, sub_zero]
  exact k.wobble_last

theorem rotates (θ) (h : ∀ j, (k.link j).eval θ = 0) :
    θ = fun i => θ (0, false)/G * k.qty i := by
  let r := θ (0, false)/G
  have hr : θ (0, false) = r * k.qty (0, false) := by
    rw [k.first]
    exact (div_mul_cancel₀ _ k.pos.ne').symm
  let d := θ (0, true) - r * k.qty (0, true)
  have e : θ = fun i => r * k.qty i + d * k.wobble i := by
    apply k.unique
    · intro b; cases b
      · rw [k.wobble_first, mul_zero, add_zero]; exact hr
      · rw [k.wobble_pair, k.wobble_first, zero_add, mul_one]
        exact (add_sub_cancel _ _).symm
    · intro i b
      have g : (k.crossing i b).eval k.qty = 0 := (k.sound (.inl (i, b))).lock
      rw [Link.eval_add, Link.eval_scale, Link.eval_scale, g, k.eval_wobble,
        mul_zero, mul_zero, zero_add]
      exact h (.inl (i, b))
  have c : k.clasp.eval θ = 0 := h (.inr ())
  have g : k.clasp.eval k.qty = 0 := (k.sound (.inr ())).lock
  rw [e, Link.eval_add, Link.eval_scale, Link.eval_scale, g, mul_zero, zero_add] at c
  have t := (mul_eq_zero.mp c).resolve_right k.clasp_price.ne_zero
  simp only [t, zero_mul, add_zero] at e
  exact e

/-! Solve all the relations: first solve at crossings with zero
initial values, then correct by adding a multiple of the wobble.
The price estimates here need not be uniform in an ordinary
archimedean sense, just in the valuation. -/

section

variable (f : k.Pin → K)

def flow : Fin (k.n+1) → Bool → K :=
  Fin.induction (motive := fun _ => Bool → K) (fun _ => 0) fun i xs b =>
    ((k.crossing i b).α * xs false + k.err i b * xs true - f (.inl (i, b))) / (k.f i).den

def state : k.Strand → K := Function.uncurry (k.flow f)

theorem flow_succ (i : Fin k.n) (b : Bool) :
    k.flow f i.succ b =
      ((k.crossing i b).α * k.flow f i.castSucc false +
        k.err i b * k.flow f i.castSucc true - f (.inl (i, b))) / (k.f i).den := by
  unfold flow; rw [Fin.induction_succ]

theorem eval_state (i : Fin k.n) (b : Bool) :
    (k.crossing i b).eval (k.state f) = f (.inl (i, b)) := by
  change (k.crossing i b).α * k.flow f i.castSucc false +
    k.err i b * k.flow f i.castSucc true - (k.f i).den * k.flow f i.succ b = _
  rw [k.flow_succ, mul_div_cancel₀ _ (k.f i).costD.ne_zero, sub_sub_cancel]

theorem cost_state (pf : ∀ j, Price 0 (f j)) (w : k.Strand) :
    Price 0 (k.state f w) := by
  obtain ⟨i, b⟩ := w
  change Price 0 (k.flow f i b)
  induction i using Fin.induction generalizing b with
  | zero =>
    simp only [flow, Fin.induction_zero]
    exact .zero
  | succ i ih =>
    rw [k.flow_succ]
    have h := ((k.costα i b).mul (ih false)).add ((k.costβ i b).mul (ih true))
    rw [add_zero] at h
    exact ((h.sub ((pf _).mono (neg_nonpos.mpr k.hv.le))).div (k.f i).costD.low).mono
      (by simp)

def correction :=
  (f (.inr ()) - k.clasp.eval (k.state f)) / k.clasp.eval k.wobble

def solve (w) := k.state f w + k.correction f * k.wobble w

theorem eval_solve (j) : (k.link j).eval (k.solve f) = f j := by
  unfold solve
  rw [Link.eval_add, Link.eval_scale]
  rcases j with ⟨i, b⟩|⟨⟩
  · rw [show k.link (.inl (i, b)) = k.crossing i b from rfl,
      k.eval_state, k.eval_wobble, mul_zero, add_zero]
  · rw [show k.link (.inr ()) = k.clasp from rfl, correction,
      div_mul_cancel₀ _ k.clasp_price.ne_zero, add_sub_cancel]

theorem cost_solve (pf : ∀ j, Price 0 (f j)) (w) :
    Price 0 (k.solve f w) := by
  have clasp : Price 0 (k.clasp.eval (k.state f)) := by
    rw [k.eval_clasp]
    exact (k.cost_state f pf _).sub (k.cost_state f pf _)
  have pc : Price 0 (k.correction f) :=
    (((pf _).sub clasp).div k.clasp_price.low).mono (by simp)
  exact (k.cost_state f pf _).add ((pc.mul (k.wobble_price _)).mono (by simp))

end
end Knot

/-! ## A network before compilation

The interface for the next step of the construction. Includes
all the target charges; the relations are `Link`s; the duals
hit exactly one failed relation. -/

section
open Circuit

open Classical in
def hit {A : Type} (i j : A) : K := if i = j then 1 else 0

theorem price_hit {A : Type} (i j : A) : Price 0 (hit i j) := by
  unfold hit; split
  · exact .one
  · exact .zero

structure Net (V : Tablet) (G : K) (q : V → K) (u : ℝ) where
  Wire : Tablet
  Row : Tablet
  link : Row → Link Wire
  base : Wire
  port : V → Wire
  qty : Wire → K
  dual : Row → Wire → K
  lift_x : Lifts fun j => (link j).x
  lift_y : Lifts fun j => (link j).y
  lift_z : Lifts fun j => (link j).z
  lift_α : Lifts fun j => (link j).α
  lift_β : Lifts fun j => (link j).β
  lift_γ : Lifts fun j => (link j).γ
  lift_port : Lifts port
  lift_qty : Lifts qty
  lift_dual : Lifts (Function.uncurry dual)
  base_qty : qty base = G
  ports (i) : qty (port i) = q i
  int (w) : IntK (qty w)
  near : Near qty G
  sound (j) : (link j).Sound u qty
  left_inv (i j) : (link j).eval (dual i) = hit i j
  rotates (θ) : (∀ j, (link j).eval θ = 0) → ∀ i, θ (port i) = θ base / G * q i
  cost (j w) : Price (-u) (dual j w)
  wires : Price (-u) (tabCard Wire)
  rows : Price (-u) (tabCard Row)

end
open Circuit

open Classical in
theorem lifts_hit {X A R S : Type} [Reps X R] [Reps A S] [DiscreteZ A]
    {f g : X → A} (hf : Lifts f) (hg : Lifts g) :
    Lifts fun x => hit (f x) (g x) :=
  (hf.eq hg).if_then_else (.const _) (.const _)

section

variable {X A B : Type}

theorem near_sum (hp : 0 < G) {f : A ⊕ B → K}
    (hf : Near (fun a => f (.inl a)) G)
    (hg : Near (fun b => f (.inr b)) G) :
    Near f G := by
  obtain ⟨m, p, hm⟩ := hf
  obtain ⟨n, r, hn⟩ := hg
  have aux {x : K} {t : ℝ} (ht : 0 < t) (e : t ≤ max m n)
      (h : G ≤ K.real t * x ∧ x ≤ K.real t * G) :
      G ≤ K.real (max m n) * x ∧ x ≤ K.real (max m n) * G := by
    have le := K.real_strictMono.monotone e
    have pos : 0 < K.real t := by simpa using K.real_strictMono ht
    have hx := pos_of_mul_pos_right (hp.trans_le h.1) pos.le
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right le hx.le),
      h.2.trans (mul_le_mul_of_nonneg_right le hp.le)⟩
  refine ⟨max m n, p.trans_le (le_max_left ..), ?_⟩
  rintro (a|b)
  · exact aux p (le_max_left ..) (hm a)
  · exact aux r (le_max_right ..) (hn b)

omit [Zoom] in
theorem lifts_cases {Y R S T U : Type} [Reps X R] [Reps Y S]
    [Reps A T] [Reps B U] {f : X × (A ⊕ B) → Y}
    (hl : Lifts (fun p : X × A => f (p.1, .inl p.2)))
    (hr : Lifts (fun p : X × B => f (p.1, .inr p.2))) :
    Lifts f := by
  refine ⟨fun p => Sum.elim (fun a => hl.model (p.1, a))
    (fun b => hr.model (p.1, b)) p.2, ?_⟩
  rintro ⟨x, a|b⟩ _ p h
  · obtain ⟨z, hz, e⟩ := reads_inl_iff.mp h.snd
    refine (hl.models.reads_univ (h.fst.pair hz)).congr ?_
    filter_upwards [e] with i hi
    rw [hi]; rfl
  · obtain ⟨z, hz, e⟩ := reads_inr_iff.mp h.snd
    refine (hr.models.reads_univ (h.fst.pair hz)).congr ?_
    filter_upwards [e] with i hi
    rw [hi]; rfl

theorem cheap_card {R : Type} [Reps A R] [Tabular A] [Fintype A] :
    Price 0 (tabCard A) := by
  rw [tabCard_fintype]
  exact .natCast _

end

theorem low_int {a : K} (hi : IntK a) (ha : a ≠ 0) : Low 0 a := by
  refine ExactPrice.one.low.of_abs_le ?_
  rcases lt_or_gt_of_ne ha with h|h
  · simpa only [zero_add, abs_one, abs_of_neg h] using
      (IntK.zero.add_one_le hi.neg (neg_pos.mpr h))
  · simpa only [zero_add, abs_one, abs_of_pos h] using (IntK.zero.add_one_le hi h)

/-! ## Making a net

Attach each requested port, via its approximation relation,
to the first pair of knot charges. -/

structure Frame (V : Tablet) (G : K) (q : V → K) (u : ℝ) where
  k : Knot u G
  near : Near q G
  lift : Lifts q
  int (i) : IntK (q i)
  a : V → K
  b : V → K
  la : Lifts a
  lb : Lifts b
  approx (i) : IntK (a i) ∧ IntK (b i) ∧ a i ≠ 0 ∧ Price (-u) (a i) ∧
    Price (-u) (b i) ∧ Price (-u) (a i * q i - b i * G)
  card : Price (-u) (tabCard V)

namespace Frame

variable {V : Tablet} {q : V → K} (t : Frame V G q u)

abbrev Wires := t.k.Strand ⊕ V
abbrev Rows := t.k.Pin ⊕ V

def err (i : V) := t.a i * q i - t.b i * G

def hook (i : V) : Link t.Wires where
  x := .inl (0, false)
  y := .inl (0, true)
  z := .inr i
  α := t.b i - t.err i
  β := t.err i
  γ := t.a i

def link : t.Rows → Link t.Wires :=
  Sum.elim (fun j =>
    let e := t.k.link j
    ⟨.inl e.x, .inl e.y, .inl e.z, e.α, e.β, e.γ⟩) t.hook

def qty : t.Wires → K := Sum.elim t.k.qty q

theorem hook_sound (i : V) : (t.hook i).Sound u t.qty := by
  obtain ⟨ia, ib, nz, pa, pb, pe⟩ := t.approx i
  have ie : IntK (t.err i) := (ia.mul (t.int i)).sub (ib.mul t.k.int)
  refine ⟨ib.sub ie, ie, ia, pb.sub pe, pe, pa, nz, rfl, ?_⟩
  simp only [Link.eval, hook, qty, Sum.elim_inl, Sum.elim_inr, err,
    show t.k.qty (0, true) = t.k.qty (0, false)+1 from rfl, t.k.first]
  kring

theorem sound (j) : (t.link j).Sound u t.qty := by
  rcases j with j|i
  · have s := t.k.sound j
    exact ⟨s.intα, s.intβ, s.intγ, s.costα, s.costβ, s.costγ, s.live, s.pair, s.lock⟩
  · exact t.hook_sound i

theorem rotates (θ : t.Wires → K) (h : ∀ j, (t.link j).eval θ = 0)
    (i : V) : θ (.inr i) = θ (.inl (0, false)) / G * q i := by
  let r := θ (.inl (0, false)) / G
  have e := t.k.rotates (fun j => θ (.inl j)) fun j => h (.inl j)
  have he : (t.hook i).eval θ = (t.hook i).eval (fun w => r * t.qty w) := by
    rw [Link.eval_scale, (t.hook_sound i).lock, mul_zero]
    exact h (.inr i)
  have ex : θ (t.hook i).x = r * t.qty (t.hook i).x := congrFun e (0, false)
  have ey : θ (t.hook i).y = r * t.qty (t.hook i).y := congrFun e (0, true)
  rw [Link.eval, Link.eval, ex, ey] at he
  exact mul_left_cancel₀ (t.hook_sound i).live (sub_right_inj.mp he)

/-! ### Duals: solve the knot and extend across each attachment -/

def seed (j : t.Rows) : t.k.Strand → K := t.k.solve fun i => hit j (.inl i)

def outer (j : t.Rows) (i : V) :=
  ((t.hook i).α * t.seed j (0, false) + t.err i * t.seed j (0, true)
    - hit j (.inr i)) / t.a i

def dual (j : t.Rows) : t.Wires → K := Sum.elim (t.seed j) (t.outer j)

theorem left_inv (i j) : (t.link j).eval (t.dual i) = hit i j := by
  rcases j with j|j
  · exact t.k.eval_solve (fun l => hit i (.inl l)) j
  · change (t.hook j).α * t.seed i (0, false) + t.err j * t.seed i (0, true) -
      t.a j * t.outer i j = _
    rw [outer, mul_div_cancel₀ _ (t.approx j).2.2.1, sub_sub_cancel]

theorem cost (j w) : Price (-u) (t.dual j w) := by
  have h (x) : Price 0 (t.seed j x) :=
    t.k.cost_solve (fun l => hit j (.inl l)) (fun _ => price_hit _ _) x
  have le := neg_nonpos.mpr t.k.upos.le
  rcases w with x|i
  · exact (h x).mono le
  · have s := t.hook_sound i
    have p := (s.costα.mul (h (0, false))).add (s.costβ.mul (h (0, true)))
    rw [add_zero] at p
    exact ((p.sub ((price_hit j (.inr i)).mono le)).div (low_int s.intγ s.live)).mono
      (by simp)

/-! ### Lifts and assembly -/

local instance (k : Knot u G) : StandardZ k.Pin where
  reads_iff {a x} := by
    have c : Reads a a := by
      rcases a with a|b
      · exact (Reads.standard a).inl
      · exact (Reads.standard b).inr
    exact ⟨fun h => h.ev_eq c, fun e => c.congr (e.mono Eq.symm)⟩

theorem lift_seed : Lifts (Function.uncurry t.seed) := by
  have h : Lifts (fun p : t.k.Strand × t.Rows => t.seed p.2 p.1) := by
    apply lifts_cases
    · exact lifts_standard _
    · simp only [seed, hit, reduceCtorEq, ↓reduceIte]
      exact LiftsOn.id.fst.standard _
  exact (LiftsOn.id.snd.pair LiftsOn.id.fst).post h

theorem lift_err : Lifts t.err :=
  (t.la.mul t.lift).sub (t.lb.mul (.const _))

theorem lift_α : Lifts (fun i => (t.hook i).α) :=
  t.lb.sub t.lift_err

theorem lift_dual : Lifts (Function.uncurry t.dual) := by
  refine lifts_cases t.lift_seed ?_
  have a : Lifts (fun p : t.Rows × V => p.1) := LiftsOn.id.fst
  have b : Lifts (fun p : t.Rows × V => p.2) := LiftsOn.id.snd
  have s (x) : Lifts (fun p : t.Rows × V => t.seed p.1 x) :=
    (a.pair (.const x)).post t.lift_seed
  exact ((((b.post t.lift_α).mul (s _)).add
    ((b.post t.lift_err).mul (s _))).sub (lifts_hit a b.inr)).div
    (b.post t.la) (fun _ _ => (t.approx _).2.2.1)

def net : Net V G q u where
  Wire := .of t.Wires
  Row := .of t.Rows
  link := t.link
  base := .inl (0, false)
  port := .inr
  qty := t.qty
  dual := t.dual
  lift_x := .sum_cases (lifts_standard _) (.const _)
  lift_y := .sum_cases (lifts_standard _) (.const _)
  lift_z := .sum_cases (lifts_standard _) LiftsOn.id.inr
  lift_α := .sum_cases (lifts_standard _) t.lift_α
  lift_β := .sum_cases (lifts_standard _) t.lift_err
  lift_γ := .sum_cases (lifts_standard _) t.la
  lift_port := LiftsOn.id.inr
  lift_qty := lifts_sum_elim (lifts_standard _) t.lift
  lift_dual := t.lift_dual
  base_qty := t.k.first
  ports _ := rfl
  int := by
    rintro (w|i)
    · exact t.k.qty_int w
    · exact t.int i
  near := by
    refine near_sum t.k.pos ⟨2, by norm_num, ?_⟩ t.near
    rw [map_ofNat]
    exact t.k.near
  sound := t.sound
  left_inv := t.left_inv
  rotates := t.rotates
  cost := t.cost
  wires := by
    change Price _ (tabCard (t.k.Strand ⊕ V))
    rw [tabCard_sum]
    exact (cheap_card.mono (neg_nonpos.mpr t.k.upos.le)).add t.card
  rows := by
    change Price _ (tabCard (t.k.Pin ⊕ V))
    rw [tabCard_sum]
    exact (cheap_card.mono (neg_nonpos.mpr t.k.upos.le)).add t.card

end Frame

/-- Thin-link network existence. -/
theorem net (hu : 0 < u) (hG : 0 < G) (hi : IntK G) (hl : Low (-u) G)
    {V : Tablet} {q : V → K} (hNear : Near q G) (hLift : Lifts q)
    (hInt : ∀ i, IntK (q i)) (a b : V → K) (ha : Lifts a) (hb : Lifts b)
    (hApprox : ∀ i, IntK (a i) ∧ IntK (b i) ∧ a i ≠ 0 ∧ Price (-u) (a i) ∧
      Price (-u) (b i) ∧ Price (-u) (a i * q i - b i * G))
    (hCard : Price (-u) (tabCard V)) :
    Nonempty (Net V G q u) := by
  obtain ⟨k⟩ := knot hG hi hu hl
  exact ⟨Frame.net ⟨k, hNear, hLift, hInt, a, b, ha, hb, hApprox, hCard⟩⟩

end

/-!
# 2. Slot dial

ADS “The integer relations between stations” (`demit`).

For each row `α X + β Y - γ Z = 0` of a net, we want a circuit
making one turn, stepping by signed copies of `X`, `Y`, `Z`, with
net effect `2(α X + β Y - γ Z)`. The dial supplies ticks for that
circuit and the signed instructions at each tick.

We need:
* a balanced schedule keeping the partial counts near their linear
  interpolation;
* everything tabular, length and counts controlled;
* two elementary facts for solving a first difference equation:
  cyclic closure, and a step response for an impulse.
-/

section
open ZoomCalc

variable [Zoom] {u : ℝ} {V : Tablet} {G : K} {q : V → K}

section

structure Nice (u : ℝ) (x : K) : Prop where
  int : IntK x
  price : Price (-u) x

def Link.combo {W : Type} (e : Link W) (a b c : K) (θ : W → K) : K :=
  a * θ e.x + b * θ e.y + c * θ e.z

open Classical in
def sign (b : Prop) : K := if b then 1 else -1

structure Dial (n : Net V G q u) where
  Tick : Tablet
  card : Price (-(2*u)) (tabCard Tick)
  next : Tick → Tick
  wrap : Tick → K
  lift_next : Lifts next
  closure (f : Tick → K) (x : K) : Lifts f →
    (∀ t, f (next t) - f t = wrap t * x) → x = 0
  jump : Tick × Tick → K
  lift_jump : Lifts jump
  cost_jump (s) : Price 0 (jump s)
  response (s t) : jump (s, next t) - jump (s, t) = hit s t - wrap t
  cx : n.Row × Tick → K
  cy : n.Row × Tick → K
  cz : n.Row × Tick → K
  leg : n.Row × Tick → n.Wire
  plus : n.Row × Tick → Prop
  lift_x : Lifts cx
  lift_y : Lifts cy
  lift_z : Lifts cz
  lift_leg : Lifts leg
  lift_plus : Lifts plus
  nice_x (s) : Nice u (cx s)
  nice_y (s) : Nice u (cy s)
  nice_z (s) : Nice u (cz s)
  balanced (s) : ∃ r : K,
    |cx s - r * (n.link s.1).α| ≤ 3 ∧
    |cy s - r * (n.link s.1).β| ≤ 3 ∧
    |cz s - r * -(n.link s.1).γ| ≤ 3
  owner (s) :
    leg s = (n.link s.1).x ∨ leg s = (n.link s.1).y ∨ leg s = (n.link s.1).z
  step (j t θ) :
    (n.link j).combo (cx (j, next t)) (cy (j, next t)) (cz (j, next t)) θ -
      (n.link j).combo (cx (j, t)) (cy (j, t)) (cz (j, t)) θ =
    sign (plus (j, t)) * θ (leg (j, t)) - wrap t * (2 * (n.link j).eval θ)

end

open Ultra J
open scoped ZoomCalc.Tablet

/-! ## Ticks

A hyper-integer interval `[0, 6N)`. Every row gets the same
interval, with the same successor, wrap function and impulse
response. -/

structure Clock (u : ℝ) where
  N : K
  int : IntK N
  pos : 0 < N
  exact : ExactPrice (-(2*u)) N
  hu : 0 < u

theorem clock (hu : 0 < u) : Nonempty (Clock u) := by
  obtain ⟨N, e, i, p⟩ := tall (show 0 < 2*u by positivity)
  exact ⟨⟨N, i, p, e, hu⟩⟩

namespace Clock
variable (c : Clock u)

theorem two : IntK 2 := by simpa using IntK.natCast 2
theorem three : IntK 3 := by simpa using IntK.natCast 3
theorem six : IntK 6 := by simpa using IntK.natCast 6

def D := 6 * c.N

theorem d_pos : 0 < c.D := mul_pos (by norm_num) c.pos

def stop : Zed := ⟨c.D, six.mul c.int⟩
abbrev Tick := Set.Ico 0 c.stop

def num (t : c.Tick) := t.1.val

theorem lo (t) : 0 ≤ c.num t := t.property.1
theorem hi (t) : c.num t < c.D := t.property.2
theorem whole (t) : IntK (c.num t) := t.1.int

theorem lift_root : Lifts (fun t : c.Tick => t.val) :=
  (show Lifts (fun t : c.Tick => t) from .id)

def first : c.Tick := ⟨0, le_rfl, c.d_pos⟩

theorem lift_num : Lifts c.num := Zed.lifts_val_iff.mpr c.lift_root

theorem reads_card {d : Hy ℤ} (h : Reads c.stop d) :
    Reads c.D (↑(Finset.Ico 0 d).card) := by
  refine (Zed.reads.mp h).congr ?_
  have e := (Zed.le_iff .zero h).mp c.d_pos.le
  filter_upwards [e] with i hi
  rw [Int.card_Ico, sub_zero]
  exact_mod_cast (Int.toNat_of_nonneg hi).symm

theorem tabulates {d : Hy ℤ} (h : Reads c.stop d) :
    Tabulates c.Tick (Finset.Ico 0 d) where
  moderate := (c.reads_card h).moderate
  complete {t x} hx := by
    simp only [Finset.mem_Ico, ev_and]
    exact ⟨(Zed.le_iff .zero hx).mp t.property.1, (Zed.lt_iff hx h).mp t.property.2⟩
  sound {x} hx := by
    simp only [Finset.mem_Ico, ev_and] at hx
    have m : Moderate ↑x :=
      (Zed.reads.mp h).moderate.of_bound (.of_le
        (hx.1.mono fun h => by exact_mod_cast h)
        (hx.2.mono fun h => by exact_mod_cast h.le))
    have r : Reads (⟨K.of ↑x, x, m.reads⟩ : Zed) x := m.reads
    exact ⟨⟨_, (Zed.le_iff .zero r).mpr hx.1, (Zed.lt_iff r h).mpr hx.2⟩, r⟩

local instance : Tabular c.Tick :=
  (c.tabulates (.rep _)).tabular

theorem card : Price (-(2*u)) (tabCard c.Tick) := by
  have h : tabCard c.Tick = c.D :=
    (c.tabulates (.rep _)).reads_tabCard.uniq (c.reads_card (.rep _))
  rw [h, D]
  exact ((Price.ofNat 6).mul c.exact.price).mono (by simp)

def next (t : c.Tick) : c.Tick :=
  if h : t.val+1 < c.stop then
    ⟨t.val+1, add_nonneg t.property.1 zero_le_one, h⟩
  else c.first

def wrap (t : c.Tick) : K := if t.val+1 < c.stop then 0 else 1

theorem lift_next : Lifts c.next := by
  have h : Lifts (fun t : c.Tick => t.val+1) := c.lift_root.add (.const 1)
  have p := Zed.lifts_lt h (.const c.stop)
  change Lifts (fun t => (c.next t).val)
  refine (p.if_then_else h (.const c.first.val)).congr ?_
  intro t _
  by_cases e : t.val+1 < c.stop <;> simp only [next, e, ↓reduceDIte, ↓reduceIte]

theorem cases_next (t) :
    (c.num (c.next t) = c.num t + 1 ∧ c.wrap t = 0) ∨
    (c.num (c.next t) = 0 ∧ c.wrap t = 1 ∧ c.num t + 1 = c.D) := by
  by_cases h : t.val+1 < c.stop
  · rw [next, dite_eq_left h, wrap, ite_eq_left h]
    exact .inl ⟨rfl, rfl⟩
  · rw [next, dite_eq_right h, wrap, ite_eq_right h]
    exact .inr ⟨rfl, rfl, le_antisymm ((c.whole t).add_one_le c.stop.int (c.hi t))
      (not_lt.mp h)⟩

def ledge (s : c.Tick) (r : K) : K := if c.num s < r then 1 else 0

def jump (p : c.Tick × c.Tick) := c.ledge p.1 (c.num p.2)

theorem cost_jump (p) : Price 0 (c.jump p) := by
  unfold jump ledge
  split
  · exact .one
  · exact .zero

theorem lift_jump : Lifts c.jump := by
  have p : Lifts (fun t : c.Tick × c.Tick => c.num t.1 < c.num t.2) :=
    Zed.lifts_lt (LiftsOn.id.fst.post c.lift_root) (LiftsOn.id.snd.post c.lift_root)
  exact p.if_then_else (.const _) (.const _)

theorem gain (s t : c.Tick) :
    c.ledge s (c.num t + 1) - c.ledge s (c.num t) = hit s t := by
  unfold ledge hit
  by_cases e : s = t
  · subst t
    rw [ite_eq_left (lt_add_one _), ite_eq_right (lt_irrefl _), ite_eq_left rfl, sub_zero]
  · have h : c.num s ≠ c.num t := fun h => e (Subtype.ext (Zed.ext h))
    rw [ite_eq_right e]
    rcases lt_or_gt_of_ne h with h|h
    · rw [ite_eq_left (h.trans (lt_add_one _)), ite_eq_left h, sub_self]
    · rw [ite_eq_right (not_lt.mpr ((c.whole t).add_one_le (c.whole s) h)),
        ite_eq_right h.not_gt, sub_self]

theorem response (s t) :
    c.jump (s, c.next t) - c.jump (s, t) = hit s t - c.wrap t := by
  rw [← c.gain]
  change c.ledge s (c.num (c.next t)) - c.ledge s (c.num t) = _
  rcases c.cases_next t with ⟨a, b⟩ | ⟨a, b, e⟩
  · rw [a, b, sub_zero]
  · rw [a, b, e, show c.ledge s 0 = 0 from ite_eq_right (not_lt.mpr (c.lo s)),
      show c.ledge s c.D = 1 from ite_eq_left (c.hi s)]
    kring

/-- An extreme value principle for tabular types. -/
theorem max_exists {A R : Type} [Reps A R] [Tabular A] (a : A)
    {f : A → K} (h : Lifts f) : ∃ x, ∀ y, f y ≤ f x := by
  have e : Ev (∃ x ∈ tableZ A, ∀ y ∈ tableZ A, h.model y ≤ h.model x) := by
    filter_upwards [(Reads.rep a).mem_tableZ] with i hi
    exact Finset.exists_max_image _ _ ⟨_, hi⟩
  obtain ⟨x, hx⟩ := ev_exists.mp e
  obtain ⟨m, g⟩ := ev_and.mp hx
  obtain ⟨b, r⟩ := (ZoomCalc.tabulates A).sound m
  refine ⟨b, fun y => (h.models.reads_univ (.rep y)).le (h.models.reads_univ r) ?_⟩
  filter_upwards [g, (Reads.rep y).mem_tableZ] with i h m
  exact h _ m

theorem closure (f : c.Tick → K) (x : K) (h : Lifts f)
    (inc : ∀ t, f (c.next t) - f t = c.wrap t * x) : x = 0 := by
  -- Add a ramp to distribute the increment uniformly.
  let g (t) := c.D * f t + c.num t * x
  have hg : Lifts g :=
    ((LiftsOn.const _).mul h).add (c.lift_num.mul (.const _))
  have step (t) : g (c.next t) - g t = x := by
    unfold g
    rcases c.cases_next t with ⟨a, b⟩|⟨a, b, e⟩
    · kring [inc t, a, b]
    · kring [inc t, a, b, e]
  obtain ⟨t, ht⟩ := max_exists c.first hg
  obtain ⟨s, hs⟩ := max_exists c.first hg.neg
  apply le_antisymm
  · exact (step t) ▸ sub_nonpos.mpr (ht (c.next t))
  · exact (step s) ▸ sub_nonneg.mpr (neg_le_neg_iff.mp (hs (c.next s)))

/-! ## The balanced schedule

Here is the arithmetic of our digital line. We interleave
three lanes strictly. For elapsed time `t` and lane offset
`k ∈ {0, 1, 2}` there have been `s = floor((t+k)/3)` steps in
that lane; if the signed integer for that lane is `z`, its
running count is

`2 floor (s * (N+z)/(2N)) - s`. -/

def lane (k t : K) := K.floor ((t+k)/3)

def count (k z t : K) :=
  2 * K.floor (lane k t * (c.N+z) / (2*c.N)) - lane k t

section
variable {A R : Type} [Reps A R]

theorem lifts_div_floor {f : A → K} (h : Lifts f) (hi : ∀ a, IntK (f a))
    {d : K} (hd : IntK d) (hp : 0 < d) :
    Lifts (fun a => (f a / d).floor) := by
  -- A half-unit safety margin in the numerator.
  have g : Lifts (fun a => (f a + 1/2) / d) :=
    (h.add (.const _)).div (.const _) (fun _ _ => hp.ne')
  refine ⟨fun a => ↑⌊g.model a⌋, ?_⟩
  intro a _ x hx
  let z := (f a / d).floor
  have zi : IntK z := .floor _
  have l : z < (f a + 1/2)/d := by
    have h₁ : z*d ≤ f a := (le_div_iff₀ hp).mp (K.floor_le _)
    exact (lt_div_iff₀ hp).mpr (h₁.trans_lt (lt_add_of_pos_right _ (by norm_num)))
  have r : (f a + 1/2)/d < z+1 := by
    have h₂ : f a < (z+1)*d := (div_lt_iff₀ hp).mp (K.lt_floor_add_one _)
    have m := (hi a).add_one_le ((zi.add .one).mul hd) h₂
    exact (div_lt_iff₀ hp).mpr ((by karith : f a + 1/2 < f a + 1).trans_le m)
  obtain ⟨n, hn⟩ := zi
  refine hn.congr ?_
  have hm := g.models.reads_univ hx
  filter_upwards [hn.ev_lt hm l, hm.ev_lt (hn.add .one) r] with i l r
  rw [Int.floor_eq_iff.mpr ⟨l.le, r⟩]

theorem lifts_count {k : K} (hk : IntK k)
    {t z : A → K} (ht : Lifts t) (ti : ∀ a, IntK (t a))
    (hz : Lifts z) (zi : ∀ a, IntK (z a)) :
    Lifts (fun a => c.count k (z a) (t a)) := by
  have h : Lifts (fun a => lane k (t a)) :=
    lifts_div_floor (ht.add (.const _)) (fun _ => (ti _).add hk) three (by norm_num)
  have f := lifts_div_floor (h.mul ((LiftsOn.const c.N).add hz))
    (fun _ => (IntK.floor _).mul (c.int.add (zi _))) (two.mul c.int)
    (mul_pos (by norm_num) c.pos)
  exact ((LiftsOn.const 2).mul f).sub h

end

theorem count_int (k z t) : IntK (c.count k z t) :=
  (two.mul (.floor _)).sub (.floor _)

def Offset (k : K) := 0 ≤ k ∧ k < 3
theorem off0 : Offset 0 := ⟨le_rfl, by norm_num⟩
theorem off1 : Offset 1 := ⟨zero_le_one, by norm_num⟩
theorem off2 : Offset 2 := ⟨by norm_num, by norm_num⟩

variable {k z : K}

theorem bound (pz : Price (-u) z) : |z| ≤ c.N :=
  ((pz.high (show -(2*u) < -u by karith [c.hu])).abs_lt c.exact.low).le.trans_eq
    (abs_of_pos c.pos)

def rate (t : K) := t / (3 * c.N)

theorem balanced (hk : Offset k) (pz : Price (-u) z) (t : K) :
    |c.count k z t - c.rate t * z| ≤ 3 := by
  let s := lane k t
  let a := s * (c.N+z) / (2*c.N)
  have r : |s - t/3| ≤ 1 := by
    unfold s lane
    exact abs_le.mpr ⟨by karith [K.lt_floor_add_one ((t+k)/3), hk.1],
      by karith [K.floor_le ((t+k)/3), hk.2]⟩
  have e : |2*(a.floor - a)| ≤ 2 :=
    abs_le.mpr ⟨by karith [K.lt_floor_add_one a], by karith [K.floor_le a]⟩
  have m : |z/c.N| ≤ 1 := by
    rw [abs_div, abs_of_pos c.pos]
    exact (div_le_one c.pos).mpr (c.bound pz)
  have eq : c.count k z t - c.rate t * z =
      2*(a.floor - a) + (s - t/3)*(z/c.N) := by
    change 2*a.floor - s - (t / (3 * c.N)) * z = _
    kring [show a = s * (c.N+z) / (2*c.N) from rfl, c.pos.ne']
  have g : |(s - t/3)*(z/c.N)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul r m (abs_nonneg _) zero_le_one
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add e g).trans (by norm_num))

theorem nice (hk : Offset k) (pz : Price (-u) z) (t : c.Tick) :
    Nice u (c.count k z (c.num t)) := by
  have pr : Price 0 (c.rate (c.num t)) := by
    have hp : 0 < 3 * c.N := mul_pos (by norm_num) c.pos
    refine (Price.ofNat 2).of_le (div_nonneg (c.lo t) hp.le) ((div_le_iff₀ hp).mpr ?_)
    exact (c.hi t).le.trans_eq (by unfold D; kring)
  have e := (Price.ofNat 3).of_abs_le ((c.balanced hk pz (c.num t)).trans (le_abs_self _))
  have m := pr.mul pz
  rw [zero_add] at m
  have h := (e.mono (neg_nonpos.mpr c.hu.le)).add m
  rw [sub_add_cancel] at h
  exact ⟨c.count_int .., h⟩

theorem floor_eq {x y : K} (hi : IntK y) (hl : y ≤ x) (hr : x < y+1) :
    x.floor = y := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (hi.le_floor_iff.mpr hl)
  exact hr.not_ge ((hi.add_one_le (.floor _) h).trans x.floor_le)

theorem floor_self {x : K} (hi : IntK x) : x.floor = x :=
  floor_eq hi le_rfl (lt_add_one _)

theorem count_zero (hk : Offset k) (z : K) : c.count k z 0 = 0 := by
  have e : lane k 0 = 0 := floor_eq IntK.zero (by karith [hk.1]) (by karith [hk.2])
  rw [count, e, zero_mul, zero_div, floor_self .zero, mul_zero, sub_zero]

theorem count_finish (hk : Offset k) (zi : IntK z) :
    c.count k z c.D = 2*z := by
  have e : lane k c.D = 2*c.N := by
    unfold D
    exact floor_eq (two.mul c.int) (by karith [hk.1]) (by karith [hk.2])
  have hn := mul_ne_zero (by norm_num : (2:K) ≠ 0) c.pos.ne'
  rw [count, e, mul_div_cancel_left₀ _ hn, floor_self (c.int.add zi)]
  kring

theorem count_step (hk : Offset k) (zi : IntK z) (t : c.Tick) :
    c.count k z (c.num (c.next t)) =
    c.count k z (c.num t + 1) - c.wrap t * (2*z) := by
  rcases c.cases_next t with ⟨a, b⟩|⟨a, b, e⟩
  · rw [a, b, zero_mul, sub_zero]
  · rw [a, b, e, c.count_zero hk, c.count_finish hk zi, one_mul, sub_self]

/-! The increments: two zero, one signed unit. -/

def UnitStep (x : K) := x = 1 ∨ x = -1

def inc (k z t : K) := c.count k z (t+1) - c.count k z t

theorem floor_tick {x y : K} (hl : x ≤ y) (hr : y ≤ x+1) :
    y.floor = x.floor ∨ y.floor = x.floor + 1 := by
  have hx := IntK.floor x
  rcases (hx.le_floor_iff.mpr (x.floor_le.trans hl)).eq_or_lt with h|h
  · exact .inl h.symm
  · have a := (hx.add_one_le (.floor _) h).trans y.floor_le
    exact .inr (floor_eq (hx.add .one) a (by karith [hr, x.lt_floor_add_one]))

def hops (k t : K) := lane k (t+1) - lane k t

theorem hops_cases (k t : K) : hops k t = 0 ∨ hops k t = 1 := by
  unfold hops lane
  rcases floor_tick (show (t+k)/3 ≤ (t+1+k)/3 by karith) (by karith) with h|h
  · exact .inl (by rw [h, sub_self])
  · exact .inr (by karith [h])

theorem hops_sum (t : K) : hops 0 t + hops 1 t + hops 2 t = 1 := by
  have e₁ : lane 0 (t+1) = lane 1 t := by simp [lane]
  have e₂ : lane 1 (t+1) = lane 2 t := by
    unfold lane
    rw [show t+1+1 = t+2 by karith]
  have e₃ : lane 2 (t+1) = lane 0 t + 1 := by
    unfold lane; rw [add_zero]
    exact floor_eq ((IntK.floor _).add .one)
      (by karith [K.floor_le (t/3)]) (by karith [K.lt_floor_add_one (t/3)])
  unfold hops; karith [e₁, e₂, e₃]

theorem inc_zero (t) (h : hops k t = 0) : c.inc k z t = 0 := by
  unfold inc count
  rw [sub_eq_zero.mp h, sub_self]

theorem inc_unit (t) (h : hops k t = 1) (pz : Price (-u) z) :
    UnitStep (c.inc k z t) := by
  have hp : 0 < 2 * c.N := mul_pos (by norm_num) c.pos
  obtain ⟨l, r⟩ := abs_le.mp (c.bound pz)
  let d := (c.N+z)/(2*c.N)
  have d0 : 0 ≤ d := div_nonneg (by karith [l]) hp.le
  have d1 : d ≤ 1 := (div_le_one hp).mpr (by karith [r])
  unfold hops at h
  unfold inc count
  rw [mul_div_assoc, mul_div_assoc]
  change UnitStep (2*(lane k (t+1)*d).floor - lane k (t+1) -
    (2*(lane k t*d).floor - lane k t))
  rcases floor_tick (show lane k t*d ≤ lane k (t+1)*d by karith [h*d, d0])
      (by karith [h*d, d1]) with a|a
  · exact .inr (by karith [h, a])
  · exact .inl (by karith [h, a])

def OneHot (a b d : K) :=
  (UnitStep a ∧ b = 0 ∧ d = 0) ∨ (a = 0 ∧ UnitStep b ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ UnitStep d)

theorem inc_hot {x y : K} (px : Price (-u) x) (py : Price (-u) y) (pz : Price (-u) z)
    (t : K) : OneHot (c.inc 0 x t) (c.inc 1 y t) (c.inc 2 z t) := by
  have e := hops_sum t
  rcases hops_cases 0 t with a|a <;>
    rcases hops_cases 1 t with b|b
  · exact .inr (.inr ⟨c.inc_zero t a, c.inc_zero t b, c.inc_unit t (by karith [e, a, b]) pz⟩)
  · exact .inr (.inl ⟨c.inc_zero t a, c.inc_unit t b py, c.inc_zero t (by karith [e, a, b])⟩)
  · exact .inl ⟨c.inc_unit t a px, c.inc_zero t b, c.inc_zero t (by karith [e, a, b])⟩
  · rcases hops_cases 2 t with d|d <;> exfalso <;> karith [e, a, b, d]

theorem sign_eq {x : K} (h : UnitStep x) : sign (x = 1) = x ∧ x ≠ 0 := by
  rcases h with rfl|rfl <;> norm_num [sign]

theorem command {a b d : K} (h : OneHot a b d)
    {W : Type} (θ : W → K) (x y z : W) :
    a * θ x + b * θ y + d * θ z =
      sign (a+b+d=1) * θ (if a ≠ 0 then x else if b ≠ 0 then y else z) := by
  rcases h with ⟨ha, rfl, rfl⟩|⟨rfl, hb, rfl⟩|⟨rfl, rfl, hd⟩
  · obtain ⟨e, m⟩ := sign_eq ha; simp [e, m]
  · obtain ⟨e, m⟩ := sign_eq hb; simp [e, m]
  · simp [(sign_eq hd).1]

theorem lifts_eq {A R : Type} [Reps A R] {f : A → K} {b : K}
    (h : Lifts f) (i : ∀ a, IntK (f a)) (j : IntK b) :
    Lifts fun a => f a = b := by
  have z : Lifts (fun a => (⟨f a, i a⟩ : Zed)) :=
    Zed.lifts_val_iff.mp h
  exact (z.eq (.const ⟨b, j⟩)).congr fun _ _ => propext Zed.val_eq.symm

/-! ## Putting the dial together -/

variable (n : Net V G q u)

def ix (s : n.Row × c.Tick) := c.inc 0 (n.link s.1).α (c.num s.2)
def iy (s : n.Row × c.Tick) := c.inc 1 (n.link s.1).β (c.num s.2)
def iz (s : n.Row × c.Tick) := c.inc 2 (-(n.link s.1).γ) (c.num s.2)

def leg (s : n.Row × c.Tick) :=
  if c.ix n s ≠ 0 then (n.link s.1).x else
    if c.iy n s ≠ 0 then (n.link s.1).y else (n.link s.1).z

def plus (s : n.Row × c.Tick) :=
  c.ix n s + c.iy n s + c.iz n s = 1

theorem lifts_c {z : n.Row → K} (i : IntK k) (h : Lifts z) (g : ∀ j, IntK (z j)) :
    Lifts (fun s : n.Row × c.Tick => c.count k (z s.1) (c.num s.2)) :=
  c.lifts_count i (LiftsOn.id.snd.post c.lift_num) (fun _ => c.whole _)
    (LiftsOn.id.fst.post h) (fun _ => g _)

theorem lifts_i {z : n.Row → K} (i : IntK k) (h : Lifts z) (g : ∀ j, IntK (z j)) :
    Lifts (fun s : n.Row × c.Tick => c.inc k (z s.1) (c.num s.2)) :=
  (c.lifts_count i ((LiftsOn.id.snd.post c.lift_num).add (.const 1))
    (fun _ => (c.whole _).add .one) (LiftsOn.id.fst.post h) (fun _ => g _)).sub
    (c.lifts_c n i h g)

theorem inc_int (k z t) : IntK (c.inc k z t) :=
  (c.count_int ..).sub (c.count_int ..)

theorem lifts_command : Lifts (c.leg n) ∧ Lifts (c.plus n) := by
  have x : Lifts (c.ix n) := c.lifts_i n (k := 0) (z := fun j => (n.link j).α)
    .zero n.lift_α fun j => (n.sound j).intα
  have y : Lifts (c.iy n) := c.lifts_i n (k := 1) (z := fun j => (n.link j).β)
    .one n.lift_β fun j => (n.sound j).intβ
  have z : Lifts (c.iz n) := c.lifts_i n (k := 2) (z := fun j => -(n.link j).γ)
    two n.lift_γ.neg fun j => (n.sound j).intγ.neg
  have xi (s) : IntK (c.ix n s) := c.inc_int 0 (n.link s.1).α (c.num s.2)
  have yi (s) : IntK (c.iy n s) := c.inc_int 1 (n.link s.1).β (c.num s.2)
  have zi (s) : IntK (c.iz n s) := c.inc_int 2 (-(n.link s.1).γ) (c.num s.2)
  constructor
  · unfold leg
    exact (lifts_eq x xi .zero).not.if_then_else
      (LiftsOn.id.fst.post n.lift_x)
      ((lifts_eq y yi .zero).not.if_then_else
        (LiftsOn.id.fst.post n.lift_y) (LiftsOn.id.fst.post n.lift_z))
  · exact lifts_eq ((x.add y).add z) (fun s => ((xi s).add (yi s)).add (zi s)) .one

def dial : Dial n where
  Tick := .of c.Tick
  card := c.card
  next := c.next
  wrap := c.wrap
  lift_next := c.lift_next
  closure := c.closure
  jump := c.jump
  lift_jump := c.lift_jump
  cost_jump := c.cost_jump
  response := c.response
  cx s := c.count 0 (n.link s.1).α (c.num s.2)
  cy s := c.count 1 (n.link s.1).β (c.num s.2)
  cz s := c.count 2 (-(n.link s.1).γ) (c.num s.2)
  leg := c.leg n
  plus := c.plus n
  lift_x := c.lifts_c n (k := 0) (z := fun j => (n.link j).α)
    .zero n.lift_α (fun j => (n.sound j).intα)
  lift_y := c.lifts_c n (k := 1) (z := fun j => (n.link j).β)
    .one n.lift_β (fun j => (n.sound j).intβ)
  lift_z := c.lifts_c n (k := 2) (z := fun j => -(n.link j).γ)
    two n.lift_γ.neg (fun j => (n.sound j).intγ.neg)
  lift_leg := (c.lifts_command n).1
  lift_plus := (c.lifts_command n).2
  nice_x s := c.nice off0 (n.sound s.1).costα s.2
  nice_y s := c.nice off1 (n.sound s.1).costβ s.2
  nice_z s := c.nice off2 (n.sound s.1).costγ.neg s.2
  balanced s :=
    ⟨_, c.balanced off0 (n.sound s.1).costα _, c.balanced off1 (n.sound s.1).costβ _,
      c.balanced off2 (n.sound s.1).costγ.neg _⟩
  owner s := by
    unfold leg
    split
    · exact .inl rfl
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  step (j : n.Row) (t : c.Tick) θ := by
    have s := n.sound j
    have e : OneHot (c.ix n (j, t)) (c.iy n (j, t)) (c.iz n (j, t)) :=
      c.inc_hot s.costα s.costβ s.costγ.neg (c.num t)
    unfold leg plus
    rw [← command e]
    simp only [Link.combo, ix, iy, iz, inc, Link.eval]
    rw [c.count_step off0 s.intα t, c.count_step off1 s.intβ t,
      c.count_step off2 s.intγ.neg t]
    ring

end Clock

theorem dial (n : Net V G q u) (hu : 0 < u) : Nonempty (Dial n) :=
  let ⟨c⟩ := clock hu
  ⟨c.dial n⟩

end

/-!
# 3. Compilation into charge circuits

ADS “The integer relations between stations” (`demit`).
We finish the construction for `CircuitTheory`.

Starting from a net and a dial, we replace each link by a
balanced cyclic schedule of addition gates. We verify the
quantitative charge rules, duals, and axial-rotation rule.
Then we expand the gates into connectors in a bipartite circuit,
preserving these properties.
-/

open ZoomCalc Circuit

variable [Zoom]

/-- A board of addition gates (x+y=z). -/
structure Board (V : Tablet) (G : K) (q : V → K) (H p : ℝ) where
  Wire : Tablet
  Gate : Tablet
  x : Gate → Wire
  y : Gate → Wire
  z : Gate → Wire
  base : Wire
  port : V → Wire
  qty : Wire → K
  dual : Gate → Wire → K
  lift_x : Lifts x
  lift_y : Lifts y
  lift_z : Lifts z
  lift_port : Lifts port
  lift_qty : Lifts qty
  lift_dual : Lifts (Function.uncurry dual)
  base_qty : qty base = G
  ports (i) : qty (port i) = q i
  int (w) : IntK (qty w)
  near : Near qty G
  ratio (s) : K.real H * qty (y s) ≤ qty (x s)
  approx (s) : Approx p (qty (x s)) (qty (y s))
  lock (s) : qty (x s) + qty (y s) = qty (z s)
  left_inv (i s) : dual i (x s) + dual i (y s) - dual i (z s) = hit i s
  rotates (θ : Wire → K) : Lifts θ → (∀ s, θ (x s) + θ (y s) = θ (z s)) →
    ∀ i, θ (port i) = θ base / G * q i
  cost (s w) : Price (-p) (dual s w)
  wires : Price (-p) (tabCard Wire)
  gates : Price (-p) (tabCard Gate)

variable {u p H : ℝ} {V : Tablet} {G : K} {q : V → K}

/-! ## Arithmetic for gate ratios

We check the height condition by reducing both charges to
a common model charge. -/

namespace Nice
variable {a b : K} {v : ℝ}

theorem nat (m : ℕ) : Nice 0 m := ⟨.natCast _, by rw [neg_zero]; exact .natCast _⟩

theorem mono (h : Nice u a) (e : u ≤ v) : Nice v a :=
  ⟨h.int, h.price.mono (neg_le_neg e)⟩

theorem add (h : Nice u a) (g : Nice u b) : Nice u (a+b) :=
  ⟨h.int.add g.int, h.price.add g.price⟩

theorem mul (h : Nice u a) (g : Nice v b) : Nice (u+v) (a*b) :=
  ⟨h.int.mul g.int, by rw [neg_add]; exact h.price.mul g.price⟩

end Nice

def Reduced (γ X : K) (u : ℝ) (x : K) :=
  ∃ a, Nice u a ∧ Price (-u) (γ*x - a*X)

namespace Reduced
variable {γ X x y : K}

theorem add (h : Reduced γ X u x) (g : Reduced γ X u y) :
    Reduced γ X u (x+y) := by
  obtain ⟨a, na, ea⟩ := h
  obtain ⟨b, nb, eb⟩ := g
  refine ⟨_, na.add nb, ?_⟩
  rw [show γ*(x+y)-(a+b)*X = (γ*x-a*X)+(γ*y-b*X) by kring]
  exact ea.add eb

theorem scale (h : Reduced γ X u x) (g : Nice u y) :
    Reduced γ X (u+u) (y*x) := by
  obtain ⟨a, na, ea⟩ := h
  refine ⟨_, g.mul na, ?_⟩
  rw [show γ*(y*x)-y*a*X = y*(γ*x-a*X) by kring, neg_add]
  exact g.price.mul ea

theorem approx (h : Reduced γ X (u+u) x) (g : Reduced γ X u y)
    (hγ : Low 0 γ) (lo : Low (-p) y) (hu : 0 < u) (hp : 4*u ≤ p) :
    Approx p x y := by
  obtain ⟨b, nb, eb⟩ := h
  obtain ⟨a, na, ea⟩ := g
  refine ⟨a, b, na.int, nb.int, ?_, na.price.mono (by karith [hu, hp]),
    nb.price.mono (by karith [hu, hp]), ?_⟩
  · rintro rfl
    rw [zero_mul, sub_zero] at ea
    have e := ea.le (hγ.mul lo)
    karith [e, hp, hu]
  · rw [show a*x-b*y = (a*(γ*x-b*X)-(γ*y-a*X)*b) / γ by kring [hγ.ne_zero]]
    exact (((na.price.mul eb).sub (ea.mul nb.price)).div hγ).mono (by karith [hu, hp])

end Reduced

theorem reductions {W : Type} {qty : W → K} {e : Link W} (s : e.Sound u qty) :
    Reduced e.γ (qty e.x) u (qty e.x) ∧
    Reduced e.γ (qty e.x) u (qty e.y) ∧
    Reduced e.γ (qty e.x) u (qty e.z) := by
  have n : Nice u e.γ := ⟨s.intγ, s.costγ⟩
  refine ⟨⟨_, n, by rw [sub_self]; exact .zero⟩, ⟨_, n, ?_⟩,
    ⟨e.α+e.β, ⟨s.intα.add s.intβ, s.costα.add s.costβ⟩, ?_⟩⟩
  · rw [s.pair, mul_add, mul_one, add_sub_cancel_left]
    exact s.costγ
  · have t := s.lock
    rw [Link.eval, s.pair] at t
    rw [show e.γ * qty e.z - (e.α + e.β) * qty e.x = e.β by kring [t]]
    exact s.costβ

/-! ## Compiling rows

One cycle per row; one additional wire at each tick,
the accumulator. Each tick gives a gate
`accumulator_before + leg = accumulator_after`, or with
before and after interchanged for a negative step.
-/

namespace Dial
variable {n : Net V G q u} (d : Dial n)

abbrev Gate := n.Row × d.Tick
abbrev Wire := n.Wire ⊕ d.Gate

def after (s : d.Gate) : d.Gate := (s.1, d.next s.2)

open Classical in
def small (s : d.Gate) : d.Gate := if d.plus s then s else d.after s
open Classical in
def large (s : d.Gate) : d.Gate := if d.plus s then d.after s else s

def x (s : d.Gate) : d.Wire := .inr (d.small s)
def y (s : d.Gate) : d.Wire := .inl (d.leg s)
def z (s : d.Gate) : d.Wire := .inr (d.large s)

theorem row_small (s) : (d.small s).1 = s.1 := by unfold small; split <;> rfl

theorem lift_after : Lifts d.after :=
  LiftsOn.id.fst.pair (LiftsOn.id.snd.post d.lift_next)

open Classical in
theorem lift_gate_x : Lifts d.x :=
  (d.lift_plus.if_then_else LiftsOn.id d.lift_after).inr

open Classical in
theorem lift_gate_z : Lifts d.z :=
  (d.lift_plus.if_then_else d.lift_after LiftsOn.id).inr

def walk (θ : n.Wire → K) (s : d.Gate) :=
  (n.link s.1).combo (d.cx s) (d.cy s) (d.cz s) θ

theorem step_walk (θ) (s) :
    d.walk θ (d.after s) - d.walk θ s =
      sign (d.plus s) * θ (d.leg s) - d.wrap s.2 * (2 * (n.link s.1).eval θ) :=
  d.step s.1 s.2 θ

theorem lift_walk {A R : Type} [Reps A R] {s : A → d.Gate} (h : Lifts s)
    (θ : A → n.Wire → K)
    (g : ∀ w : A → n.Wire, Lifts w → Lifts (fun a => θ a (w a))) :
    Lifts (fun a => d.walk (θ a) (s a)) :=
  (((h.post d.lift_x).mul (g _ (h.fst.post n.lift_x))).add
    ((h.post d.lift_y).mul (g _ (h.fst.post n.lift_y)))).add
    ((h.post d.lift_z).mul (g _ (h.fst.post n.lift_z)))

theorem gate_iff (θ : d.Wire → K) (s r) :
    θ (d.x s) + θ (d.y s) - θ (d.z s) = r ↔
    θ (.inr (d.after s)) - θ (.inr s) =
      sign (d.plus s) * θ (.inl (d.leg s)) - sign (d.plus s) * r := by
  by_cases h : d.plus s <;>
    simp only [x, y, z, small, large, sign, h, ↓reduceIte] <;>
    constructor <;> intro e <;> karith [e]

/-- Homogeneous equations. Cyclic closure recovers the
constraint at each original link. -/
theorem rotates (θ : d.Wire → K) (h : Lifts θ)
    (e : ∀ s, θ (d.x s) + θ (d.y s) = θ (d.z s)) :
    ∀ i, θ (.inl (n.port i)) = θ (.inl n.base) / G * q i := by
  let ψ (w) := θ (.inl w)
  refine n.rotates ψ ?_
  intro j
  let f (t) := θ (.inr (j, t)) - d.walk ψ (j, t)
  have hl : Lifts f := by
    have a : Lifts (fun t : d.Tick => (j, t)) := (LiftsOn.const _).pair .id
    exact (a.inr.post h).sub (d.lift_walk a (fun _ => ψ) (fun _ l => l.inl.post h))
  suffices 2 * (n.link j).eval ψ = 0 by karith [this]
  apply d.closure f _ hl
  intro t
  have a := (d.gate_iff θ (j, t) 0).mp (sub_eq_zero.mpr (e _))
  change _ = _ * ψ (d.leg (j, t)) - _ at a
  have b := d.step_walk ψ (j, t)
  simp only [after] at a b
  unfold f
  karith [a, b]

/-! ### Duals

To hit a gate, adjust the net wires so twice the corresponding
link evaluates to the gate sign. Then follow the dial with one
impulse. -/

def send (i : d.Gate) (w) := (sign (d.plus i) / 2) * n.dual i.1 w

def recoil (i s : d.Gate) :=
  d.walk (d.send i) s - sign (d.plus i) * hit i.1 s.1 * d.jump (i.2, s.2)

def dual (i : d.Gate) : d.Wire → K :=
  Sum.elim (d.send i) (d.recoil i)

theorem send_eval (i j) :
    2 * (n.link j).eval (d.send i) = sign (d.plus i) * hit i.1 j := by
  unfold send
  rw [Link.eval_scale, n.left_inv]
  karith

theorem signed_hit (i s : d.Gate) :
    sign (d.plus s) * hit i s = sign (d.plus i) * hit i.1 s.1 * hit i.2 s.2 := by
  by_cases h : i = s
  · subst s; simp [hit]
  by_cases e : i.1 = s.1
  · have m : i.2 ≠ s.2 := fun g => h (Prod.ext e g)
    simp [hit, h, m]
  · simp [hit, h, e]

theorem left_inv (i s) :
    d.dual i (d.x s) + d.dual i (d.y s) - d.dual i (d.z s) = hit i s := by
  rw [gate_iff, signed_hit]
  change d.recoil i (d.after s) - d.recoil i s = _ * d.send i (d.leg s) - _
  have h := d.step_walk (d.send i) s
  rw [d.send_eval] at h
  unfold recoil
  simp only [after] at h ⊢
  karith [h, d.response i.2 s.2 * (sign (d.plus i) * hit i.1 s.1)]

theorem lift_sign : Lifts (fun i => sign (d.plus i)) := d.lift_plus.standard _

theorem lift_send : Lifts (Function.uncurry d.send) := by
  have i : Lifts (fun p : d.Gate × n.Wire => p.1) := LiftsOn.id.fst
  exact ((i.post d.lift_sign).div (.const 2) (fun _ _ => by norm_num)).mul
    ((i.fst.pair LiftsOn.id.snd).post n.lift_dual)

theorem lift_dual : Lifts (Function.uncurry d.dual) := by
  refine lifts_cases d.lift_send ?_
  have i : Lifts (fun p : d.Gate × d.Gate => p.1) := LiftsOn.id.fst
  have s : Lifts (fun p : d.Gate × d.Gate => p.2) := LiftsOn.id.snd
  have a := d.lift_walk s (fun p => d.send p.1)
    (fun _ h => (i.pair h).post d.lift_send)
  exact a.sub (((i.post d.lift_sign).mul (lifts_hit i.fst s.fst)).mul
    ((i.snd.pair s.snd).post d.lift_jump))

theorem price_sign (b : Prop) : Price 0 (sign b) := by
  unfold sign
  split
  · exact .one
  · exact Price.one.neg

theorem cost (hu : 0 < u) (hp : 4*u ≤ p) (i w) :
    Price (-p) (d.dual i w) := by
  have t : Low 0 (2:K) := low_int (by simpa using IntK.natCast 2) (by norm_num)
  have ps (w) : Price (-u) (d.send i w) :=
    (((price_sign _).div t).mul (n.cost _ _)).mono (by karith)
  rcases w with w|s
  · exact (ps w).mono (by karith [hp, hu])
  · have a : Price (-u + -u) (d.walk (d.send i) s) :=
      (((d.nice_x s).price.mul (ps _)).add ((d.nice_y s).price.mul (ps _))).add
        ((d.nice_z s).price.mul (ps _))
    exact (a.mono (by karith [hp, hu])).sub
      ((((price_sign _).mul (price_hit _ _)).mul (d.cost_jump _)).mono (by karith [hp, hu]))

/-! ### Charges

Accumulator = signed walk plus an initial reserve,
a standard integer multiple of the link's first charge. -/

def store (m : ℕ) (s : d.Gate) :=
  d.walk n.qty s + m * n.qty (n.link s.1).x

def qty (m : ℕ) : d.Wire → K := Sum.elim n.qty (d.store m)

theorem lift_qty (m) : Lifts (d.qty m) := by
  have h : Lifts (d.walk n.qty) :=
    d.lift_walk LiftsOn.id (fun _ => n.qty) (fun _ h => h.post n.lift_qty)
  exact lifts_sum_elim n.lift_qty
    (h.add ((LiftsOn.const _).mul ((LiftsOn.id.fst.post n.lift_x).post n.lift_qty)))

theorem int (m w) : IntK (d.qty m w) := by
  rcases w with w|s
  · exact n.int w
  · exact ((((d.nice_x s).int.mul (n.int _)).add
      ((d.nice_y s).int.mul (n.int _))).add ((d.nice_z s).int.mul (n.int _))).add
      ((IntK.natCast m).mul (n.int _))

theorem lock (m s) :
    d.qty m (d.x s) + d.qty m (d.y s) = d.qty m (d.z s) := by
  rw [← sub_eq_zero, gate_iff, mul_zero, sub_zero]
  change d.store m (d.after s) - d.store m s = _ * n.qty (d.leg s)
  unfold store
  rw [show (d.after s).1 = s.1 from rfl, add_sub_add_right_eq_sub, d.step_walk,
    (n.sound _).lock, mul_zero, mul_zero, sub_zero]

theorem reduced_store (hu : 0 < u) (m s) :
    Reduced (n.link s.1).γ (n.qty (n.link s.1).x) (u+u) (d.store m s) := by
  obtain ⟨hx, hy, hz⟩ := reductions (n.sound s.1)
  exact (((hx.scale (d.nice_x s)).add (hy.scale (d.nice_y s))).add
    (hz.scale (d.nice_z s))).add (hx.scale ((Nice.nat m).mono hu.le))

theorem qty_low (hG : 0 < G) (hl : Low (-p) G) (w : n.Wire) :
    Low (-p) (n.qty w) := by
  obtain ⟨M, _, h⟩ := n.near
  intro bad
  have g := (Price.real M).mul_high bad
  rw [zero_add] at g
  have t := (g.abs_lt hl).trans_eq (abs_of_pos hG)
  exact t.not_ge ((h w).1.trans (le_abs_self _))

theorem approx (hu : 0 < u) (hp : 4*u ≤ p) (hG : 0 < G) (hl : Low (-p) G)
    (m s) : Approx p (d.qty m (d.x s)) (d.qty m (d.y s)) := by
  have f := d.reduced_store hu m (d.small s)
  rw [d.row_small] at f
  have sound := n.sound s.1
  refine f.approx ?_ (low_int sound.intγ sound.live) (qty_low hG hl (d.leg s)) hu hp
  obtain ⟨hx, hy, hz⟩ := reductions sound
  change Reduced _ _ _ (n.qty (d.leg s))
  rcases d.owner s with e|e|e <;> rw [e] <;> assumption

theorem walk_bound {B : K}
    (h : ∀ w, 0 ≤ n.qty w ∧ n.qty w ≤ B) (s) :
    |d.walk n.qty s| ≤ 9 * B := by
  obtain ⟨r, hx, hy, hz⟩ := d.balanced s
  let e := n.link s.1
  have aux (a : K) (ha : |a| ≤ 3) (w) : |a * n.qty w| ≤ 3*B := by
    rw [abs_mul, abs_of_nonneg (h w).1]
    exact mul_le_mul ha (h w).2 (h w).1 (by norm_num)
  have eq : d.walk n.qty s =
      (d.cx s-r*e.α)*n.qty e.x + (d.cy s-r*e.β)*n.qty e.y +
      (d.cz s-r * -e.γ)*n.qty e.z := by
    have t := (n.sound s.1).lock
    unfold Link.eval at t
    unfold walk Link.combo
    dsimp only [e]
    karith [t*r]
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (aux _ hx _) (aux _ hy _)))
    (aux _ hz _)).trans (by karith))

theorem reserve (hG : 0 < G) (H : ℝ) :
    ∃ m, Near (d.qty m) G ∧
      ∀ s, K.real H * d.qty m (d.y s) ≤ d.qty m (d.x s) := by
  obtain ⟨M, hM, h⟩ := n.near
  let P := max 0 H
  obtain ⟨m, hm⟩ := exists_nat_gt ((9*M + 1 + P*M)*M)
  have mn : 0 ≤ (m : K) := Nat.cast_nonneg m
  have mp : 0 < K.real M := by simpa using K.real_strictMono hM
  have pp : 0 ≤ K.real P := by simpa using K.real_strictMono.monotone (le_max_left (0:ℝ) H)
  have hmg : 0 ≤ K.real P * K.real M := mul_nonneg pp mp.le
  have high : (9*K.real M + 1 + K.real P*K.real M)*K.real M ≤ m := by
    simpa only [map_add, map_mul, map_one, map_ofNat, map_natCast] using
      K.real_strictMono.monotone hm.le
  have nn (w) := (pos_of_mul_pos_right (hG.trans_le (h w).1) mp.le).le
  have a (s) := abs_le.mp (d.walk_bound (fun w => ⟨nn w, (h w).2⟩) s)
  have low (s) : G + K.real P * (K.real M * G) ≤ d.store m s := by
    have b := (mul_le_mul_of_nonneg_left (h (n.link s.1).x).1
      (show 0 ≤ 9*K.real M + 1 + K.real P*K.real M by karith [mp, hmg]))
    unfold store
    karith [(a s).1, b, mul_le_mul_of_nonneg_right high (nn (n.link s.1).x)]

  refine ⟨m, near_sum hG n.near ?_, ?_⟩
  · change Near (d.store m) G
    refine ⟨(9+m)*M+1, by positivity, ?_⟩
    intro s
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one]
    constructor
    · have lo : G ≤ d.store m s := by
        karith [low s, mul_nonneg hmg hG.le]
      exact lo.trans (le_mul_of_one_le_left (hG.le.trans lo)
        (by karith [mp, mul_nonneg mn mp.le]))
    · unfold store
      karith [(a s).2, hG, mul_le_mul_of_nonneg_left (h (n.link s.1).x).2 mn]
  · intro s
    have e : K.real H ≤ K.real P := K.real_strictMono.monotone (le_max_right _ _)
    exact (mul_le_mul e (h (d.leg s)).2 (nn _) pp).trans
      ((le_add_of_nonneg_left hG.le).trans (low (d.small s)))

include d in
theorem board (hG : 0 < G) (hl : Low (-p) G) (hu : 0 < u) (hp : 4*u ≤ p) :
    Nonempty (Board V G q H p) := by
  obtain ⟨m, near, ratio⟩ := d.reserve hG H
  have gates : Price (-p) (tabCard d.Gate) := by
    unfold Gate
    rw [tabCard_prod]
    exact (n.rows.mul d.card).mono (by karith [hp, hu])
  exact ⟨{
    Wire := .of d.Wire
    Gate := .of d.Gate
    x := d.x
    y := d.y
    z := d.z
    base := .inl n.base
    port i := .inl (n.port i)
    qty := d.qty m
    dual := d.dual
    lift_x := d.lift_gate_x
    lift_y := d.lift_leg.inl
    lift_z := d.lift_gate_z
    lift_port := n.lift_port.inl
    lift_qty := d.lift_qty m
    lift_dual := d.lift_dual
    base_qty := n.base_qty
    ports := n.ports
    int := d.int m
    near := near
    ratio := ratio
    approx := d.approx hu hp hG hl m
    lock := d.lock m
    left_inv := d.left_inv
    rotates := d.rotates
    cost := d.cost hu hp
    wires := by
      change Price _ (tabCard (n.Wire ⊕ d.Gate))
      rw [tabCard_sum]
      exact (n.wires.mono (by karith [hp, hu])).add gates
    gates := gates
  }⟩

end Dial

/-! ## Stations and connectors

Expand each gate to a station whose inputs are the two addends,
and use three connectors to its two inputs and their union.
Each wire gets a station too, with a dummy block. -/

namespace Board
variable (b : Board V G q H p)

abbrev Station := b.Wire ⊕ b.Gate
abbrev Block := b.Station × Fin 2
abbrev Connector := b.Gate × Fin 3

def pin (i : b.Connector) : b.Wire :=
  if i.2 = 0 then b.x i.1 else if i.2 = 1 then b.y i.1 else b.z i.1

/-- Expand wire values to station blocks, with gate inputs
adjusted for the desired connection errors. -/
def expand (m : ℕ) (θ : b.Wire → K) (err : b.Connector → K)
    (t : b.Block) : K :=
  if t.2 = 0 then
    Sum.elim (fun w => m * θ w) (fun s => θ (b.x s) - err (s, 0)) t.1
  else
    Sum.elim θ (fun s => θ (b.y s) - err (s, 1)) t.1

def send (i : b.Connector) (w : b.Wire) :=
  sign (i.2 ≠ 2) * b.dual i.1 w

def circuit (m : ℕ) : Circuit V (.of b.Station) where
  Connector := .of b.Connector
  color := Sum.elim (fun _ => false) (fun _ => true)
  wire i := .inl (Sum.elim b.port b.pin i)
  dst i := (.inr i.1, i.2)
  qty := b.expand m b.qty (fun _ => 0)
  dual i := b.expand m (b.send i) (hit i)
  base := .inl b.base

omit [Zoom] in theorem three (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega

variable (m : ℕ)

theorem gap0 (θ s) :
    (b.circuit m).gap θ (s, 0) = θ (.inl (b.x s), 1) - θ (.inr s, 0) := rfl

theorem gap1 (θ s) :
    (b.circuit m).gap θ (s, 1) = θ (.inl (b.y s), 1) - θ (.inr s, 1) := rfl

theorem gap2 (θ s) :
    (b.circuit m).gap θ (s, 2) = θ (.inl (b.z s), 1) - (θ (.inr s, 0) + θ (.inr s, 1)) := rfl

theorem gap (θ : b.Wire → K) (err : b.Connector → K)
    (h : ∀ s, θ (b.x s) + θ (b.y s) - θ (b.z s) =
      err (s, 0) + err (s, 1) - err (s, 2))
    (i : b.Connector) :
    (b.circuit m).gap (b.expand m θ err) i = err i := by
  obtain ⟨s, k⟩ := i
  rcases three k with rfl|rfl|rfl
  · rw [gap0]; exact sub_sub_cancel (θ (b.x s)) (err (s, 0))
  · rw [gap1]; exact sub_sub_cancel (θ (b.y s)) (err (s, 1))
  · rw [gap2]
    change θ (b.z s) - ((θ (b.x s) - err (s, 0)) + (θ (b.y s) - err (s, 1))) = _
    karith [h s]

theorem locked (i) :
    (b.circuit m).gap (b.circuit m).qty i = 0 :=
  b.gap m b.qty (fun _ => 0) (fun s => by rw [b.lock, sub_self, add_zero, sub_self]) i

theorem dual_gap (i j : b.Connector) :
    (b.circuit m).gap ((b.circuit m).dual i) j = hit i j := by
  refine b.gap m (b.send i) (hit i) ?_ j
  intro s
  unfold send
  rw [← mul_add, ← mul_sub, b.left_inv]
  obtain ⟨t, k⟩ := i
  by_cases h : t = s
  · subst t
    rcases three k with rfl|rfl|rfl <;> simp [hit, sign]
  · simp [hit, h]

theorem axial (θ) (l : Lifts θ) (h : ∀ i, (b.circuit m).gap θ i = 0) :
    ∀ i, θ ((b.circuit m).wire (.inl i), 1) =
      θ ((b.circuit m).base, 1) / G * q i := by
  refine b.rotates (fun w => θ (.inl w, 1)) ((LiftsOn.id.inl.pair (.const _)).post l) ?_
  intro s
  have x := h (s, 0)
  have y := h (s, 1)
  have z := h (s, 2)
  rw [gap0, sub_eq_zero] at x
  rw [gap1, sub_eq_zero] at y
  rw [gap2, sub_eq_zero] at z
  rw [x, y, z]

theorem lift_pin : Lifts b.pin := by
  have s : Lifts (fun i : b.Connector => i.1) := LiftsOn.id.fst
  have k : Lifts (fun i : b.Connector => i.2) := LiftsOn.id.snd
  exact (k.eq (.const 0)).if_then_else (s.post b.lift_x)
    ((k.eq (.const 1)).if_then_else (s.post b.lift_y) (s.post b.lift_z))

theorem lift_expand {A R : Type} [Reps A R]
    (θ : A → b.Wire → K) (err : A → b.Connector → K)
    (l : Lifts (Function.uncurry θ)) (h : Lifts (Function.uncurry err))
    (t : A → b.Block) (g : Lifts t) :
    Lifts (fun a => b.expand m (θ a) (err a) (t a)) := by
  unfold expand
  have p : Lifts (fun a => (a, (t a).1)) := LiftsOn.id.pair g.fst
  have a : Lifts (fun s : A × b.Gate => s.1) := LiftsOn.id.fst
  have s : Lifts (fun s : A × b.Gate => s.2) := LiftsOn.id.snd
  have e (k : Fin 3) : Lifts (fun t : A × b.Gate => err t.1 (t.2, k)) :=
    (a.pair (s.pair (.const k))).post h
  apply (g.snd.eq (.const 0)).if_then_else
  · have f : Lifts (fun t : A × b.Station =>
        Sum.elim (fun w => m * θ t.1 w) (fun j => θ t.1 (b.x j) - err t.1 (j, 0)) t.2) :=
      lifts_cases ((LiftsOn.const _).mul l) (((a.pair (s.post b.lift_x)).post l).sub (e 0))
    exact p.post f
  · have f : Lifts (fun t : A × b.Station =>
        Sum.elim (θ t.1) (fun j => θ t.1 (b.y j) - err t.1 (j, 1)) t.2) :=
      lifts_cases l (((a.pair (s.post b.lift_y)).post l).sub (e 1))
    exact p.post f

theorem qty_lift : Lifts (b.circuit m).qty :=
  b.lift_expand m (fun _ => b.qty) (fun _ _ => 0)
    (LiftsOn.id.snd.post b.lift_qty) (.const _) (fun a => a) .id

theorem dual_lift : Lifts (Function.uncurry (b.circuit m).dual) := by
  refine b.lift_expand m (fun p : b.Connector × b.Block => b.send p.1)
    (fun p => hit p.1) ?_ (lifts_hit LiftsOn.id.fst.fst LiftsOn.id.snd) _ LiftsOn.id.snd
  have a : Lifts (fun p : (b.Connector × b.Block) × b.Wire => p.1.1) := LiftsOn.id.fst.fst
  exact (a.snd.standard (fun k => sign (k ≠ 2))).mul
    ((a.fst.pair LiftsOn.id.snd).post b.lift_dual)

theorem cost_dual (hp : 0 < p) (i : b.Connector) (t : b.Block) :
    Price (-p) ((b.circuit m).dual i t) := by
  have a (w) : Price (-p) (b.send i w) :=
    ((Dial.price_sign _).mul (b.cost _ _)).mono (by simp)
  have e (j) : Price (-p) (hit i j) := (price_hit i j).mono (neg_nonpos.mpr hp.le)
  change Price (-p) (b.expand m (b.send i) (hit i) t)
  rcases t with ⟨w|s, k⟩ <;> unfold expand <;> split
  · exact ((Price.natCast m).mul (a w)).mono (by simp)
  · exact a w
  · exact (a (b.x s)).sub (e (s, 0))
  · exact (a (b.y s)).sub (e (s, 1))

theorem gate₀ (s) : (b.circuit m).qty (.inr s, 0) = b.qty (b.x s) :=
  sub_zero (b.qty (b.x s))
theorem gate₁ (s) : (b.circuit m).qty (.inr s, 1) = b.qty (b.y s) :=
  sub_zero (b.qty (b.y s))

theorem cases_qty (t : b.Block) :
    ∃ w, (b.circuit m).qty t = b.qty w ∨ (b.circuit m).qty t = m * b.qty w := by
  rcases t with ⟨w|s, k⟩ <;> rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ⟨w, .inr rfl⟩
  · exact ⟨w, .inl rfl⟩
  · exact ⟨_, .inl (b.gate₀ m s)⟩
  · exact ⟨_, .inl (b.gate₁ m s)⟩

theorem nonneg (hG : 0 < G) (w) : 0 ≤ b.qty w := by
  obtain ⟨M, hM, r⟩ := b.near
  have p : 0 < K.real M := by simpa using K.real_strictMono hM
  exact (pos_of_mul_pos_right (hG.trans_le (r w).1) p.le).le

theorem circuit_near (hG : 0 < G) (hm : (1:ℝ) ≤ m) :
    Near (b.circuit m).qty G := by
  obtain ⟨M, hM, r⟩ := b.near
  refine ⟨m*M, mul_pos (lt_of_lt_of_le one_pos hm) hM, ?_⟩
  intro t
  obtain ⟨w, e⟩ := b.cases_qty m t
  have a : (1:K) ≤ m := by simpa using K.real_strictMono.monotone hm
  have d := le_mul_of_one_le_left (b.nonneg hG w) a
  have x : b.qty w ≤ (b.circuit m).qty t ∧ (b.circuit m).qty t ≤ m * b.qty w := by
    rcases e with e|e <;> rw [e]
    · exact ⟨le_rfl, d⟩
    · exact ⟨d, le_rfl⟩
  have p : 0 < K.real M := by simpa using K.real_strictMono hM
  rw [map_mul, map_natCast]
  have m' := le_mul_of_one_le_left p.le a
  exact ⟨(r w).1.trans (mul_le_mul m' x.1 (b.nonneg hG w) (p.le.trans m')),
    x.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (r w).2 (Nat.cast_nonneg m))⟩

theorem ok (hG : 0 < G) (hp : 0 < p) (hm : max 1 H ≤ m) :
    (b.circuit m).Ok G q H p where
  lift_color := lifts_sum_elim (.const _) (.const _)
  lift_wire := (lifts_sum_elim b.lift_port b.lift_pin).inl
  lift_dst := LiftsOn.id.fst.inr.pair LiftsOn.id.snd
  lift_qty := b.qty_lift m
  lift_dual := b.dual_lift m
  bip _ := rfl
  bip' _ := rfl
  base := b.base_qty
  charges t := by
    obtain ⟨w, e|e⟩ := b.cases_qty m t <;> rw [e]
    · exact b.int w
    · exact (IntK.natCast m).mul (b.int w)
  near := b.circuit_near m hG ((le_max_left ..).trans hm)
  axial := b.ports
  ratios := by
    rintro (w|s)
    · have lt := K.real_strictMono.monotone ((le_max_right ..).trans hm)
      rw [map_natCast] at lt
      exact mul_le_mul_of_nonneg_right lt (b.nonneg hG w)
    · rw [gate₀, gate₁]
      exact b.ratio s
  approx := by
    rintro (w|s)
    · change Approx p (m * b.qty w) (b.qty w)
      have le := neg_nonpos.mpr hp.le
      refine ⟨1, m, .one, .natCast m, one_ne_zero, Price.one.mono le,
        (Price.natCast m).mono le, ?_⟩
      rw [one_mul, sub_self]
      exact .zero
    · rw [gate₀, gate₁]
      exact b.approx s
  locked := b.locked m
  left_inv := b.dual_gap m
  rotates := b.axial m
  price_dual := b.cost_dual m hp
  stations := by
    change Price _ (tabCard (b.Wire ⊕ b.Gate))
    rw [tabCard_sum]
    exact b.wires.add b.gates
  connections := by
    change Price _ (tabCard (b.Gate × Fin 3))
    rw [tabCard_prod]
    exact (b.gates.mul cheap_card).mono (by simp)

end Board

omit [Zoom] in
public theorem circuitTheory : CircuitTheory := by
  constructor
  intro _ V G p hp hl hG hi q hn hq hqi a b ha hb hApprox hCard H
  have hu : 0 < p/1000 := by positivity
  obtain ⟨n⟩ := net hu hG hi (hl.mono (by karith [hp])) hn hq hqi a b ha hb hApprox hCard
  obtain ⟨d⟩ := dial n hu
  obtain ⟨board⟩ := d.board (H := H) hG hl hu (by karith [hp])
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 H)
  exact ⟨_, board.circuit m, board.ok m hG hp hm.le⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.CCP.circuitTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.CCP
