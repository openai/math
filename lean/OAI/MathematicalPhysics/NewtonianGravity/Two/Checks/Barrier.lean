module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Pack
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
## Packed polynomial inequalities on [0,1)

A tiny calculator for proving inequalities on the unit interval.

With `x` in `[0,1)`, we have `x = t/(1+t)` for some `t ≥ 0`. Build
expressions using `x`, `1-x`, nonnegative dyadics, addition and
multiplication, tracking them in the form

```
p(t) / (2^s * (1+t)^d)
```

for polynomials with **natural** coefficients. Compare expressions
by bringing to a common denominator and comparing the coefficients
(Bernstein basis idea).

We do polynomial arithmetic/checks on packed coefficients via
Kronecker substitution. Instead of `p` we track

* `p(1)`, an upper bound on any coefficient;
* `p(B)` for base `B` large enough so the coefficients can be
  read off as digits.

`Mem t a y` roughly means that at `t`, the data `a` represents `y`.
Base size is only checked when doing comparisons.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Kron

open Polynomial Pack

def width : ℕ := 192
def half : ℕ := base (width - 1)
def B : ℕ := base width

structure Val where
  s : ℕ
  d : ℕ
  mass : ℕ
  code : ℕ

def dyad (s n : ℕ) : Val := ⟨s, 0, n, n⟩
instance (n : ℕ) : OfNat Val n := ⟨dyad 0 n⟩

def coord : Val := ⟨0, 1, 1, B⟩
def other : Val := ⟨0, 1, 1, 1⟩

instance : Mul Val :=
  ⟨fun a b => ⟨a.s + b.s, a.d + b.d, a.mass * b.mass, a.code * b.code⟩⟩

def unit (s d : ℕ) : Val := ⟨s, d, 2 ^ s * 2 ^ d, 2 ^ s * (1 + B) ^ d⟩

/-- Raise left denominator to the componentwise maximum. -/
def align (a b : Val) := a * unit (b.s - a.s) (b.d - a.d)

def plus (a b : Val) : Val := ⟨a.s, a.d, a.mass + b.mass, a.code + b.code⟩

instance : Add Val := ⟨fun a b => plus (align a b) (align b a)⟩

/-- Sufficient condition for digitwise ≤: can add a difference
with small digits, so there's no carry. -/
def cmp (a b : Val) : Bool :=
  let diff := b.code - a.code
  let keep := rep width 64 (half - 1)
  Nat.ble (a.mass + 1) half && Nat.ble (b.mass + 1) B &&
    Nat.ble a.code b.code && Nat.beq (diff &&& keep) diff

def le (a b : Val) : Bool := cmp (align a b) (align b a)

noncomputable def den (t : ℝ) (a : Val) := 2 ^ a.s * (1 + t) ^ a.d

/-- Representation under substitution `x = t/(1 + t)`. -/
def Mem (t : ℝ) (a : Val) (y : ℝ) : Prop :=
  ∃ p : ℕ[X], p.eval 1 = a.mass ∧ p.eval B = a.code ∧
    p.eval₂ (Nat.castRingHom ℝ) t = y * den t a

variable {t : ℝ} {a b : Val} {y z : ℝ}

theorem dyad_mem (s n : ℕ) : Mem t (dyad s n) (n / (2 : ℝ) ^ s) := by
  refine ⟨C n, eval_C, eval_C, ?_⟩
  rw [eval₂_C, den, dyad]
  dsimp
  rw [pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

theorem nat_mem (n : ℕ) : Mem t (dyad 0 n) n := by
  simpa only [pow_zero, div_one] using dyad_mem (t := t) 0 n

theorem zero_mem : Mem t 0 0 := (Nat.cast_zero (R := ℝ)) ▸ nat_mem (t := t) 0
theorem one_mem : Mem t 1 1 := (Nat.cast_one (R := ℝ)) ▸ nat_mem (t := t) 1
theorem two_mem : Mem t 2 2 := (show ((2 : ℕ) : ℝ) = 2 from Nat.cast_ofNat) ▸ nat_mem (t := t) 2

theorem coord_mem {x : ℝ} (h : t = x * (1 + t)) : Mem t coord x := by
  refine ⟨X, eval_X, eval_X, ?_⟩
  rw [eval₂_X]
  change t = _ * (2 ^ 0 * (1 + t) ^ 1)
  rwa [pow_zero, pow_one, one_mul]

theorem other_mem {x : ℝ} (h : t = x * (1 + t)) : Mem t other (1 - x) := by
  refine ⟨1, eval_one, eval_one, ?_⟩
  rw [eval₂_one]
  change 1 = _ * (2 ^ 0 * (1 + t) ^ 1)
  rw [pow_zero, pow_one, one_mul, sub_mul, ← h, one_mul, add_sub_cancel_right]

theorem Mem.mul : Mem t a y → Mem t b z → Mem t (a * b) (y * z) := by
  rintro ⟨p, h, h', e⟩ ⟨q, g, g', f⟩
  refine ⟨p * q, ?_, ?_, ?_⟩
  · rw [eval_mul, h, g]; rfl
  · rw [eval_mul, h', g']; rfl
  · rw [eval₂_mul, e, f, mul_mul_mul_comm]
    congr 1
    symm
    change 2 ^ (a.s + b.s) * (1 + t) ^ (a.d + b.d) = _
    rw [pow_add, pow_add, mul_mul_mul_comm]
    rfl

theorem unit_mem (s d : ℕ) : Mem t (unit s d) 1 := by
  refine ⟨C (2 ^ s) * (1 + X) ^ d, ?_, ?_, ?_⟩
  · rw [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]; rfl
  · rw [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]; rfl
  · rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_one, eval₂_X,
      map_pow, map_ofNat, one_mul]; rfl

theorem Mem.align (h : Mem t a y) (b : Val) : Mem t (align a b) y := by
  rw [← mul_one y]
  exact h.mul (unit_mem _ _)

private theorem den_align (a b : Val) : den t (align a b) = den t (align b a) := by
  have c (i j : ℕ) : i + (j - i) = j + (i - j) := by omega
  change 2 ^ (a.s + (b.s - a.s)) * (1 + t) ^ (a.d + (b.d - a.d)) = _
  rw [c a.s b.s, c a.d b.d]
  rfl

private theorem plus_mem (den_eq : den t a = den t b) :
    Mem t a y → Mem t b z → Mem t (plus a b) (y + z) := by
  rintro ⟨p, h, h', e⟩ ⟨q, g, g', f⟩
  refine ⟨p + q, ?_, ?_, ?_⟩
  · rw [eval_add, h, g]; rfl
  · rw [eval_add, h', g']; rfl
  · rw [eval₂_add, e, f, ← den_eq, ← add_mul]; rfl

theorem Mem.add (h : Mem t a y) (k : Mem t b z) : Mem t (a + b) (y + z) :=
  plus_mem (den_align ..) (h.align _) (k.align _)

private theorem coeff_le (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  let n := max p.natDegree i + 1
  rw [eval_eq_sum_range' (show _ < n from lt_of_le_of_lt (le_max_left ..) (lt_add_one _))]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) <|
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right ..))

private theorem lane_eval {p : ℕ[X]} (h : p.eval 1 < B) (i : ℕ) :
    lane width i (p.eval B) = p.coeff i := by
  let n := max p.natDegree i + 1
  rw [eval_eq_sum_range' (show _ < n from lt_of_le_of_lt (le_max_left ..) (lt_add_one _))]
  exact lane_pack (fun j _ => (coeff_le p j).trans_lt h)
    (Nat.lt_succ_of_le (le_max_right ..))

private theorem keep_lane (i : ℕ) : lane width i (rep width 64 (half - 1)) < half := by
  have lt : half - 1 < base width := by decide
  have pos : 0 < width := by decide
  rcases lt_or_ge i 64 with h | h
  · rw [lane_rep pos lt h]
    decide
  · rw [lane_of_lt (rep_lt pos lt) h]
    decide

private theorem cmp_sound (ht : 0 ≤ t) (den_eq : den t a = den t b) :
    Mem t a y → Mem t b z → cmp a b = true → y ≤ z := by
  rintro ⟨p, h, h', e⟩ ⟨q, g, g', f⟩
  rw [cmp, ← h, ← h', ← g, ← g']
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  rintro ⟨⟨⟨hp, hq⟩, packed_le⟩, keep⟩
  change p.eval 1 < half at hp
  change q.eval 1 < B at hq
  let d := q.eval B - p.eval B
  have small (i : ℕ) : lane width i (p.eval B) + lane width i d < base width := by
    have ld : lane width i (q.eval B - p.eval B) < half := by
      rw [← keep, lane_and]
      exact Nat.and_le_right.trans_lt (keep_lane i)
    rw [lane_eval (hp.trans (by decide))]
    have eqb : base width = half + half := by decide
    rw [eqb]
    exact add_lt_add ((coeff_le p i).trans_lt hp) ld
  have coeff (i : ℕ) : p.coeff i ≤ q.coeff i := by
    have eq : q.eval B = p.eval B + d := (Nat.add_sub_of_le packed_le).symm
    rw [← lane_eval (hp.trans (by decide)), ← lane_eval hq, eq,
      lane_add (fun j _ => small j)]
    exact Nat.le_add_right _ _
  have pos : 0 < den t a :=
    mul_pos (pow_pos zero_lt_two _) (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one ht) _)
  rw [← den_eq] at f
  apply le_of_mul_le_mul_right _ pos
  rw [← e, ← f, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (le_max_left _ q.natDegree)),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (le_max_right p.natDegree _))]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (coeff i)) (pow_nonneg ht _)

/-- Soundness of coefficientwise comparison. -/
theorem Mem.le (h : Mem t a y) (k : Mem t b z) (ht : 0 ≤ t) : le a b = true → y ≤ z :=
  cmp_sound ht (den_align ..) (h.align _) (k.align _)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Kron

/-! ## Differential inequality comparison -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass

open Set Real

structure Params (R : Type) where
  L : R
  H : R
  K : R
  A : R
  B : R
  C : R

variable {R S : Type}

def Params.map (p : Params R) (f : R → S) : Params S :=
  ⟨f p.L, f p.H, f p.K, f p.A, f p.B, f p.C⟩

noncomputable section

namespace Params

variable (p q : Params ℝ)

/-- Everywhere nonnegative inputs. -/
structure Ok : Prop where
  l : 0 ≤ p.L
  h : 0 ≤ p.H
  k : 0 ≤ p.K
  a : 0 ≤ p.A
  b : 0 ≤ p.B
  c : 0 ≤ p.C

/-- Parameters that give a smaller velocity field. -/
structure Below : Prop where
  ok₁ : p.Ok
  ok₂ : q.Ok
  l : q.L ≤ p.L
  h : q.H ≤ p.H
  k : q.K ≤ p.K
  a : p.A ≤ q.A
  b : p.B ≤ q.B
  c : p.C ≤ q.C

def coeff (u : ℝ) := p.L + 2 * u ^ 2 + p.H * (u ^ 2) ^ 2

def source (t u : ℝ) :=
  u ^ 2 * (t * p.C + (1 + p.C * u ^ 2) * (p.A + t * p.B / (p.K + u)))

variable {p q} {t u : ℝ}

lemma Ok.coeff_pos (hp : p.Ok) (hu : 0 < u) : 0 < p.coeff u := by
  rcases hp with ⟨h₁, h₂, -, -, -, -⟩
  unfold coeff
  positivity

lemma Below.coeff_le (h : Below p q) (u : ℝ) : q.coeff u ≤ p.coeff u :=
  add_le_add (add_le_add_left h.l _) (mul_le_mul_of_nonneg_right h.h (sq_nonneg _))

lemma Ok.source_nonneg (hp : p.Ok) (ht : 0 ≤ t) (hu : 0 < u) : 0 ≤ p.source t u := by
  rcases hp with ⟨-, -, k, a, b, c⟩
  unfold source
  positivity

lemma Below.source_le (h : Below p q) (ht : 0 ≤ t) (hu : 0 < u) :
    p.source t u ≤ q.source t u := by
  rcases h with ⟨⟨-, -, k₁, a₁, b₁, c₁⟩, ⟨-, -, k₂, a₂, b₂, c₂⟩, -, -, k, a, b, c⟩
  unfold source
  gcongr

end Params

/-- `false` for a lower estimate, `true` for upper. -/
def orders (upper : Bool) (a b : ℝ) : Prop := bif upper then b ≤ a else a ≤ b

/-- Differential inequality for Y = shifted scaled speed, Y' = dY/dz.
The field is written in terms of t = z² and u = 1-t. -/
def Params.Ineq (p : Params ℝ) (upper : Bool) (t u Y Y' : ℝ) :=
  orders upper
    (p.coeff u * Y' ^ 2 + t * Y ^ 2)
    (2 * t * Y + p.source t u)

private theorem slope_le {r t s f g f' g' : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hf : r * f' ^ 2 + t * f ^ 2 ≤ 2 * t * f + s)
    (hg : 2 * t * g + s ≤ r * g' ^ 2 + t * g ^ 2)
    (h : g ≤ f) (gpos : 0 < g) (gn : 0 ≤ g') :
    f' / (2 * √f) ≤ g' / (2 * √g) := by
  have fpos := gpos.trans_le h
  have a : f' ^ 2 * g ≤ g' ^ 2 * f := by
    apply le_of_mul_le_mul_left _ hr
    est [mul_le_mul_of_nonneg_right hf gpos.le,
      mul_le_mul_of_nonneg_right hg fpos.le,
      mul_nonneg (show 0 ≤ s + t * f * g by positivity) (sub_nonneg.mpr h)]
  have sq : (f' * √g) ^ 2 ≤ (g' * √f) ^ 2 := by
    rwa [mul_pow, mul_pow, sq_sqrt fpos.le, sq_sqrt gpos.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_left_comm f', mul_left_comm g']
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq sq (by positivity)) zero_le_two

lemma Params.Below.compare {p q : Params ℝ} (h : Below p q) {t u f g f' g' : ℝ}
    (ht : 0 ≤ t) (hu : 0 < u)
    (low : p.Ineq false t u f f') (high : q.Ineq true t u g g') :
    g ≤ f → 0 < g → 0 ≤ g' → f' / (2 * √f) ≤ g' / (2 * √g) := by
  apply slope_le (h.ok₂.coeff_pos hu) ht (h.ok₂.source_nonneg ht hu) _ high
  calc
    _ ≤ p.coeff u * f' ^ 2 + t * f ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_right (h.coeff_le _) (sq_nonneg _)) _
    _ ≤ _ + p.source t u := low
    _ ≤ _ := add_le_add_right (h.source_le ht hu) _

/-- z², where z=x for outgoing leg and z=x-1 for incoming. -/
def tLeg (out : Bool) (x : ℝ) := (bif out then x else 1 - x) ^ 2

theorem tLeg_mem (out : Bool) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    tLeg out x ∈ Ioo 0 1 := by
  have h : (bif out then x else 1 - x) ∈ Ioo 0 1 := by
    cases out
    · exact ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
    · exact hx
  exact ⟨pow_pos h.1 _, pow_lt_one₀ h.1.le h.2 (by decide)⟩

/-- Comparison curve on a leg, with parameter vector expressed as a function of u. -/
def Leg (out upper : Bool) (p : ℝ → Params ℝ) (start stop : ℝ) : Prop :=
  0 ≤ start ∧ 0 ≤ stop ∧
  ∃ f f' : ℝ → ℝ,
    ContinuousOn f (Icc 0 1) ∧ f 0 = start ∧ f 1 = stop ∧
    ∀ x ∈ Ioo 0 1, HasDerivAt f (f' x) x ∧ 0 < f x ∧ 0 ≤ f' x ∧
      let t := tLeg out x
      (p (1 - t)).Ineq upper t (1 - t) (f x) (f' x)

private lemma nonpos_end {f : ℝ → ℝ} (f' : ℝ → ℝ) (h0 : f 0 ≤ 0)
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt f (f' x) x ∧ (0 < f x → f' x ≤ 0)) :
    f 1 ≤ 0 := by
  by_contra! h
  have cp : IsCompact (Icc 0 1 ∩ f ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a, ⟨⟨a0, a1⟩, (ha : f _ ≤ 0)⟩, max⟩ :=
    cp.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩ continuousOn_id
  have lt : a < 1 := a1.lt_of_ne (ne_of_apply_ne f (ha.trans_lt h).ne)
  obtain ⟨x, ⟨ax, x1⟩, e⟩ := exists_hasDerivAt_eq_slope f f' lt
    (hc.mono (Icc_subset_Icc_left a0))
    (fun z hz => (hd z ⟨a0.trans_lt hz.1, hz.2⟩).1)
  have x0 := a0.trans_lt ax
  have hx : 0 < f x := lt_of_not_ge fun h' =>
    ax.not_ge (max (a := x) ⟨⟨x0.le, x1.le⟩, h'⟩)
  have pos : 0 < f' x := e.symm ▸ div_pos (sub_pos.mpr (ha.trans_lt h)) (sub_pos.mpr lt)
  exact pos.not_ge ((hd x ⟨x0, x1⟩).2 hx)

/-- Comparison via sqrt of shifted speed, so also works when starting
exactly at Y=0, the singular endpoint. -/
theorem Leg.compare {p q : ℝ → Params ℝ} {out : Bool} {a b c d : ℝ}
    (low : Leg out false p a b) (high : Leg out true q c d)
    (h : ∀ u ∈ Ioo 0 1, Params.Below (p u) (q u)) :
    a ≤ c → b ≤ d := by
  obtain ⟨-, -, f, f', cf, rfl, rfl, hf⟩ := low
  obtain ⟨-, nd, g, g', cg, rfl, rfl, hg⟩ := high
  intro start
  apply (sqrt_le_sqrt_iff nd).mp
  apply sub_nonpos.mp
  apply nonpos_end (f := fun x => √(f x) - √(g x))
    (fun x => f' x / (2 * √(f x)) - g' x / (2 * √(g x)))
    (sub_nonpos.mpr (sqrt_le_sqrt start)) (cf.sqrt.sub cg.sqrt)
  intro x hx
  obtain ⟨df, pf, -, if_⟩ := hf x hx
  obtain ⟨dg, pg, ng, ig⟩ := hg x hx
  refine ⟨(df.sqrt pf.ne').sub (dg.sqrt pg.ne'), fun hpos => ?_⟩
  obtain ⟨tp, t1⟩ := tLeg_mem out hx
  have up := sub_pos.mpr t1
  apply sub_nonpos.mpr
  exact (h _ ⟨up, sub_lt_self _ tp⟩).compare tp.le up if_ ig
    ((sqrt_lt_sqrt_iff pg.le).mp (sub_pos.mp hpos)).le pg ng

def Passage (upper : Bool) (p : ℝ → Params ℝ) (start stop : ℝ) :=
  ∃ mid, Leg false upper p start mid ∧ Leg true upper p mid stop

theorem Passage.compare {p q : ℝ → Params ℝ} {a b c d : ℝ}
    (low : Passage false p a b) (high : Passage true q c d)
    (h : ∀ u ∈ Ioo 0 1, Params.Below (p u) (q u)) :
    a ≤ c → b ≤ d := by
  obtain ⟨_, l, l'⟩ := low
  obtain ⟨_, r, r'⟩ := high
  exact fun h₀ => l'.compare r' h (l.compare r h h₀)

end

/-! ## Bernstein interpolation -/

/-- de Casteljau style recursion to evaluate the Bernstein polynomial with
coefficients f(0), ..., f(n) (called with y=1-x). -/
def curve [Add R] [Mul R] (x y : R) : ℕ → (ℕ → R) → R
  | 0, f => f 0
  | n + 1, f => y * curve x y n f + x * curve x y n (fun i => f i.succ)

noncomputable section

private def interp (n : ℕ) (f : ℕ → ℝ) (x : ℝ) := curve x (1 - x) n f

private lemma step (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    interp (n + 1) f x = (1 - x) * interp n f x + x * interp n (fun i => f (i + 1)) x := rfl

private lemma endpoints (n : ℕ) (f : ℕ → ℝ) :
    interp n f 0 = f 0 ∧ interp n f 1 = f n := by
  induction n generalizing f with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [step, sub_zero, sub_self, zero_mul, one_mul, zero_add, add_zero]
    exact ⟨(ih _).1, (ih _).2⟩

private lemma interp_nonneg (n : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 ≤ interp n f x := by
  induction n generalizing f with
  | zero => exact hf _
  | succ n ih =>
    rw [step]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (ih hf))
      (mul_nonneg hx.1.le (ih (fun _ => hf _)))

private lemma interp_pos (n : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (he : 0 < f n)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < interp n f x := by
  induction n generalizing f with
  | zero => exact he
  | succ n ih =>
    rw [step]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hx.2.le) (interp_nonneg n hf hx))
      (mul_pos hx.1 (ih (fun _ => hf _) he))

private lemma interp_diff (n : ℕ) {f g : ℕ → ℝ} (hd : ∀ i, f (i + 1) = f i + g i) (x : ℝ) :
    interp n (fun i => f (i + 1)) x = interp n f x + interp n g x := by
  induction n generalizing f g with
  | zero => exact hd _
  | succ n ih =>
    have e := ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (fun i => hd _)
    rw [step, step, step, e, ih hd]
    est

private lemma interp_deriv (n : ℕ) {f g : ℕ → ℝ} (hd : ∀ i, f (i + 1) = f i + g i) (x : ℝ) :
    HasDerivAt (interp (n + 1) f) ((n + 1 : ℝ) * interp n g x) x := by
  have dx := hasDerivAt_id' x
  have dy := dx.const_sub 1
  induction n generalizing f g with
  | zero =>
    refine ((dy.mul_const (f 0)).add (dx.mul_const (f 1))).congr_deriv ?_
    change -1 * f 0 + 1 * f 1 = _ * g 0
    rw [hd 0, Nat.cast_zero]
    est
  | succ n ih =>
    have e := ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (fun i => hd _)
    refine ((dy.mul (ih hd)).add (dx.mul e)).congr_deriv ?_
    rw [interp_diff _ hd, step n g, Nat.cast_succ]
    est

open Kron

private lemma curve_mem {r x : ℝ} (hx : r = x * (1 + r)) (n : ℕ)
    {f : ℕ → Val} {g : ℕ → ℝ} (h : ∀ i, Mem r (f i) (g i)) :
    Mem r (curve coord other n f) (interp n g x) := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    exact ((other_mem hx).mul (ih h)).add
      ((coord_mem hx).mul (ih (fun i => h (i + 1))))

end

/-! ## Barrier checker -/

open Kron

/-- Fractional bits for barrier coefficients and parameter bounds. -/
def bits := 24
noncomputable def val (n : ℕ) := n / (2 : ℝ) ^ bits

lemma val_nonneg (n : ℕ) : 0 ≤ val n :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)

lemma Params.ok_val (p : Params ℕ) : (p.map val).Ok :=
  ⟨val_nonneg _, val_nonneg _, val_nonneg _, val_nonneg _, val_nonneg _, val_nonneg _⟩

/-- Degree minus one. -/
def degPred := 5

/-- A code supplies the increments of the Bernstein coefficients.
Only degPred+1 increments are used per leg. -/
def inc (code i : ℕ) := (code >>> (bits * i)) % (2 ^ bits)

def ctrl (start code : ℕ) : ℕ → ℕ
  | 0 => start
  | i + 1 => ctrl start code i + inc code i

def endLeg (start code : ℕ) := ctrl start code degPred.succ

def mulSq (x : Val) := x * x

def residualOK (upper : Bool) (p : Params Val) (t u y y' : Val) :=
  -- Clear the denominator K+u in the inequality.
  let s := mulSq u
  let den := p.K + u
  let R := p.L + 2 * s + p.H * mulSq s
  let src := s * (t * p.C * den + (1 + p.C * s) * (p.A * den + t * p.B))
  let lhs := (R * mulSq y' + t * mulSq y) * den
  let rhs := 2 * t * y * den + src
  bif upper then le rhs lhs else le lhs rhs

def absZ (out : Bool) := bif out then coord else other
def tPacked (out : Bool) := mulSq (absZ out)
def uPacked (out : Bool) := absZ (!out) * (1 + absZ out)

/-- Check one polynomial sub/supersolution, with constant parameter
bounds and dyadic controls. -/
def checkLeg (out upper : Bool) (p : Params ℕ) (start code : ℕ) : Bool :=
  let y := curve coord other degPred.succ (fun i => dyad bits (ctrl start code i))
  let y' := dyad 0 (degPred + 1) * curve coord other degPred (fun i => dyad bits (inc code i))
  Nat.ble 1 (endLeg start code) &&
  residualOK upper (p.map (dyad bits)) (tPacked out) (uPacked out) y y'

private lemma square_mem {r : ℝ} {x : Val} {y : ℝ} (h : Mem r x y) :
    Mem r (mulSq x) (y ^ 2) := by rw [sq]; exact h.mul h

private lemma coords_mem (out : Bool) {r x : ℝ} (hx : r = x * (1 + r)) :
    Mem r (tPacked out) (tLeg out x) ∧ Mem r (uPacked out) (1 - tLeg out x) := by
  have a := coord_mem hx
  have b := other_mem hx
  cases out
  · refine ⟨square_mem b, ?_⟩
    change Mem _ _ (1 - (1 - x) ^ 2)
    rw [show 1 - (1 - x) ^ 2 = x * (1 + (1 - x)) by est]
    exact a.mul (one_mem.add b)
  · refine ⟨square_mem a, ?_⟩
    change Mem _ _ (1 - x ^ 2)
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by est]
    exact b.mul (one_mem.add a)

private lemma source_den (p : Params ℝ) (t u : ℝ) (h : 0 < p.K + u) :
    p.source t u * (p.K + u) =
      u ^ 2 * (t * p.C * (p.K + u) + (1 + p.C * u ^ 2) * (p.A * (p.K + u) + t * p.B)) := by
  rw [Params.source, mul_assoc, add_mul, mul_assoc (1 + _), add_mul p.A,
    div_mul_cancel₀ _ h.ne']

private lemma compare_mem {r a b d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (upper : Bool)
    {A B : Val} (ha : Mem r A (a * d)) (hb : Mem r B (b * d))
    (h : (bif upper then le B A else le A B) = true) :
    orders upper a b := by
  cases upper
  · exact le_of_mul_le_mul_right (ha.le hb hr h) hd
  · exact le_of_mul_le_mul_right (hb.le ha hr h) hd

private lemma residual_sound {upper : Bool} {r t u y y' : ℝ} (hr : 0 ≤ r) (hu : 0 < u)
    {p : Params ℕ} {T U Y Y' : Val}
    (mt : Mem r T t) (mu : Mem r U u) (my : Mem r Y y) (my' : Mem r Y' y')
    (h : residualOK upper (p.map (dyad bits)) T U Y Y' = true) :
    (p.map val).Ineq upper t u y y' := by
  have hd : 0 < (p.map val).K + u := add_pos_of_nonneg_of_pos p.ok_val.k hu
  have m (a) : Mem r (dyad bits a) (val a) := dyad_mem _ _
  have ms := square_mem mu
  have md := (m p.K).add mu
  refine compare_mem hr hd upper ?_ ?_ h
  · have mc := ((m p.L).add (two_mem.mul ms)).add ((m p.H).mul (square_mem ms))
    exact ((mc.mul (square_mem my')).add (mt.mul (square_mem my))).mul md
  · rw [add_mul (2 * t * y), source_den _ _ _ hd]
    have mD := one_mem.add ((m p.C).mul ms)
    have mW := ((m p.A).mul md).add (mt.mul (m p.B))
    exact (((two_mem.mul mt).mul my).mul md).add
      (ms.mul (((mt.mul (m p.C)).mul md).add (mD.mul mW)))

theorem checkLeg_sound {out upper : Bool} {p : Params ℕ} {start code : ℕ}
    (h : checkLeg out upper p start code = true) :
    Leg out upper (fun _ => p.map val) (val start) (val (endLeg start code)) := by
  simp only [checkLeg, Bool.and_eq_true, Nat.ble_eq] at h
  let f i := val (ctrl start code i)
  let g i := val (inc code i)
  have hd (i) : f (i + 1) = f i + g i := by
    simp only [f, g, ctrl, val, Nat.cast_add, add_div]
  have endpos : 0 < f (degPred + 1) :=
    div_pos (Nat.cast_pos.mpr h.1) (pow_pos zero_lt_two _)
  have hn : 0 ≤ (degPred : ℝ) + 1 := by positivity
  have deriv := interp_deriv degPred hd
  refine ⟨val_nonneg _, val_nonneg _, _, fun x => ((degPred : ℝ) + 1) * interp degPred g x, ?_,
    (endpoints (degPred + 1) f).1, (endpoints (degPred + 1) f).2, fun x hx => ?_⟩
  · exact fun x _ => (deriv x).continuousAt.continuousWithinAt
  refine ⟨deriv x, interp_pos _ (fun _ => val_nonneg _) endpos hx,
    mul_nonneg hn (interp_nonneg _ (fun _ => val_nonneg _) hx), ?_⟩
  let r := x / (1 - x)
  have hr : 0 < r := div_pos hx.1 (sub_pos.mpr hx.2)
  have eq : r = x * (1 + r) := by est +zeta [hx.2]
  have Y := curve_mem eq (degPred + 1) (g := f) (fun _ => dyad_mem _ _)
  have Y' := (nat_mem (degPred + 1)).mul (curve_mem eq degPred (g := g) (fun _ => dyad_mem _ _))
  rw [Nat.cast_add, Nat.cast_one] at Y'
  exact residual_sound hr.le (sub_pos.mpr (tLeg_mem out hx).2)
    (coords_mem out eq).1 (coords_mem out eq).2 Y Y' h.2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass
