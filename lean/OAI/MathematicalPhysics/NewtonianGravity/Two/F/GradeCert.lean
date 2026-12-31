module

public import OAI.MathematicalPhysics.NewtonianGravity.Gauge.Scale.CoarseScale
public import OAI.MathematicalPhysics.NewtonianGravity.Ul.Vector
public import OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert.Ring

/-!
# Kernel lemmas used by `grade`

See `OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade` for usage.

* Frames and weights. The two weight coordinates allow **one variable order**:
  affine interpolation between two exponents. If there is no variable order the two
  coordinates will be identical. If doing just gauge arithmetic (no `Scale` supplied),
  all weights will be `(0, 0)`.
* Certificates for grading polynomials. We exploit the polynomial normalizer over ℝ by
  normalizing representative sequences. Grade a normal form recursively: at a Horner node,
  a leading term wins if the other side is strictly smaller.
* Certificates for clearing fractions.

Most certificate lemmas take explicit arguments for ease of reading generated applications.
-/

noncomputable section
@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.GradeCert

open Gauge Ul

variable [World]

local notation "K" => Ul ℝ

/-! ### Frames -/

/-- Factors of the interpolation scale; both are non-expanding. -/
structure Frame (g : Gauge K) (s : Scale K) where
  u : Scale K
  v : Scale K
  diag : ∀ q : ℚ, u q * v q = s q
  hu : ∀ p q : ℚ, p ≤ q → u q ≼⟦g⟧ u p
  hv : ∀ p q : ℚ, p ≤ q → v q ≼⟦g⟧ v p

def trivialScale : Scale K where
  toFun _ := 1
  pos _ := zero_lt_one
  zero := rfl
  add _ _ := (one_mul _).symm

def bare (g : Gauge K) : Frame g trivialScale where
  u := trivialScale
  v := trivialScale
  diag _ := one_mul _
  hu _ _ _ := .refl _ 1
  hv _ _ _ := .refl _ 1

def simple (g : Gauge K) (s : Scale K) (hs : s 1 ≺⟦g⟧ 1) : Frame g s where
  u := s
  v := trivialScale
  diag _ := mul_one _
  hu _ _ h := h.eq_or_lt.elim (by rintro rfl; exact .refl ..)
    fun hl => (Scale.lt_of_lt_one hs hl).le
  hv _ _ _ := .refl _ 1

/-! Constructing a frame with a given size at weight `(a, b)`, `a < b`.
This is only needed in the variable-order mode. -/

private theorem antitone {g : Gauge K} {s : Scale K} {a : ℚ} (ha : 0 < a) (h : s a ≼⟦g⟧ 1)
    (p q : ℚ) (hpq : p ≤ q) : s q ≼⟦g⟧ s p := by
  rcases hpq.eq_or_lt with rfl | hlt
  · exact .refl ..
  by_contra hc
  change s p ≺⟦g⟧ s q at hc
  let v : Scale K := {
    toFun := fun t => s ((p - q) * t)
    pos := fun _ => s.pos _
    zero := by rw [mul_zero, s.zero]
    add := by intros; rw [mul_add, s.add] }
  have hv : v 1 ≺⟦g⟧ 1 := by
    intro hle
    change 1 ≼⟦g⟧ s ((p - q) * 1) at hle
    have hh := hle.mul (.refl _ (s q))
    rw [one_mul, ← s.add, mul_one, sub_add_cancel] at hh
    exact hc hh
  have hn := sub_neg.mpr hlt
  have hh := Scale.lt_of_lt_one hv (div_neg_of_pos_of_neg ha hn)
  rw [v.zero] at hh
  change 1 ≺⟦g⟧ s ((p - q) * (a / (p - q))) at hh
  rw [mul_div_cancel₀ _ hn.ne] at hh
  exact hh h

open Filter in
private theorem scale_at {x : K} (hx : 0 < x) {q : ℚ} (hq : 0 < q) :
    ∃ v : Scale K, v q = x := by
  let t : K := std (q : ℝ)
  have hp : 0 < (q : ℝ) := Rat.cast_pos.mpr hq
  have ht : t ≠ 0 := fun h => hp.ne' (std_injective h)
  refine ⟨Scale.ofHeight (-(Ul.log x / t)), ?_⟩
  rw [Scale.ofHeight_apply, neg_neg, div_mul_cancel₀ _ ht]
  induction x using Ul.inductionOn with
  | _ x =>
    have h : ∀ᶠ i in World.filt, 0 < x i := Filter.Germ.coe_lt.mp hx
    change seq (fun i => Real.exp (Real.log (x i))) = seq x
    exact seq_eq_seq.mpr (h.mono fun _ hi => Real.exp_log hi)

theorem frame_at {g : Gauge K} {s : Scale K} {a b : ℚ} {x : K}
    (hab : a < b) (ha : x ≼⟦g⟧ s a) (hb : s b ≼⟦g⟧ x) :
    ∃ f : Frame g s, x ≍⟦g⟧ f.u a * f.v b := by
  have hnx := hb.ne_zero (s.pos b).ne'
  have hp := sub_pos.mpr hab
  have hx : 0 < |x| := abs_pos.mpr hnx
  obtain ⟨v, hv⟩ := scale_at (div_pos hx (s.pos a)) hp
  let u : Scale K := {
    toFun := fun p => s p / v p
    pos := fun _ => div_pos (s.pos _) (v.pos _)
    zero := by rw [s.zero, v.zero, div_one]
    add := by intros; rw [s.add, v.add, div_mul_div_comm] }
  have hd (p) : u p * v p = s p := div_mul_cancel₀ _ (v.pos _).ne'
  have hab' : u a * v b = |x| := by
    conv_lhs => rhs; rw [← add_sub_cancel a b, v.add]
    rw [← mul_assoc, hd, hv, mul_div_cancel₀ _ (s.pos a).ne']
  have he : x ≍⟦g⟧ |x| :=
    ⟨g.of_abs_le (abs_abs _).ge, g.of_abs_le (abs_abs _).le⟩
  rw [← hab'] at he
  have hu : u (b - a) ≼⟦g⟧ 1 := by
    apply (Gauge.mul_le_mul_iff_left (u.pos a).ne').mp
    rw [← u.add, sub_add_cancel, one_mul]
    apply (Gauge.mul_le_mul_iff_left (v.pos b).ne').mp
    rw [hd]
    exact hb.trans he.1
  have hv' : v (b - a) ≼⟦g⟧ 1 := by
    apply (Gauge.mul_le_mul_iff_left (s.pos a).ne').mp
    rw [one_mul, hv, div_mul_cancel₀ _ (s.pos a).ne', ← hab']
    exact he.2.trans ha
  exact ⟨⟨u, v, hd, antitone hp hu, antitone hp hv'⟩, he⟩

def variableFrame (g : Gauge K) (s : Scale K) (a b : ℚ) (x : K)
    (hab : a < b) (ha : x ≼⟦g⟧ s a) (hb : s b ≼⟦g⟧ x) : Frame g s :=
  (frame_at hab ha hb).choose

/-! ### Rational weight certificates

Weights reuse the simple rational representation from `RingCert`: the difference of two
naturals divided by a positive natural. Checks on closed constants reduce quickly. -/

open Est.RingCert hiding pow_one pow_succ

section Rat
omit [World]

def exponent (a : Frac) : ℚ := (a.p - (a.n : ℚ)) / a.d.succ

private theorem cast_exp (a : Frac) : (exponent a : ℝ) = C a := by
  simp only [exponent, C, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]

private theorem exp_add {a b c : Frac} (h : checkAdd a b c = true) :
    exponent a + exponent b = exponent c := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add, cast_exp, cast_exp, cast_exp]
  exact add_coeff _ _ _ h

private theorem exp_mul {n : ℕ} {a b : Frac} (h : checkMul ⟨n, 0, 0⟩ a b = true) :
    n * exponent a = exponent b := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, Rat.cast_natCast, cast_exp, cast_exp]
  change times (natCast n) _ = _
  rw [norm_natCast]
  exact mul_coeff _ _ _ h

def cross (a b : Frac) : ℕ :=
  Nat.add (Nat.mul a.p b.d.succ) (Nat.mul b.n a.d.succ)

def checkLT (a b : Frac) : Bool := Nat.ble (cross a b).succ (cross b a)
def checkLE (a b : Frac) : Bool := Nat.ble (cross a b) (cross b a)

private theorem exp_lt_iff (a b : Frac) :
    exponent a < exponent b ↔ cross a b < cross b a := by
  have hp (n : ℕ) : 0 < (n.succ : ℚ) := Nat.cast_pos.mpr n.succ_pos
  rw [exponent, exponent, div_lt_div_iff₀ (hp _) (hp _), sub_mul, sub_mul,
    sub_lt_iff_lt_add, sub_add_eq_add_sub, lt_sub_iff_add_lt]
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  exact Nat.cast_lt

private theorem exp_lt {a b} (h : checkLT a b = true) :
    exponent a < exponent b :=
  (exp_lt_iff ..).mpr (Nat.ble_eq.mp h)

private theorem exp_le {a b} (h : checkLE a b = true) :
    exponent a ≤ exponent b := by
  rw [← _root_.not_lt, exp_lt_iff, _root_.not_lt]
  exact Nat.ble_eq.mp h

-- Reading the user's exponent arithmetic via the real polynomial normalizer.

def castQ (x : ℚ) : ℝ := x

theorem q_nat (n : ℕ) : castQ n = natCast n := Rat.cast_natCast _

theorem q_add (x y : ℚ) : castQ (x + y) = plus (castQ x) (castQ y) :=
  Rat.cast_add ..

theorem q_mul (x y : ℚ) : castQ (x * y) = times (castQ x) (castQ y) :=
  Rat.cast_mul ..

theorem q_neg (x : ℚ) : castQ (-x) = neg (castQ x) := Rat.cast_neg ..

theorem q_sub (x y : ℚ) : castQ (x - y) = minus (castQ x) (castQ y) :=
  Rat.cast_sub ..

theorem q_inv (x : ℚ) : castQ x⁻¹ = inv (castQ x) := Rat.cast_inv ..

theorem q_div (x y : ℚ) : castQ (x / y) = divide (castQ x) (castQ y) :=
  Rat.cast_div ..

theorem q_pow (x : ℚ) (n : ℕ) : castQ (x ^ n) = pow (castQ x) n := Rat.cast_pow ..

open OfScientific

private theorem sci_true (m e : ℕ) :
    (ofScientific m true e : ℚ) = m / ((10 ^ e : ℕ) : ℚ) := by
  change Rat.ofScientific m true e = _
  rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div, Int.cast_natCast]

private theorem sci_false (m e : ℕ) :
    (ofScientific m false e : ℚ) = ((m * 10 ^ e : ℕ) : ℚ) :=
  Rat.ofScientific_false_def

theorem q_true (m e : ℕ) :
    castQ (ofScientific m true e) = divide (natCast m) (natCast (10 ^ e)) := by
  rw [sci_true, q_div, q_nat, q_nat]

theorem q_false (m e : ℕ) :
    castQ (ofScientific m false e) = natCast (m * 10 ^ e) := by
  rw [sci_false, q_nat]

theorem q_norm (x : ℚ) (a : Frac) (h : castQ x = C a) : x = exponent a :=
  Rat.cast_injective (h.trans (cast_exp a).symm)

theorem q_lt (x y : ℚ) (a b : Frac)
    (hx : x = exponent a) (hy : y = exponent b) (hc : checkLT a b = true) : x < y :=
  hx.symm ▸ hy.symm ▸ exp_lt hc

end Rat

structure Weight where
  a : Frac
  b : Frac

def weightZero : Weight := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

def wLE (p q : Weight) : Bool := checkLE p.a q.a && checkLE p.b q.b
def wLT (p q : Weight) : Bool := checkLT p.a q.a && checkLT p.b q.b
def wAdd (p q r : Weight) : Bool := checkAdd p.a q.a r.a && checkAdd p.b q.b r.b
def wMul (n : ℕ) (p q : Weight) : Bool :=
  checkMul ⟨n, 0, 0⟩ p.a q.a && checkMul ⟨n, 0, 0⟩ p.b q.b

namespace Frame

variable {g : Gauge K} {s : Scale K} (f : Frame g s)

/-- Benchmark of a weight. -/
def value (p : Weight) : K := f.u (exponent p.a) * f.v (exponent p.b)

theorem nz (p : Weight) : value f p ≠ 0 :=
  mul_ne_zero (f.u.pos _).ne' (f.v.pos _).ne'

private theorem atZero : value f weightZero = 1 := by
  have hz : exponent ⟨0, 0, 0⟩ = 0 := by simp [exponent]
  rw [value, weightZero, hz, f.diag, s.zero]

private theorem le {p q} (h : wLE p q = true) :
    value f q ≼⟦g⟧ value f p :=
  let ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  (f.hu _ _ (exp_le a)).mul (f.hv _ _ (exp_le b))

private theorem lt (hs : s 1 ≺⟦g⟧ 1) {p q} (h : wLT p q = true) :
    value f q ≺⟦g⟧ value f p := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  let d := min (exponent q.a - exponent p.a) (exponent q.b - exponent p.b)
  have hd : 0 < d := lt_min (sub_pos.mpr (exp_lt a)) (sub_pos.mpr (exp_lt b))
  have hx : value f q ≼⟦g⟧ s d * value f p := by
    rw [value, value, ← f.diag, mul_mul_mul_comm, ← f.u.add, ← f.v.add]
    exact (f.hu _ _ (le_sub_iff_add_le.mp (min_le_left ..))).mul
      (f.hv _ _ (le_sub_iff_add_le.mp (min_le_right ..)))
  have hy := (Scale.lt_one_of_lt_one hs hd).mul_le (.refl ..) (f.nz p)
  rw [one_mul] at hy
  exact hx.trans_lt hy

theorem add {p q r} (h : wAdd p q r = true) :
    value f p * value f q = value f r := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  rw [value, value, value, mul_mul_mul_comm, ← f.u.add, ← f.v.add, exp_add a, exp_add b]

private theorem pow {n p q} (h : wMul n p q = true) : value f p ^ n = value f q := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  rw [value, value, mul_pow, ← f.u.nat_mul, ← f.v.nat_mul, exp_mul a, exp_mul b]

end Frame

/-! ### Three kinds of finite bounds -/

inductive Rank where
  | weak    -- at most
  | light   -- strictly smaller
  | tight   -- comparable

open Rank

def Rank.compose : Rank → Rank → Rank
  | tight, tight => tight
  | light, _ | _, light => light
  | _, _ => weak

def Rank.add : Rank → Rank → Rank
  | light, r | r, light => r
  | _, _ => weak

-- Weights may be weakened by an endpoint-wise ≤ or <; compose with weak/light respectively.
-- Re-use compose for hints and products.

def Rel (g : Gauge K) (r : Rank) (x y : K) : Prop :=
  match r with
  | weak => x ≼⟦g⟧ y
  | light => x ≺⟦g⟧ y
  | tight => x ≍⟦g⟧ y

namespace Rel

variable {g : Gauge K} {r s : Rank} {x y u v : K}

theorem le (h : Rel g r x u) : x ≼⟦g⟧ u := by
  cases r with
  | weak => exact h
  | light => exact Gauge.LT.le h
  | tight => exact h.1

theorem compose (hx : Rel g r x u) (hy : Rel g s u v) :
    Rel g (r.compose s) x v := by
  have h := hx.le.trans hy.le
  cases r <;> cases s
    <;> first
      | exact h
      | exact hx.le.trans_lt hy
      | exact Gauge.LT.trans_le hx hy.le
      | exact Gauge.Eqv.trans hx hy

theorem mul (hx : Rel g r x u) (hy : Rel g s y v) (hu : u ≠ 0) (hv : v ≠ 0) :
    Rel g (r.compose s) (x * y) (u * v) := by
  have h := hx.le.mul hy.le
  cases r <;> cases s
    <;> first
      | exact h
      | exact hx.le.mul_lt hy hu
      | exact Gauge.LT.mul_le hx hy.le hv
      | exact ⟨h, hx.2.mul hy.2⟩

private theorem pow (hx : Rel g r x u) (hu : u ≠ 0) (n : ℕ) :
    Rel g r (x ^ n.succ) (u ^ n.succ) := by
  induction n with
  | zero => rw [pow_one, pow_one]; exact hx
  | succ n ih =>
    rw [pow_succ, pow_succ u n.succ]
    have hm := ih.mul hx (pow_ne_zero _ hu) hu
    rwa [show r.compose r = r by cases r <;> rfl] at hm

private theorem dominant (hx : x ≍⟦g⟧ u) (hy : y ≺⟦g⟧ u) : x + y ≍⟦g⟧ u := by
  refine ⟨hx.1.add hy.le, Gauge.not_lt.mp fun h => ?_⟩
  have hh := h.add ((g.of_abs_le (abs_neg y).le).trans_lt hy)
  rw [← sub_eq_add_neg, add_sub_cancel_right] at hh
  exact hh hx.2

private theorem sum (hx : Rel g r x u) (hy : Rel g s y u) :
    Rel g (r.add s) (x + y) u := by
  have h := hx.le.add hy.le
  cases r <;> cases s <;> try exact h
  · exact Gauge.LT.add hx hy
  · rw [add_comm]; exact dominant hy hx
  · exact dominant hx hy

private theorem trans_eqv (h : Rel g r x u) (he : u ≍⟦g⟧ v) : Rel g r x v := by
  have ht := h.compose (s := tight) he
  rwa [show r.compose tight = r by cases r <;> rfl] at ht

private theorem cancel (h : Rel g r (x * v) (u * v)) (hv : v ≠ 0) : Rel g r x u := by
  have hm (a b : K) : a * v ≼⟦g⟧ b * v ↔ a ≼⟦g⟧ b := Gauge.mul_le_mul_iff_left hv
  cases r with
  | weak => exact (hm ..).mp h
  | light => exact fun hc => h ((hm ..).mpr hc)
  | tight => exact ⟨(hm ..).mp h.1, (hm ..).mp h.2⟩

end Rel

/-- Finite size certificate: relate to the benchmark of a weight. -/
def Size (g : Gauge K) (s : Scale K) (f : Frame g s) (p : Weight) (r : Rank) (x : K) : Prop :=
  Rel g r x (f.value p)

/-! ### Size certificates -/

section Sizes

variable (g : Gauge K) (s : Scale K) (f : Frame g s)

local notation "S" => Size g s f

theorem scale_bound (q : ℚ) (a : Frac) (h : q = exponent a) :
    S ⟨a, a⟩ tight (s q) := by
  subst q
  unfold Size Frame.value
  rw [f.diag]
  exact Gauge.Eqv.refl ..

theorem variable_bound (u v : ℚ) (x : K) (h : u < v)
    (hu : x ≼⟦g⟧ s u) (hv : s v ≼⟦g⟧ x)
    (a b : Frac) (ha : u = exponent a) (hb : v = exponent b) :
    Size g s (variableFrame g s u v x h hu hv) ⟨a, b⟩ tight x := by
  subst u v
  exact (frame_at h hu hv).choose_spec

theorem relax (p q : Weight) (r : Rank) (x : K)
    (h : S p r x) (hw : wLE q p = true) : S q (r.compose weak) x :=
  Rel.compose h (f.le hw)

theorem strict_relax (p q : Weight) (r : Rank) (x : K)
    (h : S p r x) (hw : wLT q p = true) (hs : s 1 ≺⟦g⟧ 1) : S q light x :=
  (Rel.le h).trans_lt (f.lt hs hw)

theorem hint (p : Weight) (r t : Rank) (x y : K)
    (h : Rel g r x y) (hy : S p t y) : S p (r.compose t) x :=
  Rel.compose h hy

theorem goal (p : Weight) (r : Rank) (x y : K) (hx : S p r x) (hy : S p tight y) :
    Rel g r x y :=
  Rel.trans_eqv hx (Gauge.Eqv.symm hy)

theorem goal_le (p : Weight) (r : Rank) (x y : K) (hx : S p r x) (hy : S p tight y) :
    x ≼⟦g⟧ y :=
  Rel.le (goal g s f p r x y hx hy)

theorem nonzero (p : Weight) (x : K) (h : S p tight x) : x ≠ 0 :=
  h.2.ne_zero (f.nz p)

theorem unit : S weightZero tight 1 := by
  unfold Size
  rw [f.atZero]
  exact Gauge.Eqv.refl ..

theorem zero_bound (p : Weight) (x : K) (h : x = 0) : S p light x := by
  subst x
  exact fun hc => f.nz p (Gauge.le_zero.mp hc)

/-- `abs` is treated as forming an atom of the same size. -/
theorem abs_bound (p : Weight) (r : Rank) (x : K) (h : S p r x) : S p r |x| := by
  have e : Rel g tight |x| x :=
    ⟨g.of_abs_le (abs_abs _).le, g.of_abs_le (abs_abs _).ge⟩
  have ht := e.compose h
  rwa [show tight.compose r = r by cases r <;> rfl] at ht

theorem un_bound (p : Weight) (r : Rank) (x : K) (h : S p r x) : S p r (un x) := by
  rw [un_real]
  exact abs_bound g s f p r x h

theorem max_bound (p : Weight) (r t : Rank) (x y : K)
    (hx : S p r x) (hy : S p t y) : S p weak (max x y) := by
  rcases max_choice x y with e | e
  · rw [e]; exact Rel.le hx
  · rw [e]; exact Rel.le hy

open Filter in
private theorem std_le (x y : ℝ) (hy : y ≠ 0) : std x ≼⟦g⟧ std y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| / |y|)
  refine ⟨n, g.natCast_mem _, ?_⟩
  apply Germ.coe_le.mpr
  exact Eventually.of_forall fun _ => ((div_lt_iff₀ (abs_pos.mpr hy)).mp hn).le

theorem standard (x : ℝ) : S weightZero weak (std x) := by
  unfold Size
  rw [f.atZero]
  exact std_le g _ _ one_ne_zero

theorem coeff (a : Frac) (h : Nat.beq a.p a.n = false) :
    S weightZero tight (seq fun _ => C a) := by
  have ha : a.p ≠ a.n := by
    exact fun e => Bool.eq_false_iff.mp h (Nat.beq_eq.mpr e)
  have hn : C a ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne ha))
    (Nat.cast_pos (α := ℝ) |>.mpr a.d.succ_pos).ne'
  unfold Size
  rw [f.atZero]
  exact ⟨std_le g _ _ one_ne_zero, std_le g _ _ hn⟩

-- Horner nodes: combine bounds for `x` and `a` into a bound for `term x n a`.
def term (x : K) (n : ℕ) (a : World.ι → ℝ) := x ^ n * seq a

theorem term_bound (px pa powWeight p : Weight) (rx ra : Rank)
    (x : K) (n : ℕ) (a : World.ι → ℝ) (hx : S px rx x) (ha : S pa ra (seq a))
    (hpow : wMul n.succ px powWeight = true) (hp : wAdd powWeight pa p = true) :
    S p (rx.compose ra) (term x n.succ a) := by
  have hn := Rel.pow hx (f.nz _) n
  rw [f.pow hpow] at hn
  have ht := hn.mul ha (f.nz _) (f.nz _)
  rwa [f.add hp] at ht

private theorem eval_step (x : K) (n : ℕ) (a b : World.ι → ℝ) :
    seq (fun i => P (x.rep i) n (a i) (b i)) = term x n a + seq b := by
  change seq x.rep ^ n * seq a + seq b = _
  rw [seq_rep, term]

theorem step (p : Weight) (rt rb : Rank) (x : K) (n : ℕ) (a b : World.ι → ℝ)
    (ht : S p rt (term x n a)) (hb : S p rb (seq b)) :
    S p (rt.add rb) (seq fun i => P (x.rep i) n (a i) (b i)) := by
  rw [eval_step]
  exact Rel.sum ht hb

theorem last (p : Weight) (r : Rank) (x : K) (n : ℕ) (a : World.ι → ℝ)
    (ht : S p r (term x n a)) :
    S p r (seq fun i => P (x.rep i) n (a i) (C ⟨0, 0, 0⟩)) := by
  rw [eval_step x n a (fun _ => C ⟨0, 0, 0⟩), ← norm_zero]
  change S p r (_ + 0)
  rwa [add_zero]

theorem from_norm (p : Weight) (r : Rank) (x y : World.ι → ℝ)
    (h : ∀ i, x i = y i) (hy : S p r (seq y)) : S p r (seq x) := by
  rw [funext h]
  exact hy

end Sizes

/-! ### Clearing fractions -/

/-- Polynomial certificate. To express a rational expression via two polynomials we clear
denominators (using cross-multiplication). Thus a `Ratio` proof requires no non-vanishing checks
except at inversions. The final denominator is required to have a tight bound. -/
def Ratio (x : K) (a b : World.ι → ℝ) : Prop :=
  x * seq b = seq a

namespace Ratio

local notation "R" => World.ι → ℝ
local notation "denOne" => (fun _ : World.ι => one)

private theorem poly {x : K} {a : R} : Ratio x a denOne ↔ x = seq a := by
  change x * 1 = _ ↔ _
  rw [mul_one]

theorem atom (x : K) : Ratio x x.rep denOne :=
  poly.mpr x.seq_rep.symm

theorem lit0 : Ratio 0 (fun _ => zero) denOne := poly.mpr rfl
theorem lit1 : Ratio 1 denOne denOne := poly.mpr rfl

theorem lit (n : ℕ) : Ratio (OfNat.ofNat (n + 2)) (fun _ => ofNat n) denOne :=
  poly.mpr rfl

theorem nat (n : ℕ) : Ratio n (fun _ => natCast n) denOne :=
  poly.mpr rfl

open OfScientific

theorem decimal_true (m e : ℕ) :
    Ratio (ofScientific m true e) (fun _ => divide (natCast m) (natCast (10 ^ e))) denOne := by
  rw [← Rat.cast_ofScientific, sci_true, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact poly.mpr rfl

theorem decimal_false (m e : ℕ) :
    Ratio (ofScientific m false e) (fun _ => natCast (m * 10 ^ e)) denOne := by
  rw [← Rat.cast_ofScientific, sci_false, Rat.cast_natCast]
  exact nat _

theorem rewrite_eq (x y : K) (a d : R) (h : x = y) (hy : Ratio y a d) :
    Ratio x a d := h.symm ▸ hy

theorem add (x y : K) (a b d : R)
    (hx : Ratio x a d) (hy : Ratio y b d) :
    Ratio (x + y) (fun i => plus (a i) (b i)) d := by
  unfold Ratio at *
  rw [add_mul, hx, hy]
  rfl

theorem neg (x : K) (a d : R) (hx : Ratio x a d) :
    Ratio (-x) (fun i => Est.RingCert.neg (a i)) d := by
  unfold Ratio at *
  rw [neg_mul, hx]
  rfl

theorem mul (x y : K) (a d b e : R)
    (hx : Ratio x a d) (hy : Ratio y b e) :
    Ratio (x * y) (fun i => times (a i) (b i)) (fun i => times (d i) (e i)) := by
  change x * y * (seq d * seq e) = seq a * seq b
  unfold Ratio at *
  rw [mul_mul_mul_comm, hx, hy]

theorem add_cross (x y : K) (a d b e : R)
    (hx : Ratio x a d) (hy : Ratio y b e) :
    Ratio (x + y)
      (fun i => plus (times (a i) (e i)) (times (b i) (d i)))
      (fun i => times (d i) (e i)) := by
  change (x + y) * (seq d * seq e) = seq a * seq e + seq b * seq d
  unfold Ratio at *
  rw [add_mul, ← mul_assoc x, hx, mul_comm (seq d), ← mul_assoc y, hy]

theorem mul_poly (x y : K) (a b : R)
    (hx : Ratio x a denOne) (hy : Ratio y b denOne) :
    Ratio (x * y) (fun i => times (a i) (b i)) denOne := by
  rw [poly.mp hx, poly.mp hy]
  exact poly.mpr rfl

theorem invert (x : K) (a d : R) (hx : Ratio x a d) (ha : seq a ≠ 0) :
    Ratio x⁻¹ d a := by
  unfold Ratio at *
  rw [← hx] at ha ⊢
  exact inv_mul_cancel_left₀ (left_ne_zero_of_mul ha) _

theorem bound (g : Gauge K) (s : Scale K) (f : Frame g s)
    (pn pd p : Weight) (r : Rank) (x : K) (a d : R)
    (h : Ratio x a d) (hn : Size g s f pn r (seq a))
    (hd : Size g s f pd tight (seq d))
    (hw : wAdd p pd pn = true) :
    Size g s f p r x := by
  apply Rel.cancel (v := seq d) _ (nonzero _ _ _ _ _ hd)
  unfold Ratio at h
  rw [h]
  refine Rel.trans_eqv hn ?_
  rw [← f.add hw]
  exact ⟨(Gauge.LE.refl ..).mul hd.2, (Gauge.LE.refl ..).mul hd.1⟩

theorem is_zero (x : K) (a d : R) (h : Ratio x a d)
    (ha : ∀ i, a i = C ⟨0, 0, 0⟩) (hd : seq d ≠ 0) : x = 0 := by
  unfold Ratio at h
  rw [← norm_zero] at ha
  rw [funext ha] at h
  exact (mul_eq_zero.mp h).resolve_right hd

end Ratio

/-! ### Other helpers for proof emission -/

def addK (x y : K) := x + y
def mulK (x y : K) := x * y
def subK (x y : K) := x - y
def oneK : K := 1
def powK (x : K) (n : ℕ) := x ^ n
def negK (x : K) := -x
def invK (x : K) := x⁻¹
def seqK (a : World.ι → ℝ) : K := seq a

theorem sub_eq (x y : K) : x - y = x + -y := sub_eq_add_neg ..
theorem div_eq (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv ..

theorem pow_0 (x : K) : x ^ 0 = 1 := _root_.pow_zero _
theorem pow_1 (x : K) : x ^ 1 = x := pow_one _
theorem pow_add_eq (x : K) (m n : ℕ) : x ^ Nat.add m n = x ^ m * x ^ n := pow_add ..

theorem error_eq (x y : K) : x = y + (x - y) := (add_sub_cancel ..).symm
theorem goal_eq (x y : K) (h : x - y = 0) : x = y := sub_eq_zero.mp h
theorem goal_ne (x y : K) (h : x - y ≠ 0) : x ≠ y := sub_ne_zero.mp h

def scaleGauge (s : Scale K) := s.gauge
theorem tiny (s : Scale K) (hs : s.Small) : s 1 ≺⟦s.gauge⟧ 1 := hs.tiny
def fallback : Gauge K := ⊥

omit [World] in
theorem falseEq : false = false := rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.GradeCert
