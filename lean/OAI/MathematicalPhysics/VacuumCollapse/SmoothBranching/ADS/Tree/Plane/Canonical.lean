module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane.Formula
import Mathlib.Data.Int.ModEq
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Verification at canonical configurations

Final step for the values of the plane-wave coefficients. We prove that
the computation of `Pack.Program` simulates the formulas in `Formula`,
including denominator clearing. Apply the low-digit theorem of the
former and the derivative criterion of the latter.

* `Pack`: packed polynomial arithmetic, low-digit theorem
  (`Code.deep`, `Rel.deep`), `Program` and its test.
* `Formula.Simulation`: justify that the program computes the
  required quantities.
* `Formula.values`: result at canonical configurations.
-/

/-!
# Packed polynomial arithmetic

For a polynomial identity checking the canonical coefficients in the
plane-wave calculation. Bivariate dyadic polynomials in t, u; we wish
to show divisibility by u³. After clearing a power of 2 we can test by
one residue:

 * t := R and u := Rᴸ
 * work modulo R^(3L)
 * degree in t must be < L
 * a weight (sum of absolute values) must be < R

The degree and weight conditions make this test faithful on the low
coefficients. `Code` gives arithmetic to keep track of this data cheaply.
It also keeps the whole polynomial for proving correctness but this
field isn't reduced in the test.

For complex coefficients we'll also use a small abstraction (zero, real,
pure imaginary, unknown) to save arithmetic and coefficient bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith

section
namespace Pack

open Filter
open scoped ContDiff Topology

def R : ℕ := 2 ^ 160
def L : ℕ := 96
def M : ℕ := R ^ (3 * L)

theorem R_pos : R > 0 := pow_pos (by decide) _
theorem M_pos : M > 0 := pow_pos R_pos _

/-! ## Integer bivariate polynomials as lists -/

structure Mon where
  c : ℤ
  i : ℕ
  j : ℕ

def mass (l : List Mon) : ℕ := (l.map fun x ↦ x.c.natAbs).sum

def Bound (l : List Mon) (d : ℕ) := ∀ x ∈ l, x.i ≤ d

def Mon.mul (x y : Mon) : Mon := ⟨x.c * y.c, x.i + y.i, x.j + y.j⟩

def prod (l l' : List Mon) : List Mon := l.flatMap fun x ↦ l'.map x.mul

def scale (c : ℤ) (l : List Mon) := prod [⟨c, 0, 0⟩] l

section

variable {A : Type*} [CommRing A] (t u : A)

def Mon.eval (x : Mon) := (x.c : A) * (t ^ x.i * u ^ x.j)

def eval (l : List Mon) := (l.map (Mon.eval t u)).sum

theorem Mon.eval_mul (x y : Mon) :
    (x.mul y).eval t u = x.eval t u * y.eval t u := by
  simp only [Mon.eval, Mon.mul, Int.cast_mul, pow_add]; ac_rfl

@[simp] theorem eval_nil : eval t u [] = 0 := rfl

@[simp] theorem eval_cons (x l) : eval t u (x :: l) = x.eval t u + eval t u l :=
  List.sum_cons

theorem eval_append (l l') : eval t u (l ++ l') = eval t u l + eval t u l' := by
  simp [eval]

theorem eval_prod (l l') : eval t u (prod l l') = eval t u l * eval t u l' := by
  have h (x : Mon) (z : List Mon) : eval t u (z.map x.mul) = x.eval t u * eval t u z := by
    induction z with
    | nil => simp
    | cons y z ih => rw [List.map_cons, eval_cons, eval_cons, mul_add, ih, Mon.eval_mul]
  induction l with
  | nil => simp [prod]
  | cons x l ih =>
    rw [show prod (x :: l) l' = l'.map x.mul ++ prod l l' from List.flatMap_cons,
      eval_append, h, ih, eval_cons, add_mul]

theorem eval_scale (c l) : eval t u (scale c l) = (c : A) * eval t u l := by
  simp [scale, eval_prod, Mon.eval]

end

@[simp] theorem mass_nil : mass [] = 0 := rfl

@[simp] theorem mass_cons (x l) : mass (x :: l) = x.c.natAbs + mass l := List.sum_cons

theorem mass_append (l l') : mass (l ++ l') = mass l + mass l' := by simp [mass]

theorem mass_prod (l l') : mass (prod l l') = mass l * mass l' := by
  have h (x : Mon) (z : List Mon) : mass (z.map x.mul) = x.c.natAbs * mass z := by
    induction z with
    | nil => simp
    | cons y z ih =>
      rw [List.map_cons, mass_cons, mass_cons, mul_add, ih]
      rw [show (x.mul y).c = x.c * y.c from rfl, Int.natAbs_mul]
  induction l with
  | nil => simp [prod]
  | cons x l ih =>
    rw [show prod (x :: l) l' = l'.map x.mul ++ prod l l' from List.flatMap_cons,
      mass_append, h, ih, mass_cons, add_mul]

theorem mass_scale (c l) : mass (scale c l) = c.natAbs * mass l := by simp [scale, mass_prod]

namespace Bound

variable {l l' : List Mon} {d d' : ℕ}

theorem mono (h : Bound l d) (hle : d ≤ d') : Bound l d' :=
  fun _ hx ↦ le_trans (h _ hx) hle

theorem append (h : Bound l d) (h' : Bound l' d) : Bound (l ++ l') d :=
  fun x hx ↦ (List.mem_append.mp hx).elim (h x) (h' x)

theorem prod (h : Bound l d) (h' : Bound l' d') : Bound (prod l l') (d + d') := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  exact add_le_add (h _ ha) (h' _ hb)

theorem scale (h : Bound l d) (c : ℤ) : Bound (scale c l) d := by
  have hc : Bound [⟨c, 0, 0⟩] 0 := by simp [Bound]
  rw [← zero_add d]
  exact hc.prod h

end Bound

/-! ## Low digits -/

def Mon.index (x : Mon) := x.i + L * x.j

def encode (l : List Mon) := eval (R : ℤ) ((R : ℤ) ^ L) l

def count (l : List Mon) : ℤ := (l.map Mon.c).sum

theorem abs_count (l) : (count l).natAbs ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [mass_cons, show count (x :: l) = x.c + count l from List.sum_cons]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

/-- Each index corresponds to one monomial under the degree bound. -/
theorem index_exps {x : Mon} (hx : x.i < L) :
    x.index % L = x.i ∧ x.index / L = x.j := by
  simp [Mon.index, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by decide : 0 < L), Nat.div_eq_of_lt hx]

theorem eval_level {A : Type*} [CommRing A] (t u : A) (n : ℕ) (l)
    (h : ∀ x ∈ l, x.i < L ∧ x.index = n) :
    eval t u l = (count l : A) * (t ^ (n % L) * u ^ (n / L)) := by
  induction l with
  | nil => simp [count]
  | cons x l ih =>
    obtain ⟨hx, rfl⟩ := h x (by simp)
    rw [eval_cons, ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)), Mon.eval,
      (index_exps hx).1, (index_exps hx).2,
      show count (x :: l) = x.c + count l from List.sum_cons, Int.cast_add, add_mul]

theorem encode_level (n : ℕ) (l) (h : ∀ x ∈ l, x.i < L ∧ x.index = n) :
    encode l = count l * (R : ℤ) ^ n := by
  rw [encode, eval_level _ _ n l h, Int.cast_id, ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem dvd_encode (n : ℕ) (l) (h : ∀ x ∈ l, n ≤ x.index) :
    (R : ℤ) ^ n ∣ encode l := by
  unfold encode
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [eval_cons, Mon.eval, ← pow_mul, ← pow_add]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ (h x (by simp))) _)
      (ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)))

theorem eval_append_perm {A : Type*} [CommRing A] (t u : A) {l a b : List Mon}
    (h : (a ++ b).Perm l) :
    eval t u l = eval t u a + eval t u b := by
  rw [← eval_append]; exact (h.symm.map _).sum_eq

theorem tail (n : ℕ) (hn : n ≤ 3 * L) (l : List Mon)
    (hw : mass l < R) (hi : ∀ x ∈ l, x.i < L ∧ n ≤ x.index)
    (hd : (R : ℤ) ^ (3 * L) ∣ encode l) :
    ∃ b : List Mon, (∀ x ∈ b, 3 ≤ x.j) ∧ ∀ t u : ℂ, eval t u l = eval t u b := by
  induction hn using Nat.decreasingInduction generalizing l with
  | self =>
    refine ⟨l, fun x hx ↦ ?_, fun _ _ ↦ rfl⟩
    obtain ⟨hx, he⟩ := hi x hx
    rw [← (index_exps hx).2]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < L)).mpr he
  | of_succ n hn ih =>
    let a := l.filter (fun x ↦ x.index == n)
    let b := l.filter (fun x ↦ !(x.index == n))
    have hp : (a ++ b).Perm l := List.filter_append_perm _ _
    have ha : ∀ x ∈ a, x.i < L ∧ x.index = n := by
      intro x hx
      obtain ⟨hx, he⟩ := List.mem_filter.mp hx
      exact ⟨(hi x hx).1, eq_of_beq he⟩
    have hb : ∀ x ∈ b, x.i < L ∧ n + 1 ≤ x.index := by
      intro x hx
      obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
      have hne' : x.index ≠ n := by simpa using! hne
      exact ⟨(hi x hx).1, (hi x hx).2.lt_of_ne hne'.symm⟩
    have hw' : mass a + mass b < R := by
      rw [← mass_append, show mass (a ++ b) = mass l from (hp.map _).sum_eq]; exact hw
    have enc : encode l = encode a + encode b := eval_append_perm _ _ hp
    rw [encode_level n a ha] at enc
    have he : (R : ℤ) ^ (n + 1) ∣ count a * (R : ℤ) ^ n := by
      rw [eq_sub_iff_add_eq.mpr enc.symm]
      exact dvd_sub ((pow_dvd_pow _ hn).trans hd)
        (dvd_encode _ _ (fun x hx ↦ (hb x hx).2))
    have hr : (R : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr R_pos.ne'
    rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ hr),
      ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at he
    have hc : count a = 0 := by
      rw [← Int.natAbs_eq_zero]
      have ha' := abs_count a
      by_contra h
      exact (lt_of_le_of_lt ha' (by omega : mass a < R)).not_ge
        (Nat.le_of_dvd (Nat.pos_of_ne_zero h) he)
    rw [enc, hc, zero_mul, zero_add] at hd
    obtain ⟨c, hc', he⟩ := ih b (by omega) hb hd
    refine ⟨c, hc', fun t u ↦ ?_⟩
    rw [eval_append_perm t u hp, eval_level t u n a ha, hc, Int.cast_zero, zero_mul, zero_add, he]

def Deep (f : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, ContDiff ℝ ω g ∧ ∀ x : ℝ, f x = (x : ℂ) ^ 3 * g x

theorem deep_zero : Deep (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ (mul_zero _).symm⟩

theorem Deep.add {f g : ℝ → ℂ} (hf : Deep f) (hg : Deep g) :
    Deep (fun x ↦ f x + g x) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, he'⟩ := hg
  exact ⟨fun x ↦ u x + v x, hu.add hv, fun x ↦ by dsimp only; rw [mul_add, he, he']⟩

theorem Deep.mul_const {f : ℝ → ℂ} (hf : Deep f) (c : ℂ) :
    Deep (fun x ↦ f x * c) := by
  obtain ⟨u, hu, he⟩ := hf
  exact ⟨fun x ↦ u x * c, hu.mul contDiff_const, fun x ↦ by dsimp only; rw [he, mul_assoc]⟩

theorem deep_eval (l : List Mon) (h : ∀ x ∈ l, 3 ≤ x.j) (t : ℂ) :
    Deep (fun u : ℝ ↦ eval t (u / 2) l) := by
  induction l with
  | nil => exact deep_zero
  | cons x l ih =>
    simp only [eval_cons]
    refine Deep.add ?_ (ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h x (by simp))
    refine ⟨(fun u ↦ (x.c : ℂ) * t ^ x.i / 8 * ((u : ℂ) / 2) ^ k),
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.div_const _).pow k), fun u ↦ ?_⟩
    dsimp only
    rw [Mon.eval, hk, pow_add]
    karith

/-! ## Register arithmetic

The first four fields are computed. The other fields are deferred.
The represented polynomial is `terms` divided by 2^`den`. `val`
is a residue for the *numerator only*. We'll specify semantics by
`Code.value`, *not* the residue.
-/

structure Code where
  val : ℕ
  wt : ℕ
  deg : ℕ
  den : ℕ
  terms : List Mon
  residue : (val : ℤ) ≡ encode terms [ZMOD M]
  bound : Bound terms deg
  size : mass terms = wt

theorem cast_mod (n : ℕ) : ((n.mod M : ℕ) : ℤ) ≡ n [ZMOD M] := by
  change ↑(n % M) ≡ _ [ZMOD M]
  rw [Int.natCast_mod]
  exact Int.mod_modEq _ _

theorem cast_neg (n : ℕ) : ((M.sub (n.mod M) : ℕ) : ℤ) ≡ -(n : ℤ) [ZMOD M] := by
  change ↑(M - n % M) ≡ _ [ZMOD M]
  rw [Int.ofNat_sub (Nat.mod_lt n M_pos).le]
  have he : (M : ℤ) ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
  exact (he.sub (cast_mod n)).trans (by rw [zero_sub])

namespace Code

def num (n : ℕ) : Code :=
  ⟨n, n, 0, 0, [⟨n, 0, 0⟩], by simp [encode, Mon.eval], by simp [Bound], by simp⟩

def t : Code :=
  ⟨R, 1, 1, 0, [⟨1, 1, 0⟩], by simp [encode, Mon.eval], by simp [Bound], by simp⟩

def u : Code :=
  ⟨R ^ L, 1, 0, 0, [⟨1, 0, 1⟩], by simp [encode, Mon.eval], by simp [Bound], by simp⟩

def half (x : Code) : Code := { x with den := x.den.add 1 }

def neg (x : Code) : Code :=
  ⟨M.sub (x.val.mod M), x.wt, x.deg, x.den, scale (-1) x.terms, by
    simp only [encode, eval_scale, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact (cast_neg _).trans x.residue.neg,
    x.bound.scale _, by rw [mass_scale, x.size]; exact one_mul _⟩

def times (x y : Code) : Code :=
  ⟨(x.val.mul y.val).mod M, x.wt.mul y.wt, x.deg.add y.deg, x.den.add y.den,
    prod x.terms y.terms, by
    apply (cast_mod (x.val * y.val)).trans
    rw [Int.natCast_mul, encode, eval_prod]
    exact x.residue.mul y.residue,
    x.bound.prod y.bound, by rw [mass_prod, x.size, y.size]; rfl⟩

def mx (a b : ℕ) := a.add (b.sub a)

theorem mx_max (a b) : mx a b = max a b := by change a + (b - a) = _; omega

def liftTerms (x : Code) (n : ℕ) := scale (2 ^ n) x.terms

theorem bound_liftTerms (x : Code) (n) : Bound (liftTerms x n) x.deg := x.bound.scale _

theorem mass_liftTerms (x : Code) (n) : mass (liftTerms x n) = x.wt <<< n := by
  rw [liftTerms, mass_scale, Int.natAbs_pow, x.size, Nat.shiftLeft_eq, mul_comm]; rfl

theorem encode_liftTerms (x : Code) (n) :
    ((x.val <<< n : ℕ) : ℤ) ≡ encode (liftTerms x n) [ZMOD M] := by
  rw [encode, liftTerms, eval_scale, Int.cast_id, Nat.shiftLeft_eq, mul_comm x.val,
    Int.natCast_mul, Int.natCast_pow]
  exact (Int.ModEq.refl _).mul x.residue

def addRaw (x y : Code) : Code :=
  let a := y.den.sub x.den
  let b := x.den.sub y.den
  ⟨((x.val.shiftLeft a).add (y.val.shiftLeft b)).mod M,
    (x.wt.shiftLeft a).add (y.wt.shiftLeft b),
    mx x.deg y.deg, mx x.den y.den,
    liftTerms x a ++ liftTerms y b,
    by
      apply (cast_mod ((x.val <<< a) + (y.val <<< b))).trans
      rw [Int.natCast_add, encode, eval_append]
      exact (x.encode_liftTerms a).add (y.encode_liftTerms b),
    by
      rw [mx_max]
      exact ((x.bound_liftTerms _).mono (le_max_left ..)).append
        ((y.bound_liftTerms _).mono (le_max_right ..)),
    by rw [mass_append, mass_liftTerms, mass_liftTerms]; rfl⟩

def check (x : Code) := x.wt < R && x.deg < L && Nat.beq (x.val.mod M) 0

variable (p q : ℂ)

def value (x : Code) := eval p q x.terms / 2 ^ x.den

theorem value_num (n) : value p q (num n) = n := by simp [value, num, Mon.eval]
theorem value_t : value p q t = p := by simp [value, t, Mon.eval]
theorem value_u : value p q u = q := by simp [value, u, Mon.eval]

theorem value_half (x) : value p q (half x) = value p q x / 2 := by
  change _ / 2 ^ (x.den + 1) = _
  rw [pow_succ, ← div_div]
  rfl

theorem value_neg (x) : value p q (neg x) = -value p q x := by
  simp [value, neg, eval_scale, neg_div]

theorem value_times (x y) :
    value p q (times x y) = value p q x * value p q y := by
  change eval p q (prod x.terms y.terms) / 2 ^ (x.den + y.den) = _
  rw [eval_prod, pow_add, ← div_mul_div_comm]
  rfl

theorem lift_value (x : Code) (a : ℕ) (n : ℕ) (hn : n = a + x.den) :
    eval p q (liftTerms x a) / 2 ^ n = value p q x := by
  rw [liftTerms, eval_scale, Int.cast_pow, Int.cast_ofNat, hn, pow_add,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]
  rfl

theorem value_addRaw (x y) :
    value p q (addRaw x y) = value p q x + value p q y := by
  change eval p q (liftTerms x (y.den - x.den) ++ liftTerms y (x.den - y.den)) /
    2 ^ mx x.den y.den = _
  rw [eval_append, add_div, mx_max, lift_value, lift_value] <;> omega

theorem deep {x : Code} (hx : x.check = true) :
    Deep (fun z : ℝ ↦ value p (z / 2) x) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hx
  have hw : mass x.terms < R := x.size.symm ▸ hx.1.1
  have hv : x.val % M = 0 := Nat.eq_of_beq_eq_true hx.2
  have hd : (R : ℤ) ^ (3 * L) ∣ encode x.terms := by
    rw [← Int.natCast_pow, ← M, ← Int.modEq_zero_iff_dvd]
    have h := (cast_mod x.val).trans x.residue
    change Int.ModEq _ ↑(x.val % M) _ at h
    rw [hv, Int.natCast_zero] at h
    exact h.symm
  obtain ⟨b, hb, he⟩ := tail 0 (Nat.zero_le _) x.terms hw
    (fun a ha ↦ ⟨lt_of_le_of_lt (x.bound a ha) hx.1.2, Nat.zero_le _⟩) hd
  simp only [value, he, div_eq_mul_inv _ ((2 : ℂ) ^ x.den)]
  exact (deep_eval b hb p).mul_const _

end Code

/-! ## Complex wrapper

Enough precision for this calculation: no general mixed complex
values. Also use the zero tag so we are insensitive to a zero
occurring where e.g. a pure imaginary value is expected.
-/

inductive Z
  | zero
  | real (x : Code)
  | imag (x : Code)
  | unknown

namespace Z

def add : Z → Z → Z
  | .zero, y => y
  | x, .zero => x
  | .real x, .real y => .real (x.addRaw y)
  | .imag x, .imag y => .imag (x.addRaw y)
  | _, _ => .unknown

def mul : Z → Z → Z
  | .zero, _ | _, .zero => .zero
  | .real x, .real y => .real (x.times y)
  | .imag x, .imag y => .real (x.times y).neg
  | .real x, .imag y | .imag x, .real y => .imag (x.times y)
  | _, _ => .unknown

def map (f : Code → Code) : Z → Z
  | .zero => .zero
  | .real x => .real (f x)
  | .imag x => .imag (f x)
  | .unknown => .unknown

instance : Add Z := ⟨add⟩
instance : Neg Z := ⟨map Code.neg⟩
instance : Sub Z := ⟨fun x y ↦ x + -y⟩
instance : Mul Z := ⟨mul⟩

def num (n : ℕ) := bif n == 0 then zero else real (.num n)

instance {n : ℕ} : OfNat Z n := ⟨num n⟩

def ii := imag (.num 1)
def t := real .t
def u := real .u
def sq (x : Z) := x * x
def half := map Code.half

def check : Z → Bool
  | .zero => true
  | .real x | .imag x => x.check
  | .unknown => false

end Z

/-- Semantic environment. Allows changing sign convention on i. -/
structure Env where
  p : ℂ
  q : ℂ
  i : ℂ
  isq : i ^ 2 = -1

def Rel (d : Env) : Z → ℂ → Prop
  | .zero, z => z = 0
  | .real x, z => z = x.value d.p d.q
  | .imag x, z => z = x.value d.p d.q * d.i
  | .unknown, _ => True

namespace Rel

section

variable (d : Env)

theorem zero : Rel d 0 0 := rfl

theorem num (n : ℕ) : Rel d (Z.num n) n := by
  cases n with
  | zero => simpa using! zero d
  | succ n =>
    simp [Z.num, Rel, Code.value_num]

theorem one : Rel d 1 1 := by simpa using! num d 1

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Rel d (ofNat(n)) (ofNat(n)) :=
  num d _

theorem two : Rel d 2 2 := ofNat d 2

theorem ii : Rel d .ii d.i := by simp [Z.ii, Rel, Code.value_num]
theorem t : Rel d .t d.p := by simp [Z.t, Rel, Code.value_t]
theorem u : Rel d .u d.q := by simp [Z.u, Rel, Code.value_u]

end

section

variable {d : Env} {x y : Z} {z w : ℂ}

theorem congr (hx : Rel d x z) (h : z = w) : Rel d x w := h ▸ hx

theorem add (hx : Rel d x z) (hy : Rel d y w) :
    Rel d (x + y) (z + w) := by
  change Rel d (x.add y) _
  cases x <;> cases y <;> simp only [Z.add, Rel] at *
  all_goals simp [hx, hy, Code.value_addRaw, add_mul]

theorem neg (hx : Rel d x z) : Rel d (-x) (-z) := by
  change Rel d (x.map Code.neg) _
  cases x <;> simp only [Z.map, Rel] at *
  all_goals simp [hx, Code.value_neg, neg_mul]

theorem sub (hx : Rel d x z) (hy : Rel d y w) :
    Rel d (x - y) (z - w) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Rel d x z) (hy : Rel d y w) :
    Rel d (x * y) (z * w) := by
  change Rel d (x.mul y) _
  cases x <;> cases y <;> simp only [Z.mul, Rel] at *
  all_goals simp only [hx, hy, Code.value_neg, Code.value_times, mul_assoc, zero_mul, mul_zero]
  · rw [mul_comm d.i]
  · rw [mul_left_comm d.i, ← pow_two, d.isq]; karith

theorem sq (hx : Rel d x z) : Rel d x.sq (z ^ 2) := by rw [pow_two]; exact hx.mul hx

theorem half (hx : Rel d x z) : Rel d x.half (z / 2) := by
  cases x <;> simp only [Z.half, Z.map, Rel] at *
  all_goals rw [hx]
  · rw [zero_div]
  · rw [Code.value_half]
  · rw [Code.value_half]; karith

end

/-- If the code passes the low-zero test, it only represents functions
divisible by the cube of the variable (here locally around zero). -/
theorem deep (p i : ℂ) (hi : i ^ 2 = -1) (x : Z) (hx : x.check = true)
    (f : ℝ → ℂ) (hf : ∀ᶠ u in 𝓝 (0 : ℝ), Rel ⟨p, (u : ℝ) / 2, i, hi⟩ x (f u)) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ω g ∧ ∀ᶠ u in 𝓝 (0 : ℝ), f u = (u : ℂ) ^ 3 * g u := by
  obtain ⟨k, hk, he⟩ : ∃ k : ℝ → ℂ, Deep k ∧ f =ᶠ[𝓝 0] k := by
    cases x with
    | zero => exact ⟨_, deep_zero, hf⟩
    | real x => exact ⟨_, Code.deep p (x := x) hx, hf⟩
    | imag x => exact ⟨_, (Code.deep p (x := x) hx).mul_const i, hf⟩
    | unknown => cases hx
  obtain ⟨g, hg, heg⟩ := hk
  exact ⟨g, hg, he.mono (fun u hu ↦ hu.trans (heg u))⟩

end Rel

/-! ## Canonical calculation

Program for the cleared polynomial numerator in the criterion for
the plane-wave coefficients (`Formula.Check.criterion`). Correctness
proved separately. Tangential algebra follows `Formula`, but this
program uses packed arithmetic and inserts the factors for clearing
denominators as we go.
-/

namespace Program

abbrev V := Fin 3 → Z
abbrev Mat := Fin 3 → V
abbrev Con := Fin 3 → Mat

def vec (a b c : Z) : V :=
  fun i ↦ if i = 0 then a else if i = 1 then b else c

def cmink (x y : V) := -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2

def outer (x y : V) : Mat := fun i j ↦ x i * y j

def dy (x y : V) := outer x y + outer y x

def tr (A : Mat) := -(A 0 0) + A 1 1 + A 2 2

def ap (A : Mat) (x : V) : V := fun i ↦ cmink (A i) x

def mm (A B : Mat) : Mat := fun i j ↦ cmink (A i) (fun k ↦ B k j)

def dot (A B : Mat) := tr (mm A B)

def eta : Mat := fun i j ↦ if i = j then vec (-1) 1 1 i else 0

def conn (p : V) (A : Mat) : Con :=
  fun i j k ↦ (p i * A j k + p j * A i k - p k * A i j).half

def div (p : V) (C : Con) : Mat :=
  fun i j ↦ tr (C i) * p j - ap (C i) p j

def cross (C : Con) (A : Mat) : Con := fun i ↦ mm (C i) A

def quad (C D : Con) : Mat :=
  fun i j ↦ dot (D i) (C j) - ap (D i) (fun k ↦ tr (C k)) j

def step (p : V) (A : Mat) (C : Con) (B : Mat) (D : Con) :=
  quad C D + quad D C - div p (cross C B + cross D A)

def gauge (p : V) (A : Mat) := ap A p - (tr A).half • p

/-- Leg: polarization scaled by radial momentum cubed. -/
structure Leg where
  k : V
  b : Z
  A : Mat

def Leg.c (l : Leg) := conn l.k l.A

section

variable (l m : Leg)

def p := l.k + m.k
def b := l.b + m.b
def x := l.b * m.b
def q := cmink (p l m) (p l m) + (b l m).sq
def pole := q l m * (b l m).sq

def R := step (p l m) l.A l.c m.A m.c
def C := mm l.A m.A + mm m.A l.A

/- Each resolvent insertion costs a denominator `pole`. Prime
means the numerator with one such denominator cleared. -/

def resolvent (A : Mat) :=
  (b l m).sq • A + dy (p l m) (gauge (p l m) A)

def tau' := q l m * ((-(x l m).sq * dot l.A m.A).half)

def W' := resolvent l m ((-2 * x l m) • R l m + (x l m).sq • C l m)

/- From here till part, channel numerators scaled also by pole². -/

def W := pole l m • W' l m
def tau := pole l m * tau' l m

def U := resolvent l m
  ((2 : Z) • (W' l m - pole l m • R l m - tau' l m • eta))

def X := (pole l m).sq • (cross l.c m.A + cross m.c l.A)
def chU := conn (p l m) (U l m) - X l m
def chW := conn (p l m) (W l m) - x l m • X l m

def H₀ := (b l m).sq • U l m - (2 : Z) • W l m
def H₁ := (-b l m) • W l m

-- Take the pole as an argument so we don't need to swap that too

def mix (d : Z) := d.sq • (m.b.sq • mm l.A m.A)

def L₀ := H₀ l m - mix l m (pole l m) - mix m l (pole l m)
def L₁ := H₁ l m + l.b • mix l m (pole l m) + m.b • mix m l (pole l m)

def kinetic (h j : Mat) (t : Z) (o : Leg) :=
  o.b.sq.half • (mm h o.A + mm o.A j - t • o.A)

variable (n t : Leg)

def A := step (p l m + n.k) (U l m) (chU l m) n.A n.c + tau l m • n.A
def B := step (p l m + n.k) (W l m) (chW l m) n.A n.c
def Y₀ := kinetic (H₀ l m) (L₀ l m) (tau l m) n
def Y₁ := kinetic (H₁ l m) (L₁ l m) (-(b l m * tau l m)) n

def A₁ := (-(b l m + n.b)) • A l m n
def A₂ := (b l m * n.b) • A l m n + B l m n - Y₀ l m n
def A₃ := (-n.b) • B l m n - Y₁ l m n

def part (r : Z) :=
  let c₂ := -dot t.A (A₂ l m n - t.b • A₁ l m n)
  let c₃ := -dot t.A (A₃ l m n - t.b • A₂ l m n)
  let c₄ := t.b * dot t.A (A₃ l m n)
  2 * c₄ - r * c₃ + r.sq * c₂

def numerator (r : Z) :=
  let d := (pole l m).sq
  let e := (pole m n).sq
  let g := (pole l n).sq
  e * g * part l m n t r + g * d * part m n l t r + d * e * part l n m t r

def denom :=
  let k := l.b * m.b * n.b * t.b
  (pole l m).sq * (pole m n).sq * (pole l n).sq * (k * k.sq)

end

/- Canonical test inputs. The real quantities under square roots to
produce canonical legs appear without square roots at this stage,
because both momenta and polarization vectors are quadratic in the
spinor. All are polynomial in t and in half the fault. -/

def leg (o f : Bool) (a b c : Z) : Leg :=
  let k := vec (-a - b) (2 * c) 0
  let i := bif o ^^ f then -Z.ii else Z.ii
  let z := vec (-2 * c) (a + b) (i * (a - b))
  ⟨bif o then -k else k, bif o then -(a - b) else (a - b), outer z z⟩

abbrev Index := (Bool × Bool) × (Bool × Bool)

open Z (t u)

def canR := 1 + t.sq
def fault := 2 * u

section

variable (e : Index)

def row₁ := leg false e.1.1 (canR + u) 0 0
def row₂ := leg false e.1.2 0 (4 * canR - u) 0
def row₃ := leg true e.2.1 1 (4 * t.sq) (2 * t)
def row₄ := leg true e.2.2 t.sq 4 (-2 * t)

def multiplier := 2 * t.sq.sq * canR.sq

def pol : Z :=
  if e.1.1 = e.1.2 then
    if e.2 = e.1 then canR.sq.sq else 0
  else if e.2 = e.1 then 1
  else if e.2 = (!e.1.1, !e.1.2) then t.sq.sq.sq else 0

def turn : Z := if e.1.1 = e.1.2 then 9 else 25

def κ : Z := if e.1.1 = e.1.2 then 1 else 0

def target :=
  t.sq * (128 * canR.sq + fault * 24 * canR) +
  fault.sq * (4 * canR.sq - t.sq * (16 * κ e + 4 * turn e))

def residual :=
  multiplier * numerator (row₁ e) (row₂ e) (row₃ e) (row₄ e) fault -
  denom (row₁ e) (row₂ e) (row₃ e) (row₄ e) * pol e * target e

end

def both (f : Bool → Bool) := f false && f true

def all := both fun i ↦ both fun j ↦ both fun k ↦
  (residual ((false, i), j, k)).check

-- The checked computation (~seconds); give room for kernel reduction.

set_option maxHeartbeats 1000000 in
theorem all_eq : all = true := by decide +kernel

theorem of_both {f : Bool → Bool} (h : both f = true) (i : Bool) : f i = true := by
  rw [both, Bool.and_eq_true] at h
  cases i
  · exact h.1
  · exact h.2

theorem of_all (f : Index → Bool)
    (h : (both fun i ↦ both fun j ↦ both fun k ↦ f ((false, i), j, k)) = true)
    (e : Index) (he : e.1.1 = false) : f e = true := by
  rcases e with ⟨⟨i, j⟩, k, l⟩
  change i = false at he
  subst i
  exact of_both (of_both (of_both h j) k) l

theorem check (e : Index) (he : e.1.1 = false) :
    (residual e).check = true :=
  of_all (fun e ↦ (residual e).check) all_eq e he

end Program

end Pack
end

/-!
# Simulation

The relation `At d a x y` says that register x can represent result y,
in the evaluation environment d, **at scale a** (represent a • y).
So product multiplies scales and we can raise the scale by multiplying
by a register for the scale factor. We use pointwise extension for arrays.
-/

open scoped Extensions.Matrix

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Formula

namespace Simulation

open Pack hiding R

class Sem (X Y : Type) [Add X] [Neg X] [Sub X] [SMul Z X]
    [AddCommGroup Y] [Module ℂ Y] where
  holds : Env → X → Y → Prop
  add {d x y u v} : holds d x y → holds d u v → holds d (x + u) (y + v)
  neg {d x y} : holds d x y → holds d (-x) (-y)
  sub {d x y u v} : holds d x y → holds d u v → holds d (x - u) (y - v)
  smul {d x y u v} : Rel d x y → holds d u v → holds d (x • u) (y • v)

local instance : Sem Z ℂ where
  holds := Rel
  add := Rel.add
  neg := Rel.neg
  sub := Rel.sub
  smul := Rel.mul

variable {d : Env} {a b : ℂ}

variable {X Y : Type} [Add X] [Neg X] [Sub X] [SMul Z X]
    [AddCommGroup Y] [Module ℂ Y] [Sem X Y]

local instance {ι : Type} : Sem (ι → X) (ι → Y) where
  holds d x y := ∀ i, Sem.holds d (x i) (y i)
  add h g i := Sem.add (h i) (g i)
  neg h i := Sem.neg (h i)
  sub h g i := Sem.sub (h i) (g i)
  smul h g i := Sem.smul h (g i)

local instance : Sem Program.Mat (CM 3) :=
  inferInstanceAs (Sem Program.Mat (Fin 3 → CV 3))

def At (d : Env) (a : ℂ) (x : X) (y : Y) : Prop := Sem.holds d x (a • y)

namespace At

variable {x u : X} {y v : Y}

theorem conv (h : At d a x y) (e : a • y = b • v) : At d b x v := by
  unfold At at *
  exact e ▸ h

theorem scale (h : At d a x y) (e : a = b) : At d b x y := e ▸ h

theorem congr (h : At d a x y) (e : y = v) : At d a x v := e ▸ h

theorem add (h : At d a x y) (g : At d a u v) : At d a (x + u) (y + v) := by
  rw [At, smul_add]; exact Sem.add h g

theorem sub (h : At d a x y) (g : At d a u v) : At d a (x - u) (y - v) := by
  rw [At, smul_sub]; exact Sem.sub h g

theorem neg (h : At d a x y) : At d a (-x) (-y) := by
  rw [At, smul_neg]; exact Sem.neg h

variable {r s : Z} {z w : ℂ}

theorem rel (h : At d a r z) : Rel d r (a * z) := h

theorem unit : At d 1 r z ↔ Rel d r z := by
  change Rel d r (1 * z) ↔ _
  rw [one_mul]

theorem smul (h : At d a r z) (g : At d b x y) :
    At d (a * b) (r • x) (z • y) := by
  rw [At, mul_smul, smul_comm b z, ← mul_smul]
  exact Sem.smul h.rel g

theorem byOne (h : At d 1 r z) (g : At d b x y) : At d b (r • x) (z • y) :=
  (h.smul g).scale (one_mul _)

theorem mul (h : At d a r z) (g : At d b s w) : At d (a * b) (r * s) (z * w) :=
  h.smul g

theorem mul' (h : At d 1 r z) (g : At d b s w) : At d b (r * s) (z * w) :=
  h.byOne g

theorem pay (h : At d 1 r z) (g : At d b x y) :
    At d (z * b) (r • x) y := by
  rw [At, mul_smul]; exact Sem.smul (unit.mp h) g

theorem pay' (h : At d 1 r z) (g : At d b s w) : At d (z * b) (r * s) w := h.pay g

theorem sq (h : At d 1 r z) : At d 1 r.sq (z ^ 2) :=
  unit.mpr (unit.mp h).sq

theorem half (h : At d a r z) : At d a r.half (z / 2) :=
  h.rel.half.congr (mul_div_assoc ..)

section

variable (d)

theorem zero : At d 1 (0 : Z) (0 : ℂ) := unit.mpr (Rel.zero d)
theorem one : At d 1 (1 : Z) (1 : ℂ) := unit.mpr (Rel.one d)
theorem two : At d 1 (2 : Z) (2 : ℂ) := unit.mpr (Rel.two d)
theorem four : At d 1 (4 : Z) (4 : ℂ) := unit.mpr (Rel.ofNat d 4)

theorem num (n : ℕ) [n.AtLeastTwo] : At d 1 (ofNat(n) : Z) (ofNat(n) : ℂ) :=
  unit.mpr (Rel.ofNat d n)

end

theorem comm (h : At d (a * b) x y) : At d (b * a) x y := h.scale (mul_comm ..)

theorem one_mul (h : At d (1 * b) x y) : At d b x y := h.scale (_root_.one_mul _)

theorem mul_one (h : At d (a * 1) x y) : At d a x y := h.scale (_root_.mul_one _)

theorem pi {ι : Type} {w : ι → X} {z : ι → Y} :
    At d a w z ↔ ∀ i, At d a (w i) (z i) := Iff.rfl

theorem row {A : Program.Mat} {B : CM 3} :
    At d a A B ↔ ∀ i, At d a (A i) (B i) := Iff.rfl

theorem entry {A : Program.Mat} {B : CM 3} :
    At d a A B ↔ ∀ i j, At d a (A i j) (B i j) := Iff.rfl

/-! ## Programs for tangential tensors -/

variable {p q : Program.V} {p' q' : CV 3} {A B : Program.Mat} {A' B' : CM 3}
    {C D : Program.Con} {C' D' : Con}

theorem cmink (hp : At d a p p') (hq : At d b q q') :
    At d (a * b) (Program.cmink p q) (cmink p' q') := by
  have h i := (pi.mp hp i).mul (pi.mp hq i)
  rw [cmink_def]
  exact ((h 0).neg.add (h 1)).add (h 2)

theorem outer (hp : At d a p p') (hq : At d b q q') :
    At d (a * b) (Program.outer p q) (vecMulVec p' q') :=
  entry.mpr fun i j ↦ (pi.mp hp i).mul (pi.mp hq j)

theorem dy (hp : At d a p p') (hq : At d b q q') :
    At d (a * b) (Program.dy p q) (dy p' q') :=
  (hp.outer hq).add (hq.outer hp).comm

theorem tr (h : At d a A A') : At d a (Program.tr A) (tr A') := by
  have hi i := entry.mp h i i
  simp only [Plane.tr, Matrix.trace, Fin.sum_univ_three, ceta3, Matrix.diag_apply, diagonal_mul,
    arr3_0, arr3_1, arr3_2, neg_one_mul, _root_.one_mul]
  exact ((hi 0).neg.add (hi 1)).add (hi 2)

theorem ap (h : At d a A A') (hp : At d b p p') :
    At d (a * b) (Program.ap A p) (ap A' p') :=
  pi.mpr fun i ↦ (row.mp h i).cmink hp

theorem mm (h : At d a A A') (g : At d b B B') :
    At d (a * b) (Program.mm A B) (mm A' B') := by
  rw [Formula.mm, mul_assoc, entry]
  exact fun i j ↦ (row.mp h i).cmink (pi.mpr (fun k ↦ entry.mp g k j))

theorem dot (h : At d a A A') (g : At d b B B') :
    At d (a * b) (Program.dot A B) (dot A' B') := (h.mm g).tr

theorem vec {m : Z} {c : ℂ} (h : At d a r z) (g : At d a s w) (e : At d a m c) :
    At d a (Program.vec r s m) (arr3 z w c) := by
  apply pi.mpr; intro i; fin_cases i
  · exact h
  · exact g
  · exact e

theorem eta (d : Env) : At d 1 Program.eta ceta3 := by
  apply entry.mpr; intro i j
  simp only [Program.eta, ceta3, diagonal_apply]
  split
  · exact pi.mp (vec (one d).neg (one d) (one d)) i
  · exact zero d

theorem conn (hp : At d 1 p p') (h : At d b A A') :
    At d b (Program.conn p A) (conn p' A') := by
  have hm i j k := (pi.mp hp i).mul' (entry.mp h j k)
  exact pi.mpr fun i ↦ entry.mpr fun j k ↦
    (((hm i j k).add (hm j i k)).sub (hm k i j)).half

theorem div (hp : At d 1 p p') (h : At d a C C') :
    At d a (Program.div p C) (div p' C') :=
  entry.mpr fun i j ↦
    (((pi.mp h i).tr.mul (pi.mp hp j)).sub (pi.mp ((pi.mp h i).ap hp) j)).mul_one

theorem cross (h : At d a C C') (g : At d b A A') :
    At d (a * b) (Program.cross C A) (cross C' A') :=
  pi.mpr fun i ↦ (pi.mp h i).mm g

theorem quad (h : At d a C C') (g : At d b D D') :
    At d (a * b) (Program.quad C D) (quad C' D') :=
  entry.mpr fun i j ↦
    (((pi.mp g i).dot (pi.mp h j)).sub
      (pi.mp ((pi.mp g i).ap (pi.mpr (fun k ↦ (pi.mp h k).tr))) j)).comm

theorem step (hp : At d 1 p p')
    (ha : At d a A A') (hc : At d a C C') (hb : At d b B B') (hd : At d b D D') :
    At d (a * b) (Program.step p A C B D) (step p' A' C' B' D') :=
  ((hc.quad hd).add (hd.quad hc).comm).sub
    (hp.div ((hc.cross hb).add (hd.cross ha).comm))

theorem gauge (hp : At d 1 p p') (h : At d a A A') :
    At d a (Program.gauge p A) (gauge p' A') :=
  ((h.ap hp).sub (h.tr.half.smul hp)).mul_one

end At

/-! ## Lifting the formulas

Leg polarizations are represented at their leg scale (cube of the
radial momentum). Terms multilinear in several legs run at the product
scale. For each application of the resolvent we get additionally a
factor of `pole` in that channel, clearing a denominator. We normalize
to the second power in all channels to get to the whole common
denominator at the end.
-/

structure Match (d : Env) (l : Program.Leg) (v : Leg) : Prop where
  k : At d 1 l.k (k v)
  b : At d 1 l.b v.b
  A : At d (v.b ^ 3) l.A v.A

def twoLeg (l m : Leg) := l.b ^ 3 * m.b ^ 3
def light (l m : Leg) := pole l m * twoLeg l m
def heavy (l m : Leg) := pole l m ^ 2 * twoLeg l m
def threeLeg (l m n : Leg) := heavy l m * n.b ^ 3
def fourLeg (l m n t : Leg) := t.b ^ 3 * threeLeg l m n

theorem via_light (l m : Leg) : pole l m * light l m = heavy l m := by
  rw [light, ← mul_assoc, ← pow_two]; rfl

namespace Match

section

variable {l m : Program.Leg} {v w : Leg} (hl : Match d l v) (hm : Match d m w)
include hl

theorem c : At d (v.b ^ 3) l.c (c v) := hl.k.conn hl.A

include hm

theorem p : At d 1 (Program.p l m) (p v w) := hl.k.add hm.k

theorem radius : At d 1 (Program.b l m) (Formula.b v w) := hl.b.add hm.b

theorem x : At d 1 (Program.x l m) (x v w) := hl.b.mul' hm.b

theorem q : At d 1 (Program.q l m) (q v w) :=
  (((hl.p hm).cmink (hl.p hm)).one_mul).add (hl.radius hm).sq

theorem codePole : At d 1 (Program.pole l m) (pole v w) :=
  (hl.q hm).mul' (hl.radius hm).sq

theorem R : At d (twoLeg v w) (Program.R l m) (R v w) :=
  (hl.p hm).step hl.A hl.c hm.A hm.c

theorem C : At d (twoLeg v w) (Program.C l m) (C v w) :=
  (hl.A.mm hm.A).add (hm.A.mm hl.A).comm

theorem crossX : At d (heavy v w) (Program.X l m) (Formula.X v w) :=
  (hl.codePole hm).sq.pay ((hl.c.cross hm.A).add (hm.c.cross hl.A).comm)

theorem mix : At d (heavy v w) (Program.mix l m (Program.pole l m)) (mix v w) :=
  (hl.codePole hm).sq.pay (hm.b.sq.byOne (hl.A.mm hm.A))

theorem mix_swap : At d (heavy v w) (Program.mix m l (Program.pole l m)) (Formula.mix w v) :=
  (hl.codePole hm).sq.pay (hl.b.sq.byOne (hm.A.mm hl.A).comm)

variable (hc : Compatible v w)
include hc

theorem resolvent {A : Program.Mat} {B : CM 3} (h : At d a A B) :
    At d (pole v w * a) (Program.resolvent l m A) (resolvent v w B) := by
  have hp := hl.p hm
  apply (((hl.radius hm).sq.byOne h).add (hp.dy (hp.gauge h)).one_mul).conv
  rw [mul_comm _ a, mul_smul, Formula.resolvent, ← pole, smul_inv_smul₀]
  exact (pole_ne ..).mpr hc

theorem tau' : At d (light v w) (Program.tau' l m) (tau v w) := by
  apply ((hl.q hm).mul' ((hl.x hm).sq.neg.mul' (hl.A.dot hm.A)).half).conv
  rw [light, smul_eq_mul, smul_eq_mul, pole, mul_comm _ (twoLeg ..), mul_assoc (twoLeg ..),
    mul_assoc (Formula.q v w), eq_tau hc]
  rfl

theorem tau : At d (heavy v w) (Program.tau l m) (tau v w) :=
  ((hl.codePole hm).pay' (hl.tau' hm hc)).scale (via_light ..)

theorem W' : At d (light v w) (Program.W' l m) (W v w) :=
  hl.resolvent hm hc ((((At.two d).neg.mul' (hl.x hm)).byOne (hl.R hm)).add
    ((hl.x hm).sq.byOne (hl.C hm)))

theorem W : At d (heavy v w) (Program.W l m) (W v w) :=
  ((hl.codePole hm).pay (hl.W' hm hc)).scale (via_light ..)

theorem U : At d (heavy v w) (Program.U l m) (U v w) := by
  have hr := (hl.codePole hm).pay (hl.R hm)
  have ht := ((hl.tau' hm hc).smul (At.eta d)).mul_one
  have hs := (At.two d).byOne (((hl.W' hm hc).sub hr).sub ht)
  exact (hl.resolvent hm hc hs).scale (via_light ..)

theorem chU : At d (heavy v w) (Program.chU l m) (chU v w) :=
  ((hl.p hm).conn (hl.U hm hc)).sub (hl.crossX hm)

theorem chW : At d (heavy v w) (Program.chW l m) (chW v w) :=
  ((hl.p hm).conn (hl.W hm hc)).sub ((hl.x hm).byOne (hl.crossX hm))

theorem H₀ : At d (heavy v w) (Program.H₀ l m) (H₀ v w) :=
  ((hl.radius hm).sq.byOne (hl.U hm hc)).sub ((At.two d).byOne (hl.W hm hc))

theorem H₁ : At d (heavy v w) (Program.H₁ l m) (H₁ v w) :=
  (hl.radius hm).neg.byOne (hl.W hm hc)

theorem L₀ : At d (heavy v w) (Program.L₀ l m) (L₀ v w) :=
  ((hl.H₀ hm hc).sub (hl.mix hm)).sub (hl.mix_swap hm)

theorem L₁ : At d (heavy v w) (Program.L₁ l m) (L₁ v w) :=
  ((hl.H₁ hm hc).add (hl.b.byOne (hl.mix hm))).add (hm.b.byOne (hl.mix_swap hm))

variable {n : Program.Leg} {u : Leg} (hn : Match d n u)
include hn

omit hl hm hc in
theorem kinetic {A B : Program.Mat} {M N : CM 3} {c : Z} {z : ℂ}
    (h : At d a A M) (g : At d a B N) (e : At d a c z) :
    At d (a * u.b ^ 3) (Program.kinetic A B c n) (kinetic M N z u) :=
  hn.b.sq.half.byOne
    (((h.mm hn.A).add (hn.A.mm g).comm).sub (e.smul hn.A))

theorem termA : At d (threeLeg v w u) (Program.A l m n) (Formula.A v w u) :=
  (((hl.p hm).add hn.k).step (hl.U hm hc) (hl.chU hm hc) hn.A hn.c).add
    ((hl.tau hm hc).smul hn.A)

theorem termB : At d (threeLeg v w u) (Program.B l m n) (Formula.B v w u) :=
  ((hl.p hm).add hn.k).step (hl.W hm hc) (hl.chW hm hc) hn.A hn.c

theorem Y₀ : At d (threeLeg v w u) (Program.Y₀ l m n) (Y₀ v w u) :=
  hn.kinetic (hl.H₀ hm hc) (hl.L₀ hm hc) (hl.tau hm hc)

theorem Y₁ : At d (threeLeg v w u) (Program.Y₁ l m n) (Y₁ v w u) :=
  hn.kinetic (hl.H₁ hm hc) (hl.L₁ hm hc) ((hl.radius hm).mul' (hl.tau hm hc)).neg

theorem A₁ : At d (threeLeg v w u) (Program.A₁ l m n) (A₁ v w u) :=
  ((hl.radius hm).add hn.b).neg.byOne (hl.termA hm hc hn)

theorem A₂ : At d (threeLeg v w u) (Program.A₂ l m n) (A₂ v w u) :=
  ((((hl.radius hm).mul' hn.b).byOne (hl.termA hm hc hn)).add (hl.termB hm hc hn)).sub
    (hl.Y₀ hm hc hn)

theorem A₃ : At d (threeLeg v w u) (Program.A₃ l m n) (A₃ v w u) :=
  (hn.b.neg.byOne (hl.termB hm hc hn)).sub (hl.Y₁ hm hc hn)

variable {t : Program.Leg} {z : Leg} (ht : Match d t z)
include ht

theorem part {c : Z} {r : ℝ} (h : At d 1 c (r : ℂ)) :
    At d (fourLeg v w u z) (Program.part l m n t c)
      (Check.combo (part v w u z) r) := by
  have h₁ := hl.A₁ hm hc hn
  have h₂ := hl.A₂ hm hc hn
  have h₃ := hl.A₃ hm hc hn
  have hc₂ := (ht.A.dot (h₂.sub (ht.b.byOne h₁))).neg
  have hc₃ := (ht.A.dot (h₃.sub (ht.b.byOne h₂))).neg
  have hc₄ := ht.b.mul' (ht.A.dot h₃)
  exact (((At.two d).mul' hc₄).sub (h.mul' hc₃)).add (h.sq.mul' hc₂)

omit hc in
theorem codeDenom : At d 1 (Program.denom l m n t) (denom v w u z) := by
  have hp := (hl.codePole hm).sq
  have hq := (hm.codePole hn).sq
  have hs := (hl.codePole hn).sq
  have he := ((hl.b.mul' hm.b).mul' hn.b).mul' ht.b
  rw [denom, pow_succ' _ 2]
  exact ((hp.mul' hq).mul' hs).mul' (he.mul' he.sq)

omit hl hm hc hn ht in
theorem scale_left :
    pole w u ^ 2 * pole v u ^ 2 * fourLeg v w u z = denom v w u z := by
  unfold fourLeg threeLeg heavy twoLeg denom
  karith

omit hl hm hc hn ht in
theorem scale_mid :
    pole v u ^ 2 * pole v w ^ 2 * fourLeg w u v z = denom v w u z := by
  unfold fourLeg threeLeg heavy twoLeg denom
  karith

omit hl hm hc hn ht in
theorem scale_right :
    pole v w ^ 2 * pole w u ^ 2 * fourLeg v u w z = denom v w u z := by
  unfold fourLeg threeLeg heavy twoLeg denom
  karith

omit hc in
theorem numerator (hg : Regular v w u z)
    {c : Z} {r : ℝ} (h : At d 1 c (r : ℂ)) :
    At d (denom v w u z) (Program.numerator l m n t c)
      (Check.combo (weight v w u z) r) := by
  have hp := (hl.codePole hm).sq
  have hq := (hm.codePole hn).sq
  have hs := (hl.codePole hn).sq
  have ha := ((hq.mul' hs).pay' (hl.part hm hg.lm hn ht h)).scale scale_left
  have hb := ((hs.mul' hp).pay' (hm.part hn hg.mn hl ht h)).scale scale_mid
  have hi := ((hp.mul' hq).pay' (hl.part hn hg.ln hm ht h)).scale scale_right
  refine ((ha.add hb).add hi).congr ?_
  unfold Check.combo weight; karith

end
end Match

/-! ## Canonical inputs

An input column is u m + v n. In the momentum and polarization vector
only u², v², uv occur. Thus no need to compute any square roots in the
packing test for this frame.

We allow switching all flip bits in the program, simultaneously switching
the imaginary unit (so that polarizations stay the same). This savings
in the number of configurations is because of a conjugation symmetry.
-/

open Can hiding h
open Complex (I)

theorem i_sq (e : Bool) : negate e I ^ 2 = -1 := by cases e <;> simp

section

variable (o f : Bool) (u v : ℝ)

theorem asSpin_axisCol :
    Spin.asSpin (mirror f (axisCol u v)) =
    arr2 (u + v : ℂ) (negate f I * (u - v : ℂ)) := by
  cases f <;> funext i <;> fin_cases i <;> apply Complex.ext <;>
    simp [axisCol_eq, Spin.asSpin, mirror_true, Spin.flip]

theorem zz_axisCol :
    zz (mirror f (axisCol u v)) =
    arr3 (-2 * (u * v : ℂ)) ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)
      (negate f I * ((u : ℂ) ^ 2 - (v : ℂ) ^ 2)) := by
  apply ext3
  all_goals
    simp only [zz, asSpin_axisCol, polar, arr3_0, arr3_1, arr3_2, arr2_0, arr2_1]
    karith [i_sq f * (u - v : ℂ) ^ 2]

theorem k_axisCol : k (plane o f (axisCol u v)) =
    negate o (arr3 (-(u : ℂ) ^ 2 - (v : ℂ) ^ 2) (2 * (u * v : ℂ)) 0) := by
  have h : vec (tang (axisCol u v)) =
      arr3 (-(u : ℂ) ^ 2 - (v : ℂ) ^ 2) (2 * (u * v : ℂ)) 0 := by
    apply ext3 <;> simp [vec, tang_axisCol, mul_assoc]
  rw [k, plane_k, ← h]
  cases o
  · rfl
  · exact lin_vec.map_neg _

theorem b_axisCol : (plane o f (axisCol u v)).b =
    negate o ((u : ℂ) ^ 2 - (v : ℂ) ^ 2) := by
  rw [plane_b, rad_axisCol]
  cases o <;> simp

theorem At.negate {r : X} {z : Y} (hr : At d a r z) :
    At d a (bif o then -r else r) (negate o z) := by
  cases o
  · exact hr
  · exact hr.neg

theorem at_imag (j : Bool) (hi : d.i = negate j I) :
    At d 1 (bif o ^^ (f ^^ j) then -Z.ii else Z.ii) (negate (f ^^ o) I) := by
  have h := (At.unit.mpr (Rel.ii d)).congr hi
  apply (h.negate (o ^^ (f ^^ j))).congr
  cases o <;> cases f <;> cases j <;> simp

theorem match_leg (j : Bool) (hi : d.i = negate j I)
    {r s t : Z} (hu : At d 1 r ((u : ℂ) ^ 2)) (hv : At d 1 s ((v : ℂ) ^ 2))
    (hx : At d 1 t (u * v : ℂ))
    (hn : (plane o f (axisCol u v)).b ≠ 0) :
    Match d (Program.leg o (f ^^ j) r s t) (plane o f (axisCol u v)) where
  k := by
    rw [k_axisCol]
    exact (At.vec (hu.neg.sub hv) ((At.two d).mul' hx) (At.zero d)).negate o
  b := by
    rw [b_axisCol]
    exact (hu.sub hv).negate o
  A := by
    have hiz := (at_imag o f j hi).mul' (hu.sub hv)
    have hz := At.vec ((At.two d).neg.mul' hx) (hu.add hv) hiz
    refine (hz.outer hz).one_mul.conv ?_
    rw [one_smul, plane_A, smul_inv_smul₀ (pow_ne_zero _ hn), zsq, zz_axisCol]

end

def env (t B : ℝ) (j : Bool) : Env := ⟨t, B / 2, negate j I, i_sq j⟩

def toggle (e : Branch) (j : Bool) : Branch :=
  ((e.1.1 ^^ j, e.1.2 ^^ j), e.2.1 ^^ j, e.2.2 ^^ j)

theorem toggle_first (e : Branch) : (toggle e e.1.1).1.1 = false := by simp [toggle]

section

variable (t B : ℝ) (j : Bool)

theorem at_t : At (env t B j) 1 Z.t (t : ℂ) := At.unit.mpr (Rel.t _)

theorem at_u : At (env t B j) 1 Z.u ((B : ℂ) / 2) := At.unit.mpr (Rel.u _)

theorem at_fault : At (env t B j) 1 Program.fault (B : ℂ) :=
  ((At.two _).mul' (at_u t B j)).congr (by karith)

theorem at_canR : At (env t B j) 1 Program.canR (canR t : ℂ) := by
  unfold canR; push_cast
  exact (At.one _).add (at_t t B j).sq

variable (e : Branch)

theorem match₁ (ha : 0 ≤ aSq t B) (hn : (row₁ e (canonical t B)).b ≠ 0) :
    Match (env t B j) (Program.row₁ (toggle e j)) (row₁ e (canonical t B)) := by
  rw [via_axisCol] at hn ⊢
  refine match_leg _ _ _ _ j rfl ?_ ?_ ?_ hn
  · rw [← Complex.ofReal_pow, Real.sq_sqrt ha, aSq]
    push_cast
    exact (at_canR t B j).add (at_u t B j)
  · simpa using At.zero _
  · simpa using At.zero _

theorem match₂ (hb : 0 ≤ bSq t B) (hn : (row₂ e (canonical t B)).b ≠ 0) :
    Match (env t B j) (Program.row₂ (toggle e j)) (row₂ e (canonical t B)) := by
  rw [via_axisCol] at hn ⊢
  refine match_leg _ _ _ _ j rfl ?_ ?_ ?_ hn
  · simpa using At.zero _
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hb, bSq]
    push_cast
    exact ((At.four _).mul' (at_canR t B j)).sub (at_u t B j)
  · simpa using At.zero _

theorem match₃ (hn : (row₃ e (canonical t B)).b ≠ 0) :
    Match (env t B j) (Program.row₃ (toggle e j)) (row₃ e (canonical t B)) := by
  rw [via_axisCol] at hn ⊢
  refine match_leg _ _ _ _ j rfl ?_ ?_ ?_ hn
  · simpa using At.one _
  · push_cast
    exact ((At.four _).mul' (at_t t B j).sq).congr (by karith)
  · push_cast
    simpa using (At.two _).mul' (at_t t B j)

theorem match₄ (hn : (row₄ e (canonical t B)).b ≠ 0) :
    Match (env t B j) (Program.row₄ (toggle e j)) (row₄ e (canonical t B)) := by
  rw [via_axisCol] at hn ⊢
  refine match_leg _ _ _ _ j rfl ?_ ?_ ?_ hn
  · push_cast
    simpa using (at_t t B j).sq
  · push_cast
    exact (At.four _).congr (by karith)
  · push_cast
    exact ((At.two _).neg.mul' (at_t t B j)).congr (by karith)

theorem at_multiplier :
    At (env t B j) 1 Program.multiplier (Check.multiplier t : ℂ) := by
  unfold Check.multiplier
  push_cast
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  exact ((At.two _).mul' (at_t t B j).sq.sq).mul' (at_canR t B j).sq

theorem eq1 : (toggle e j).1.1 = (toggle e j).1.2 ↔ e.1.1 = e.1.2 := by
  cases j <;> simp [toggle]

theorem eq2 : (toggle e j).2 = (toggle e j).1 ↔ e.2 = e.1 := by
  cases j <;> simp [toggle, Prod.ext_iff]

theorem eq3 :
    (toggle e j).2 = (!(toggle e j).1.1, !(toggle e j).1.2) ↔ e.2 = signsCompl e.1 := by
  cases j <;> simp [toggle, Prod.ext_iff, signsCompl]

theorem at_pol :
    At (env t B j) 1 (Program.pol (toggle e j)) (Check.pol t e : ℂ) := by
  unfold Program.pol Check.pol
  simp only [eq1, eq2, eq3]
  split_ifs
  · push_cast
    exact (at_canR t B j).sq.sq.congr (by karith)
  · simpa using At.zero _
  · simpa using At.one _
  · push_cast
    exact (at_t t B j).sq.sq.sq.congr (by karith)
  · simpa using At.zero _

theorem at_turn :
    At (env t B j) 1 (Program.turn (toggle e j)) (Check.turn e : ℂ) := by
  simp only [Program.turn, Check.turn, eq1]
  split
  · push_cast; exact At.num _ 9
  · push_cast; exact At.num _ 25

theorem at_κ :
    At (env t B j) 1 (Program.κ (toggle e j)) (κ e : ℂ) := by
  simp only [Program.κ, κ, eq1]
  split
  · simpa using At.one _
  · simpa using At.zero _

theorem at_target :
    At (env t B j) 1 (Program.target (toggle e j)) (Check.target t e B : ℂ) := by
  have ht := (at_t t B j).sq
  have hb := at_fault t B j
  have hr := at_canR t B j
  have hi := ((At.num _ 16).mul' (at_κ t B j e)).add ((At.four _).mul' (at_turn t B j e))
  unfold Check.target
  push_cast
  exact (ht.mul' (((At.num _ 128).mul' hr.sq).add ((hb.mul' (At.num _ 24)).mul' hr))).add
    (hb.sq.mul' (((At.four _).mul' hr.sq).sub (ht.mul' hi)))

theorem residual (ha : 0 ≤ aSq t B) (hb : 0 ≤ bSq t B) (hh : canonical t B ∈ domain) :
    Rel (env t B j) (Program.residual (toggle e j)) (Check.residual t e B) := by
  have hg := (domain_iff e _).mp hh
  have hl := match₁ t B j e ha hg.first
  have hm := match₂ t B j e hb hg.second
  have hn := match₃ t B j e hg.third
  have ht := match₄ t B j e hg.fourth
  have hx := (hl.numerator hm hn ht hg (at_fault t B j)).rel
  have hd := hl.codeDenom hm hn ht
  rw [denom_rows] at hx hd
  exact At.unit.mp (((at_multiplier t B j).mul' (At.unit.mpr hx)).sub
    ((hd.mul' (at_pol t B j e)).mul' (at_target t B j e)))

end

end Simulation

open Simulation Pack in
public theorem values {t : ℝ} (ht : Visible t) (e : Branch) :
    Values (fun j B ↦ weights j e (canonical t B)) t e := by
  have hr : ∀ᶠ B in 𝓝 (0 : ℝ),
      Rel (env t B e.1.1) (Program.residual (toggle e e.1.1)) (Check.residual t e B) := by
    have hd := (smooth_canonical (k := ω) t).continuousAt.eventually
      (isOpen_domain.eventually_mem (canonical_mem ht))
    filter_upwards [Can.near_pos t, hd] with B hp hd
    exact residual t B _ e hp.1.le hp.2.le hd
  obtain ⟨g, hg, he⟩ := Rel.deep (t : ℂ) _ (i_sq e.1.1)
    _ (Program.check _ (toggle_first e)) (Check.residual t e) hr
  exact Check.criterion ht e hg.contDiffAt he

end Formula

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane
