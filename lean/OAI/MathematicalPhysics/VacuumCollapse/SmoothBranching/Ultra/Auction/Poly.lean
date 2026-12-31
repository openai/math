module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Rules
import Mathlib.Tactic.Linarith

/-!
# Polynomial certificates for `price`

Sparse Horner polynomials, integer coefficients. This module is used for the
*conflict certificates*. (The LP oracle itself just manipulates sparse lists
of monomials.) We need:

* exact cancellation in linear combinations; normalization of polynomial
  expressions in arbitrary atoms, including literal natural powers;
* signs of coefficients in these linear combinations. Such coefficients may
  themselves be polynomials in the slots. Although the oracle uses an ideal
  lexicographic order, our slots need not be infinite. `BigOver x y` says
  that `x` is higher than `y` and gives a generous *finite* bound to justify
  lexicographic comparisons.

We use a handful of specialized lemmas to build the certificates as proof
terms, without relying on much reduction in the kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction

set_option autoImplicit false

open Ultra Ultra.Grow

@[expose] public section
noncomputable section

/-! ## Signed coefficients and Horner nodes -/

def ofInt (p n : ℕ) : Seq := fun _ => p - (n : ℝ)
def horn (x : Seq) (n : ℕ) (a b : Seq) : Seq :=
  fun i => (x i) ^ n * a i + b i

local notation "Z" => ofInt 0 0
local notation "O" => ofInt 1 0

theorem ofZero : nil = Z := by ext; simp [nil, ofInt]
theorem ofOne : one = O := by ext; simp [one, ofInt]
theorem ofNat (n : ℕ) : nat n = ofInt n 0 := by ext; simp [nat, ofInt]
theorem ofVar (x : Seq) : x = horn x 1 O Z := by ext; simp [horn, ofInt]

def Adds (a b c : Seq) := plus a b = c
def Mults (a b c : Seq) := times a b = c
def Negs (a b : Seq) := neg a = b

def Packs (x : Seq) (n : ℕ) (a b c : Seq) := horn x n a b = c

lemma pack_id (x : Seq) (n : ℕ) (a b : Seq) :
    Packs x n a b (horn x n a b) := rfl
lemma pack_null (x : Seq) (n : ℕ) (b : Seq) :
    Packs x n Z b b := by unfold Packs; ext; simp [horn, ofInt]
lemma pack_join (x : Seq) (n m : ℕ) (a b : Seq) :
    Packs x n (horn x m a Z) b (horn x (n.add m) a b) := by
  change horn _ _ _ _ = horn x (n+m) a b
  ext
  simp [horn, ofInt, pow_add, mul_assoc]

lemma neg_int (p n : ℕ) : Negs (ofInt p n) (ofInt n p) :=
  funext fun _ => neg_sub ..
lemma neg_horn (x : Seq) (n : ℕ) (a b c d : Seq) : Negs a c → Negs b d →
    Negs (horn x n a b) (horn x n c d) := by
  rintro rfl rfl
  unfold Negs; ext
  simp [neg, horn]; ring

lemma add_zeroL (a : Seq) : Adds Z a a := by rw [← ofZero]; exact zero_add a
lemma add_zeroR (a : Seq) : Adds a Z a := by rw [← ofZero]; exact add_zero a
lemma add_swap (a b c : Seq) (h : Adds a b c) : Adds b a c :=
  (add_comm b a).trans h

lemma add_int (p n q m u v : ℕ)
    (h : ((p.add q).add v).beq ((n.add m).add u) = true) :
    Adds (ofInt p n) (ofInt q m) (ofInt u v) := by
  have e : p + q + v = n + m + u := Nat.eq_of_beq_eq_true h
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  change ofInt _ _ + ofInt _ _ = _
  ext
  simp only [Pi.add_apply, ofInt]
  linarith only [e']

lemma add_highL (x : Seq) (n : ℕ) (a b c d : Seq) : Adds b c d →
    Adds (horn x n a b) c (horn x n a d) := by
  rintro rfl
  exact funext fun _ => add_assoc ..
lemma add_highR (x : Seq) (n : ℕ) (a b c d : Seq) : Adds a c d →
    Adds a (horn x n b c) (horn x n b d) := by
  rintro rfl
  exact funext fun _ => add_left_comm ..

lemma add_singleL (x : Seq) (n : ℕ) (a b : Seq) :
    Adds (horn x n a Z) b (horn x n a b) :=
  add_highL _ _ _ _ _ _ (add_zeroL _)
lemma add_singleR (x : Seq) (n : ℕ) (a b : Seq) :
    Adds b (horn x n a Z) (horn x n a b) :=
  add_highR _ _ _ _ _ _ (add_zeroR _)

lemma add_eq (x : Seq) (n : ℕ) (a b c d e f g : Seq) :
    Adds a c e → Adds b d f → Packs x n e f g →
    Adds (horn x n a b) (horn x n c d) g := by
  rintro rfl rfl rfl
  unfold Adds; ext
  simp only [plus, Pi.add_apply, horn, mul_add]
  exact add_add_add_comm ..
lemma add_cancel (x : Seq) (n : ℕ) (a b c d f : Seq) :
    Adds a c Z → Adds b d f → Adds (horn x n a b) (horn x n c d) f :=
  fun h g => add_eq _ _ _ _ _ _ _ _ _ h g (pack_null ..)
lemma add_more (x : Seq) (n m : ℕ) (a b c d e f g : Seq) :
    Adds a (horn x m c Z) e → Adds b d f → Packs x n e f g →
    Adds (horn x n a b) (horn x (n.add m) c d) g := by
  have h : horn x n (horn x m c Z) d = _ := pack_join x n m c d
  rw [← h]
  exact add_eq x n a b _ d e f g

lemma mul_zeroL (a : Seq) : Mults Z a Z := by rw [← ofZero]; exact zero_mul a
lemma mul_zeroR (a : Seq) : Mults a Z Z := by rw [← ofZero]; exact mul_zero a
lemma mul_oneL (a : Seq) : Mults O a a := by rw [← ofOne]; exact one_mul a
lemma mul_oneR (a : Seq) : Mults a O a := by rw [← ofOne]; exact mul_one a
lemma mul_swap (a b c : Seq) (h : Mults a b c) : Mults b a c :=
  (mul_comm b a).trans h

lemma mul_int (p n q m u v : ℕ)
    (h : (((p.mul q).add (n.mul m)).add v).beq (((p.mul m).add (n.mul q)).add u) = true) :
    Mults (ofInt p n) (ofInt q m) (ofInt u v) := by
  have e : p*q + n*m + v = p*m + n*q + u := Nat.eq_of_beq_eq_true h
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  unfold Mults; ext
  simp only [times, ofInt]
  linarith only [e']

lemma mul_high (x : Seq) (n : ℕ) (a b c d e : Seq) :
    Mults a c d → Mults b c e →
    Mults (horn x n a b) c (horn x n d e) := by
  rintro rfl rfl
  unfold Mults; ext
  simp only [times, horn, add_mul, mul_assoc]

lemma mul_shift (x : Seq) (n : ℕ) (a c d : Seq) :
    Mults a c d → Mults (horn x n a Z) c (horn x n d Z) :=
  fun h => mul_high _ _ _ _ _ _ _ h (mul_zeroL _)

lemma mul_together (x : Seq) (n : ℕ) (a b c d e f g : Seq) :
    Mults a c d → Mults b c e → Packs x n d Z f → Adds f e g →
    Mults (horn x n a b) c g := by
  rintro rfl rfl rfl rfl
  unfold Mults; ext
  simp [times, horn, ofInt, plus, add_mul, mul_assoc]

-- Scalar high optimization y=-1

lemma mul_negOneL (a b : Seq) : Negs a b → Mults (ofInt 0 1) a b := by
  rintro rfl; unfold Mults; ext; simp [ofInt, neg, times]
lemma mul_negOneR (a b : Seq) : Negs a b → Mults a (ofInt 0 1) b :=
  fun h => mul_swap _ _ _ (mul_negOneL a b h)

/-! ## Sign of a Horner polynomial in large, separated slots -/

/-- A generous cap on the exponents accumulated in the bound certificates. -/
def cap : ℕ := Nat.pow 2 256

def Two : Seq := fun _ => 2

def Large (x : Seq) : Prop := Ev (2 ≤ x inferInstance)
def UpTo (x y : Seq) : Prop := Ev (2 ≤ x inferInstance ∧ x inferInstance ≤ y inferInstance)
def BigOver (x y : Seq) : Prop :=
  Ev (2 ≤ y inferInstance ∧ (y inferInstance)^cap ≤ x inferInstance)

theorem one_cap : 1 ≤ cap := Nat.one_le_pow _ _ (by decide)
theorem large_two : Large Two := Ev.of_forall le_rfl
theorem self_upTo (x : Seq) (h : Large x) : UpTo x x :=
  Ev.mono h fun hx => ⟨hx, le_rfl⟩

theorem big_upTo (x y : Seq) (h : BigOver x y) : UpTo y x := by
  filter_upwards [h] with i h
  exact ⟨h.1, (le_self_pow₀ (one_le_two.trans h.1) (Nat.ne_of_gt one_cap)).trans h.2⟩

theorem big_large (x y : Seq) (h : BigOver x y) : Large x :=
  Ev.mono (big_upTo x y h) fun hx => hx.1.trans hx.2

theorem big_trans (x y z : Seq) (h : BigOver x y) (k : BigOver y z) : BigOver x z := by
  filter_upwards [big_upTo x y h, k] with i hi ki
  exact ⟨ki.1, ki.2.trans hi.2⟩

def Bnd (x y : Seq) (n : ℕ) : Prop := Ev (|x inferInstance| ≤ (y inferInstance)^n)
def Good (x : Seq) : Prop := Ev (1 ≤ x inferInstance)

theorem good_int (n : ℕ) : Good (ofInt n.succ 0) :=
  Ev.of_forall (by simp [ofInt])

private lemma coeff_le (p n : ℕ) (y : ℝ) (hy : 2 ≤ y)
    (h : Nat.ble (p.add n) (Nat.pow (Nat.pow 2 256) 256) = true) :
    |(p:ℝ)-n| ≤ y ^ 65536 := by
  calc
    _ ≤ (p:ℝ) + n := by
      simpa only [Nat.abs_cast] using abs_sub (p:ℝ) (n:ℝ)
    _ ≤ ((2:ℝ) ^ 256) ^ 256 := by
      have h' : p+n ≤ (2 ^ 256) ^ 256 := Nat.ble_eq.mp h
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        using ((Nat.cast_le (α := ℝ)).mpr h')
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_left₀ zero_le_two hy _

theorem bound_int (p n : ℕ) (y : Seq) (hy : Large y)
    (h : Nat.ble (p.add n) (Nat.pow (Nat.pow 2 256) 256) = true) :
    Bnd (ofInt p n) y 65536 :=
  Ev.mono hy fun hy => coeff_le p n _ hy h

theorem bound_node (x y : Seq) (n : ℕ) (a b : Seq) (i j : ℕ)
    (h : UpTo x y) (ha : Bnd a y i) (hb : Bnd b y j) :
    Bnd (horn x n a b) y (((n.add i).add j).succ) := by
  filter_upwards [h, ha, hb] with k h ha hb
  have hx : 0 ≤ x k := zero_le_two.trans h.1
  have hy : 2 ≤ y k := h.1.trans h.2
  have hy1 := one_le_two.trans hy
  have hy0 := zero_le_two.trans hy
  calc
    _ ≤ |(x k)^n * a k| + |b k| := abs_add_le _ _
    _ ≤ (y k)^n * (y k)^i + (y k)^j := by
      apply add_le_add _ hb
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
      exact mul_le_mul (pow_le_pow_left₀ hx h.2 _) ha (abs_nonneg _) (pow_nonneg hy0 _)
    _ ≤ (y k)^(n+i+j) * 2 := by
      rw [← pow_add, mul_two]
      exact add_le_add (pow_le_pow_right₀ hy1 (Nat.le_add_right ..))
        (pow_le_pow_right₀ hy1 (Nat.le_add_left ..))
    _ ≤ (y k)^(n+i+j+1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hy (pow_nonneg hy0 _)

theorem good_node (x y : Seq) (n : ℕ) (a b : Seq) (j : ℕ)
    (h : BigOver x y) (ha : Good a) (hb : Bnd b y j)
    (hj : Nat.ble j.succ cap = true) :
    Good (horn x n.succ a b) := by
  filter_upwards [h, ha, hb] with i h ha hb
  have hy : 1 ≤ y i := one_le_two.trans h.1
  have hx : 1 ≤ x i := (one_le_pow₀ hy).trans h.2
  unfold horn
  apply sub_le_iff_le_add.mp
  calc
    _ ≤ (y i)^j * 2 := by
      rw [mul_two, sub_eq_add_neg]
      exact add_le_add (one_le_pow₀ hy) ((neg_le_abs _).trans hb)
    _ ≤ (y i)^j.succ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left h.1 (pow_nonneg (zero_le_one.trans hy) _)
    _ ≤ x i := (pow_le_pow_right₀ hy (Nat.ble_eq.mp hj)).trans h.2
    _ ≤ (x i)^n.succ * a i :=
      (le_self_pow₀ hx n.succ_ne_zero).trans
        (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hx) _) ha)

theorem good_term (x : Seq) (n : ℕ) (a : Seq) (hx : Large x) (ha : Good a) :
    Good (horn x n a Z) := by
  filter_upwards [hx, ha] with i hx ha
  have : Z i = 0 := by simp [ofInt]
  rw [horn, this, add_zero]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_two.trans hx)) ha

end

/-! ## Building certificates -/

set_option genSizeOf false
set_option genInjectivity false

meta section

open Lean

/-- One-based index. Larger index = higher in the variable order. -/
structure Atom where
  id : Nat
  e : Expr
  deriving Inhabited

/-- Canonical Horner form: a node splits `x^n a + b` by the largest variable `x` and
its lowest positive power `n`. -/
inductive H
  | int (v : Int)
  | node (x : Atom) (n : Nat) (a b : H) (repr : Expr)
  deriving Inhabited

namespace H

def e : H → Expr
  | .int v => call ``ofInt #[num v.toNat, num (-v).toNat]
  | .node _ _ _ _ r => r

def zero := int 0
def one := int 1

def top : H → Nat
  | .int _ => 0
  | .node x .. => x.id

def val? : H → Option Int
  | .int v => some v
  | _ => none

def isZero (p : H) := p.val? == some 0

def mk (x : Atom) (n : Nat) (a b : H) : H :=
  node x n a b (call ``horn #[x.e, num n, a.e, b.e])

def var (x : Atom) : H := mk x 1 one zero

def pack (x : Atom) (n : Nat) (a b : H) : H × Expr := Id.run do
  if a.isZero then
    return (b, call ``pack_null #[x.e, num n, b.e])
  if let .node y m c d _ := a then
    if y.id == x.id && d.isZero then
      return (mk x (n+m) c b, call ``pack_join #[x.e, num n, num m, c.e, b.e])
  return (mk x n a b, call ``pack_id #[x.e, num n, a.e, b.e])

partial def opposite (x : H) : CoreM (H × Expr) := withIncRecDepth do
  checkSystem "price negate"
  match x with
  | .int v => return (.int (-v), call ``neg_int #[num v.toNat, num (-v).toNat])
  | .node x n a b _ =>
    let (c, p) ← opposite a
    let (d, q) ← opposite b
    return (mk x n c d, call ``neg_horn #[x.e, num n, a.e, b.e, c.e, d.e, p, q])

def intRule (lemmaName : Name) (u v w : Int) : H × Expr :=
  (.int w, call lemmaName #[num u.toNat, num (-u).toNat, num v.toNat, num (-v).toNat,
    num w.toNat, num (-w).toNat, mkConst ``rflTrue])

partial def add (l r : H) : CoreM (H × Expr) := withIncRecDepth do
  checkSystem "price Horner"
  if l.isZero then return (r, call ``add_zeroL #[r.e])
  if r.isZero then return (l, call ``add_zeroR #[l.e])
  if let .node x n a b _ := l then
    if x.id > r.top then
      if b.isZero then return (mk x n a r, call ``add_singleL #[x.e, num n, a.e, r.e])
      let (d,p) ← add b r
      return (mk x n a d, call ``add_highL #[x.e, num n, a.e, b.e, r.e, d.e, p])
  if let .node x n b c _ := r then
    if x.id > l.top then
      if c.isZero then return (mk x n b l, call ``add_singleR #[x.e, num n, b.e, l.e])
      let (d,p) ← add l c
      return (mk x n b d, call ``add_highR #[x.e, num n, l.e, b.e, c.e, d.e, p])
  match l, r with
  | .int u, .int v => return intRule ``add_int u v (u+v)
  | .node x n a b _, .node _ m c d _ =>
    if m < n then
      let (g,p) ← add r l
      return (g, call ``add_swap #[r.e, l.e, g.e, p])
    let c' := if m == n then c else mk x (m-n) c zero
    let (e,p) ← add a c'
    let (f,q) ← add b d
    if m == n && e.isZero then
      return (f, call ``add_cancel #[x.e, num n, a.e, b.e, c.e, d.e, f.e, p, q])
    let (g,t) := pack x n e f
    let head := if m == n then call ``add_eq #[x.e, num n]
      else call ``add_more #[x.e, num n, num (m-n)]
    return (g, mkAppN head #[a.e, b.e, c.e, d.e, e.e, f.e, g.e, p, q, t])
  | _, _ => unreachable!

partial def mul (l r : H) : CoreM (H × Expr) := withIncRecDepth do
  checkSystem "price Horner"
  if l.isZero then return (zero, call ``mul_zeroL #[r.e])
  if r.isZero then return (zero, call ``mul_zeroR #[l.e])
  if l.val? == some 1 then return (r, call ``mul_oneL #[r.e])
  if r.val? == some 1 then return (l, call ``mul_oneR #[l.e])
  if l.val? == some (-1) then
    let (g,p) ← opposite r
    return (g, call ``mul_negOneL #[r.e, g.e, p])
  if r.val? == some (-1) then
    let (g,p) ← opposite l
    return (g, call ``mul_negOneR #[l.e, g.e, p])
  if r.top > l.top then
    let (g,p) ← mul r l
    return (g, call ``mul_swap #[r.e, l.e, g.e, p])
  match l, r with
  | .int u, .int v => return intRule ``mul_int u v (u*v)
  | .node x n a b _, _ =>
    let (d,p) ← mul a r
    if r.top < x.id && b.isZero then
      return (mk x n d zero, call ``mul_shift #[x.e, num n, a.e, r.e, d.e, p])
    let (e,q) ← mul b r
    if r.top < x.id then
      return (mk x n d e, call ``mul_high #[x.e, num n, a.e, b.e, r.e, d.e, e.e, p, q])
    let (f,s) := pack x n d zero
    let (g,t) ← add f e
    return (g, call ``mul_together #[x.e, num n, a.e, b.e, r.e, d.e, e.e, f.e, g.e, p, q, s, t])
  | _, _ => unreachable!

end H

structure Hierarchy where
  size : Nat
  /-- For atom pairs of strictly decreasing index, including the seed at index zero,
  return proof of BigOver. -/
  gap : Atom → Atom → Expr

def seed : Atom := ⟨0, mkConst ``Two⟩

def Hierarchy.large (s : Hierarchy) (x : Atom) : Expr :=
  if x.id == 0 then mkConst ``large_two
  else call ``big_large #[x.e, seed.e, s.gap x seed]

def Hierarchy.upTo (s : Hierarchy) (x y : Atom) : Expr :=
  if x.id == y.id then call ``self_upTo #[x.e, s.large x]
  else call ``big_upTo #[y.e, x.e, s.gap y x]

def H.bound (s : Hierarchy) (y : Atom) : H → CoreM (Nat × Expr)
  | .int v => do
    if v.natAbs.log2 >= 65536 then throwError "price: coefficient too large"
    return (65536, call ``bound_int #[num v.toNat, num (-v).toNat, y.e, s.large y,
      mkConst ``rflTrue])
  | .node x n a b _ => withIncRecDepth do
    checkSystem "price sign"
    let (i,p) ← a.bound s y
    let (j,q) ← b.bound s y
    return (n + i + j + 1, call ``bound_node #[x.e, y.e, num n, a.e, b.e,
      num i, num j, s.upTo x y, p, q])

def H.good (s : Hierarchy) : H → CoreM Expr
  | .int v =>
    if v > 0 then return call ``good_int #[num (v.toNat - 1)]
    else throwError "price: expected positive leading coefficient"
  | .node x n a b _ => withIncRecDepth do
    checkSystem "price sign"
    let p ← a.good s
    if b.isZero then return call ``good_term #[x.e, num n, a.e, s.large x, p]
    let y := if let .node y .. := b then y else seed
    let (j,q) ← b.bound s y
    if j >= 2^256 then throwError "price: degree too large"
    return call ``good_node #[x.e, y.e, num (n-1), a.e, b.e, num j,
      s.gap x y, p, q, mkConst ``rflTrue]

end

/-! ## Signs of normalized LP rows -/

meta section

inductive Tag where
  | zero | weak | strict
  deriving BEq, Inhabited, Repr

def Tag.add : Tag → Tag → Tag
  | .zero, t => t
  | .strict, _ => .strict
  | .weak, .strict => .strict
  | .weak, _ => .weak

def Tag.mul : Tag → Tag → Tag
  | .zero, _ => .zero
  | .strict, t => t
  | .weak, .zero => .zero
  | .weak, _ => .weak

end

def allowed : Tag → ℝ → Prop
  | .zero, x => x = 0
  | .weak, x => 0 ≤ x
  | .strict, x => 0 < x

def Claim (t : Tag) (x : Seq) : Prop := Ev (allowed t (x inferInstance))

lemma Claim.congr (t : Tag) (x y : Seq) : x = y → Claim t x → Claim t y :=
  fun h hx => h ▸ hx

lemma Claim.add (t u : Tag) (x y z : Seq) : Adds x y z →
    Claim t x → Claim u y → Claim (t.add u) z := by
  rintro rfl hx hy
  filter_upwards [hx, hy] with i hi gi
  change allowed _ (x i + y i)
  cases t <;> cases u <;> simp only [Tag.add, allowed] at hi gi ⊢ <;> linarith

lemma Claim.mul (t u : Tag) (x y z : Seq) : Mults x y z →
    Claim t x → Claim u y → Claim (t.mul u) z := by
  rintro rfl hx hy
  filter_upwards [hx, hy] with i hi gi
  change allowed _ (x i * y i)
  cases t <;> cases u <;> simp only [Tag.mul, allowed] at hi gi ⊢
  all_goals first | rw [hi, zero_mul] | rw [gi, mul_zero] | positivity

lemma Claim.mul_zero (x y z : Seq) : Mults x y z →
    Claim .zero y → Claim .zero z := by
  rintro rfl hy
  exact Ev.mono hy fun hi => show _ * _ = 0 from mul_eq_zero_of_right _ hi

lemma Claim.square (x y : Seq) : Mults x x y → Claim .weak y := by
  rintro rfl
  exact Ev.of_forall (mul_self_nonneg _)

lemma Claim.good (x : Seq) (h : Good x) : Claim .strict x :=
  Ev.mono h fun hi => lt_of_lt_of_le zero_lt_one hi

lemma Claim.finish : Claim .strict (ofInt 0 0) → False := by
  rw [← ofZero]
  exact fun h => (Ev.exists_point h).elim fun _ hi => lt_irrefl (0:ℝ) hi

lemma Claim.bad (t : Tag) (x y : Seq) : Negs x y → Good y → Claim t x → False := by
  rintro rfl h g
  obtain ⟨i,h,g⟩ := (Ev.and h g).exists_point
  have : 0 ≤ x i := by
    cases t
    · exact ge_of_eq g
    · exact g
    · exact le_of_lt g
  exact (not_le_of_gt zero_lt_one) (h.trans (neg_nonpos.mpr this))

lemma congr_add (x y a b c : Seq) : x = a → y = b → Adds a b c → plus x y = c := by
  rintro rfl rfl; exact id
lemma congr_mul (x y a b c : Seq) : x = a → y = b → Mults a b c → times x y = c := by
  rintro rfl rfl; exact id
lemma congr_alias (x y a : Seq) : x = y → y = a → x = a := Eq.trans
lemma congr_neg (x a b : Seq) : x = a → Negs a b → neg x = b := by
  rintro rfl; exact id

lemma power_zero (x : Seq) : pow x 0 = ofInt 1 0 := by rw [← ofOne]; ext; exact pow_zero _
lemma power_one (x y : Seq) : x = y → pow x 1 = y := by rintro rfl; ext; exact pow_one _

lemma power_succ (x a b c : Seq) (n : ℕ) :
    x = a → pow x n = b → Mults b a c → pow x n.succ = c := by
  rintro rfl rfl rfl; ext; exact pow_succ ..
lemma power_double (x a c : Seq) (n : ℕ) :
    pow x n = a → Mults a a c → pow x (n.add n) = c := by
  rintro rfl rfl; ext; exact pow_add ..

meta section
open Lean

def Tag.e : Tag → Expr
  | .zero => mkConst ``Tag.zero
  | .weak => mkConst ``Tag.weak
  | .strict => mkConst ``Tag.strict

/-- Polynomial normal form and proof of equality. -/
structure NF where
  poly : H
  proof : Expr
  deriving Inhabited

partial def powerNF (x : Expr) (a : NF) (n : Nat) : CoreM NF := do
  if n == 0 then return ⟨H.one, call ``power_zero #[x]⟩
  else if n == 1 then return ⟨a.poly, call ``power_one #[x, a.poly.e, a.proof]⟩
  else if n % 2 == 0 then
    let b ← powerNF x a (n/2)
    let (c,p) ← b.poly.mul b.poly
    return ⟨c, call ``power_double #[x, b.poly.e, c.e, num (n/2), b.proof, p]⟩
  else
    let b ← powerNF x a (n-1)
    let (c,p) ← b.poly.mul a.poly
    return ⟨c, call ``power_succ #[x, a.poly.e, b.poly.e, c.e, num (n-1), a.proof, b.proof, p]⟩

abbrev NFCertM := StateRefT (_root_.Std.HashMap Expr NF) CoreM
/-- Rewrite some expressions during LP polynomial normalization.
Each entry maps x to (y, proof of x = y), on Seq. Rewrites must terminate. -/
abbrev Aliases := PersistentHashMap Expr (Expr × Expr)

structure AsAtom where
  id : Expr → Option Nat
  aliases : Aliases

partial def normalize (atom : AsAtom) (x : Expr) : NFCertM NF := withIncRecDepth do
  checkSystem "price normalize"
  if let some r := (← get)[x]? then return r
  let r ← go x
  modify (·.insert x r)
  return r
where
  go (x : Expr) : NFCertM NF := do
    if let some id := atom.id x then return ⟨.var ⟨id,x⟩, call ``ofVar #[x]⟩
    if let some (y,h) := atom.aliases.find? x then
      let ⟨a,p⟩ ← normalize atom y
      return ⟨a, call ``congr_alias #[x,y,a.e,h,p]⟩
    match_expr (meta := false) x with
    | nil => return ⟨.int 0, mkConst ``ofZero⟩
    | one => return ⟨.int 1, mkConst ``ofOne⟩
    | nat n => return ⟨.int n.rawNatLit?.get!, call ``ofNat #[n]⟩
    | neg y =>
      let ⟨a,p⟩ ← normalize atom y
      let (b,q) ← a.opposite
      return ⟨b, call ``congr_neg #[y,a.e,b.e,p,q]⟩
    | plus x y =>
      let ⟨a,p⟩ ← normalize atom x
      let ⟨b,q⟩ ← normalize atom y
      let (c,r) ← a.add b
      return ⟨c, call ``congr_add #[x,y,a.e,b.e,c.e,p,q,r]⟩
    | times x y =>
      let ⟨a,p⟩ ← normalize atom x
      let ⟨b,q⟩ ← normalize atom y
      let (c,r) ← a.mul b
      return ⟨c, call ``congr_mul #[x,y,a.e,b.e,c.e,p,q,r]⟩
    | Ultra.Grow.mul n y => normalize atom (call ``times #[call ``nat #[n], y])
    | pow y n =>
      let a ← normalize atom y
      powerNF y a n.rawNatLit?.get!
    | _ => throwError "price: cannot normalize {x}"

/-- Normalized claim with proof. -/
structure Evidence where
  tag : Tag
  poly : H
  proof : Expr
  deriving Inhabited

namespace Evidence

def claim (atom : AsAtom) (tag : Tag) (x : Expr) (proof : Expr) : NFCertM Evidence := do
  let ⟨a,p⟩ ← normalize atom x
  return ⟨tag, a, call ``Claim.congr #[tag.e, x, a.e, p, proof]⟩

def positive (s : Hierarchy) (a : H) : CoreM Evidence := do
  return ⟨.strict, a, call ``Claim.good #[a.e, ← a.good s]⟩

def square (a : H) : CoreM Evidence := do
  let (b,p) ← a.mul a
  return ⟨.weak, b, call ``Claim.square #[a.e,b.e,p]⟩

def add (a b : Evidence) : CoreM Evidence := do
  let (c,p) ← a.poly.add b.poly
  return ⟨a.tag.add b.tag, c, call ``Claim.add #[a.tag.e, b.tag.e, a.poly.e, b.poly.e,
    c.e, p, a.proof, b.proof]⟩

def mul (a b : Evidence) : CoreM Evidence := do
  let (c,p) ← a.poly.mul b.poly
  return ⟨a.tag.mul b.tag, c, call ``Claim.mul #[a.tag.e, b.tag.e, a.poly.e, b.poly.e,
    c.e, p, a.proof, b.proof]⟩

def scale (s : Hierarchy) (a : Evidence) (k : H) : CoreM Evidence := do
  if k.val? == some 1 then return a
  if a.tag == .zero then
    let (c,p) ← k.mul a.poly
    return ⟨.zero, c, call ``Claim.mul_zero #[k.e,a.poly.e,c.e,p,a.proof]⟩
  mul (← positive s k) a

def finish (a : Evidence) (s : Hierarchy) : CoreM Expr := do
  if a.poly.isZero then
    unless a.tag == .strict do throwError "price: expected strict inequality"
    return call ``Claim.finish #[a.proof]
  if a.poly.top >= s.size then throwError "price: cancellation failed"
  let (b,p) ← a.poly.opposite
  return call ``Claim.bad #[a.tag.e,a.poly.e,b.e,p,← b.good s,a.proof]

end Evidence
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction
