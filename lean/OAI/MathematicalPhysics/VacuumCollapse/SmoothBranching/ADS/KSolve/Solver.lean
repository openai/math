module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Inequalities over K, using slot powers

A proof-producing arithmetic tactic for numerical estimates
at the various lengths in our geometric arguments. Use the
`price` polynomial certificate engine, but here without logs
and without a change-of-scale or losses: our large slots
**for the simplex** are reciprocal powers of a base (so e.g.
powers of d are effectively coefficients in a linear program).
Pass to exact linear/polynomial constraints using the section.
Use some product lifts like a reformulation-linearization method.
Wrap in a small disjunction solver.

## `ksolve`

```
open ADS ZoomCalc KSolve
variable [Zoom] [Request] [Design] [Block] (d x y : K)
variable (hd : 0 < d ∧ d ≤ 0.5)
include hd

example (hx : |x| ≤ d^s 399) (hy : |y| ≤ d^s 400) : |x+y| < d^s 398 := by
  ksolve (dial := hd) [hx,hy]

example (h : |x-0.75| ≤ d^s 399) (g : |y-0.5| ≤ d^s 399) :
    |x/y-1.5| ≤ d^s 398 := by
  ksolve (dial := hd) [h,g]
```

`ksolve (dial := hd) [hx,hy,...] with [e,...]`

* Explicit proof hints, no automatic hypothesis search.
* Comparisons on K, optionally formed with ∧ ∨ ¬. Or False as goal.
  Numerals, decimals, arithmetic, small natural literal powers,
  division, absolute value, min, max, sqrt, bounds on cos/sin.
* The dial option enables parsing slot powers. `hd : 0 < d ∧ d ≤ 0.5`
  as above, or `hd : Dial d f` with `f : ℝ → K`
  positive exponential. Supports `d ^ s q`, and with a dial `f`,
  `f (s q)`, `f (1.9 * s 800 + ...)` (cast slots combined with
  arithmetic + − and scaled by literal positive numbers). Also
  understands square roots over these slots.
* The optional `with` list takes aliases, proofs of equalities on K.
  Parse lhs via rhs recursively. Use e.g. `with [h]` with `h : m = d^s 800`.
  Aliases take priority, so usually take an atomic term as lhs.

Limits:

* Syntax-based. Use standard instances, notation and operations
  throughout. Expects a single ambient Zoom and Block when relevant.
  Use literal valid slot keys as for price. Like price, some reduction
  at head of operations and propositions (abbreviations, `price_def`).
  Aliases match syntactically (after such head reduction); ensure
  these rewrites terminate. For `d`, `f`, etc., use consistent syntax.
  Other K atoms can try matching definitionally if head agrees.
  Avoid metavariables, mixed types, large closed arithmetic (including
  large power expressions), ill-typed expressions, unconventional
  instances etc.
* This is a heuristic. It misses some true estimates. Try hints
  at intermediate steps or simplify problems. Try explicit
  products of inequalities if needed.
* Efficiency: best with a few hints/variables. Mostly aimed at
  small degrees. If expensive or running into limits, break up;
  e.g., case splits can get expensive. Same caveats as price.
* In particular, with slot coefficients, the simplex may hit a
  size limit (large polynomials in slots). Fractional exponents
  also add cost: the slots get tuned to a common denominator for
  a call, so e.g. a decimal exponent with many places can lead to
  high powers even on slots not otherwise related to that exponent.

## Arithmetic certificates for `ksolve`

* A dial of powers in K with positive small base.
* Communicating with the price polynomial solver via the section.
  We work with integer polynomials but reify some divisions / negative
  powers by clearing denominators.
* Unlike in the ordinary price tactic, here the large separated
  slots for the simplex are the reciprocal powers themselves, not
  their orders of magnitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Ultra.Grow Ultra.Auction

variable [Zoom]

structure Dial (d : K) (f : ℝ → K) : Prop where
  add : ∀ a b, f (a+b) = f a * f b
  pos : ∀ a, 0 < f a
  anti : Antitone f
  one : f 1 = d
  small : d ≤ 0.5

/-- Automatic alternative if the exact choice of interpolation does
not matter. -/
def steps (d : K) (a : ℝ) := K.of (reprK d ^ a)

theorem auto (d : K) (h : 0 < d ∧ d ≤ 0.5) : Dial d (steps d) := by
  have he := reprK_pos.mpr h.1
  have he' : Ev (reprK d ≤ 1) := by
    exact ((reprK_le.mpr (show d ≤ 1 from h.2.trans (by norm_num))).and reprK_one).mono
      fun i => i.1.trans i.2.le
  have rd := reads_reprK d
  have r (a : ℝ) : Reads (steps d a) (reprK d ^ a) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-a)
    apply Moderate.reads
    apply ((rd.inv h.1.ne').pow n).moderate.of_bound
    refine .of_abs_le ?_
    filter_upwards [he,he'] with i hi hi'
    rw [abs_of_pos (Real.rpow_pos_of_pos hi a),
        abs_of_pos (pow_pos (inv_pos.mpr hi) _), inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg hi.le]
    exact Real.rpow_le_rpow_of_exponent_ge hi hi' (neg_le.mp hn.le)
  have add (a b) : steps d (a+b) = steps d a * steps d b :=
    ((r _).congr (he.mono fun hi => Real.rpow_add hi ..)).uniq ((r _).mul (r _))
  have one : steps d 1 = d := ((r _).congr (.of_forall (Real.rpow_one _))).uniq rd
  refine ⟨add, ?_, ?_, one, h.2⟩
  · intro a
    refine lt_of_le_of_ne ((r _).nonneg (he.mono fun hi => Real.rpow_nonneg hi.le _)) ?_
    intro e
    apply h.1.ne'
    rw [← one, ← sub_add_cancel 1 a, add, ← e, mul_zero]
  · intro a b hab
    exact (r _).le (r _) ((he.and he').mono fun i => Real.rpow_le_rpow_of_exponent_ge i.1 i.2 hab)

def View (x : K) (n d : Seq) : Prop :=
  Ev (0 < d inferInstance ∧ n inferInstance = reprK x * d inferInstance)

/-- Hide an atom under an opaque head for reification in price. -/
def leaf (x : K) : Seq := @reprK _ x

namespace View
variable (x y : K) (a b c d : Seq)

lemma atom : View x (leaf x) one := Ev.of_forall ⟨zero_lt_one, (mul_one _).symm⟩

lemma zero : View 0 nil one :=
  reprK_zero.mono fun h => ⟨zero_lt_one, by rw [h,zero_mul]; rfl⟩
lemma posOne : View 1 one one :=
  reprK_one.mono fun h => ⟨zero_lt_one, by rw [h,one_mul]⟩
lemma ofNat (n : ℕ) : View n (nat n) one :=
  (reprK_natCast _).mono fun h => ⟨zero_lt_one, by rw [h]; exact (mul_one _).symm⟩

lemma sciPos (m e : ℕ) :
    View (OfScientific.ofScientific m false e) (nat (m.mul (Nat.pow 10 e))) one := by
  filter_upwards [reprK_ofScientific m false e] with i h
  refine ⟨zero_lt_one, ?_⟩
  rw [h]
  change ((m * 10^e : ℕ) : ℝ) = _ * 1
  simp [NNRatCast.ofScientific_eq_ite]

lemma sciNeg (m e : ℕ) :
    View (OfScientific.ofScientific m true e) (nat m) (nat (Nat.pow 10 e)) := by
  filter_upwards [reprK_ofScientific m true e] with i h
  change 0 < ((10^e : ℕ) : ℝ) ∧ (m : ℝ) = _ * ((10^e : ℕ) : ℝ)
  rw [h]
  simp [NNRatCast.ofScientific_eq_ite, NNRat.cast_divNat]

lemma eq : x = y → View y a b → View x a b := fun e h => e ▸ h

lemma neg : View x a b → View (-x) (neg a) b := by
  intro h
  filter_upwards [h,reprK_neg x] with i h e
  refine ⟨h.1, ?_⟩
  change -a i = _
  rw [h.2,e,neg_mul]

lemma add (h : View x a b) (g : View y c d) :
    View (x+y) (plus (times a d) (times c b)) (times b d) := by
  filter_upwards [h,g,reprK_add x y] with i h g e
  refine ⟨mul_pos h.1 g.1, ?_⟩
  change a i * d i + c i * b i = _ * (b i * d i)
  rw [e,h.2,g.2]; ring

lemma addEq (h : View x a b) (g : View y c b) :
    View (x+y) (plus a c) b := by
  filter_upwards [h,g,reprK_add x y] with i h g e
  refine ⟨h.1, ?_⟩
  change a i + c i = _
  rw [e,h.2,g.2,add_mul]

lemma mul (h : View x a b) (g : View y c d) :
    View (x*y) (times a c) (times b d) := by
  filter_upwards [h,g,reprK_mul x y] with i h g e
  refine ⟨mul_pos h.1 g.1, ?_⟩
  change a i * c i = _ * (b i * d i)
  rw [e,h.2,g.2]
  exact mul_mul_mul_comm ..

lemma pow (n : ℕ) (h : View x a b) :
    View (x^n) (pow a n) (pow b n) := by
  filter_upwards [h,reprK_pow x n] with i h e
  refine ⟨pow_pos h.1 _,?_⟩
  change a i ^ n = _ * (b i ^ n)
  rw [e,h.2,mul_pow]

lemma inv (h : View x a b) (p : 0 < x) :
    View x⁻¹ b a := by
  filter_upwards [h,reprK_inv x,reprK_pos.mpr p] with i h e p
  rw [h.2,e,inv_mul_cancel_left₀ p.ne']
  exact ⟨mul_pos p h.1,rfl⟩

lemma cmpEq (h : View (y + -x) a b) (c : x = y) :
    Claim .zero a := by
  rw [c,add_neg_cancel] at h
  filter_upwards [h,reprK_zero] with i h e
  exact h.2.trans (by rw [e,zero_mul])
lemma cmpLe (h : View (y + -x) a b) (c : x ≤ y) :
    Claim .weak a :=
  (Ev.and h (reprK_nonneg.mpr
    (show 0 ≤ y + -x by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr c))).mono
    fun h => (mul_nonneg h.2 h.1.1.le).trans h.1.2.ge

lemma cmpLt (h : View (y + -x) a b) (c : x < y) :
    Claim .strict a :=
  (Ev.and h (reprK_pos.mpr
    (show 0 < y + -x by rw [← sub_eq_add_neg]; exact sub_pos.mpr c))).mono
    fun h => (mul_pos h.2 h.1.1).trans_le h.1.2.ge

end View

namespace Dial

variable {d : K} {f : ℝ → K}

theorem zero (h : Dial d f) : f 0 = 1 := by
  apply mul_right_cancel₀ (h.pos 0).ne'
  rw [← h.add, zero_add, one_mul]

theorem neg (h : Dial d f) (e : ℝ) : f (-e) = (f e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.add, neg_add_cancel, h.zero])

theorem npow (h : Dial d f) (e : ℝ) (n : ℕ) : f (n * e) = f e ^ n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul,h.add,ih]

end Dial

/-- A dial monomial. -/
def Wrap {d : K} {f : ℝ → K} (_ : Dial d f) (x : K) (e : ℝ) : Prop := x = f e

namespace Wrap

variable {d : K} {f : ℝ → K}
variable (h : Dial d f) (x y : K) (e p : ℝ)

lemma pow (n : ℕ) : Wrap h (d ^ n) n := by
  simpa [Wrap,h.one] using (h.npow 1 n).symm

lemma lift : Wrap h (f e) e := rfl

lemma eq (g : x = y) (r : Wrap h y e) : Wrap h x e := g ▸ r

lemma sqrt (r : Wrap h x e) : Wrap h x.sqrt (e/2) := by
  unfold Wrap
  rw [r, ← add_halves e, h.add, add_halves]
  rw [← sq]; exact K.sqrt_sq (h.pos _).le

end Wrap

/-- A monomial identified under an additional rational scaling. -/
def Parcel {d : K} {f : ℝ → K} (_ : Dial d f) (g : ℕ) (e : ℝ) (k : ℕ) :=
  View (f (k * e / (g+1)))

namespace Parcel

variable {d : K} {f : ℝ → K}
variable (h : Dial d f) (g : ℕ) (e p : ℝ) (k l : ℕ) (a b c r : Seq)

lemma send (x : K) (w : Wrap h x e) (t : Parcel h g e g.succ a b) :
    View x a b := by
  rw [w]
  simpa [Parcel, mul_div_cancel_left₀, show (g : ℝ) + 1 ≠ 0 by positivity] using t

lemma zero : Parcel h g 0 k one one := by
  simpa [Parcel,h.zero] using View.posOne

lemma neg (t : Parcel h g e k a b) : Parcel h g (-e) k b a := by
  simp only [Parcel, mul_neg, neg_div, h.neg]
  exact View.inv _ _ _ t (h.pos _)

lemma add (t : Parcel h g e k a b) (u : Parcel h g p k c r) :
    Parcel h g (e+p) k (times a c) (times b r) := by
  unfold Parcel
  rw [mul_add, add_div, h.add]
  exact View.mul _ _ _ _ _ _ t u

lemma sub (t : Parcel h g e k a b) (u : Parcel h g p k c r) :
    Parcel h g (e-p) k (times a r) (times b c) := by
  rw [sub_eq_add_neg]; exact add _ _ _ _ _ _ _ _ _ t (neg _ _ _ _ _ _ u)

def Changes (p : ℝ) (k l : ℕ) := k * p = l

lemma mulLeft (hkl : Changes p k l) (t : Parcel h g e l a b) :
    Parcel h g (p*e) k a b := by
  unfold Parcel; rw [← mul_assoc,hkl]; exact t

lemma mulRight (hkl : Changes p k l) (t : Parcel h g e l a b) :
    Parcel h g (e*p) k a b := by
  rw [mul_comm]
  exact mulLeft _ _ _ _ _ _ _ _ hkl t

lemma div (hkl : Changes p l k) (hp : 0 < p) (t : Parcel h g e l a b) :
    Parcel h g (e/p) k a b := by
  unfold Parcel
  unfold Changes at hkl
  rw [← hkl, mul_assoc, mul_div_cancel₀ _ hp.ne']
  exact t

lemma negMul (t : Parcel h g (e*p) k a b) :
    Parcel h g (-e * p) k b a := by
  rw [neg_mul]; exact neg _ _ _ _ _ _ t

/-- Constant scalar certificates. -/
def Ratio (m n : ℕ) (p : ℝ) := p = (m : ℝ) / n ∧ 0 < n

section
omit [Zoom]
lemma changeOf (m n : ℕ) (hp : Ratio m n p)
    (t : (k.mul m).beq (l.mul n) = true) : Changes p k l := by
  have h : k*m = l*n := Nat.eq_of_beq_eq_true t
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hp.2
  unfold Changes
  rw [hp.1, ← mul_div_assoc, div_eq_iff hn.ne', ← Nat.cast_mul, h, Nat.cast_mul]

lemma ratioNat (m : ℕ) : Ratio m 1 m := ⟨by simp, Nat.zero_lt_one⟩
lemma ratioOne : Ratio 1 1 1 := ⟨by simp, Nat.zero_lt_one⟩

open OfScientific in
lemma ratioSciNeg (m e : ℕ) : Ratio m (Nat.pow 10 e) (ofScientific m true e) := by
  change Ratio m (10^e) _
  exact ⟨by simp [NNRatCast.ofScientific_eq_ite,NNRat.cast_divNat], by positivity⟩

open OfScientific in
lemma ratioSciPos (m e : ℕ) : Ratio (m.mul (Nat.pow 10 e)) 1 (ofScientific m false e) := by
  change Ratio (m*10^e) 1 _
  exact ⟨by simp [NNRatCast.ofScientific_eq_ite], Nat.zero_lt_one⟩

lemma ratioPos (m n : ℕ) (hp : Ratio m.succ n p) : 0 < p := by
  rw [hp.1]
  exact div_pos (Nat.cast_pos.mpr m.succ_pos) (Nat.cast_pos.mpr hp.2)

end
/-- LP slot: negative power of the small base. -/
def giant (h : Dial d f) (g n : ℕ) : Seq :=
  let _ := h
  leaf (f (-(n / (g+1))))

lemma slot (n : ℕ) :
    Parcel h g n k one (pow (giant h g n) k) := by
  unfold Parcel
  rw [← neg_neg ((k:ℝ)*n / ((g:ℝ)+1)), h.neg]
  apply View.inv _ _ _ _ (h.pos _)
  rw [mul_div_assoc, ← mul_neg, h.npow]
  have o : one = pow one k := funext fun _ => (one_pow k).symm
  rw [o]
  exact View.pow _ _ _ k (View.atom _)

variable [Request] [Design] [Block]
set_option exponentiation.threshold 4096 in
omit [Zoom] in
private theorem starts {q : ℚ} (hq : Slot.Valid q) :
    (2^256)^2 ≤ s q :=
  le_trans ((pow_mul 2 256 2).ge.trans (Nat.pow_le_pow_right (by decide) (by decide)))
    ((Slot.base_step _).le.trans (Block.full.start hq))

omit [Zoom] in
private theorem grows {p q : ℚ} (hp : Slot.Valid p) (hq : Slot.Valid q) (hlt : p < q) :
    cap * s p ≤ s q := by
  have hs := starts hp
  have h2 : 2 ≤ s p := le_trans (by decide) hs
  calc cap * s p ≤ s p ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) hs)
    _ ≤ s p ^ (s p + 2 ^ 4096) :=
        Nat.pow_le_pow_right (Nat.zero_lt_of_lt h2) (h2.trans (Nat.le_add_right ..))
    _ ≤ _ := (Slot.pow_step _).le.trans (Block.full.gap hp hq hlt)

lemma start (hg : g.succ.ble cap = true) (q : ℚ) (hq : Slot.Valid q) :
    BigOver (giant h g (s q)) Two := by
  have hb : Ev (2 ≤ reprK (f (-1))) := by
    have : (2 : K) ≤ f (-1) := by
      rw [h.neg, le_inv_comm₀ zero_lt_two (h.pos 1), h.one]
      exact h.small.trans (by norm_num)
    filter_upwards [reprK_le.mpr this, reprK_natCast 2] with i h hi
    norm_num at hi
    exact hi ▸ h
  have hi : cap * (g+1) ≤ s q := by
    apply le_trans _ (starts hq)
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.ble_eq.mp hg)
  have r : f (-1)^cap ≤ f (-((s q : ℝ)/(g+1))) := by
    rw [← h.npow,mul_neg_one]
    apply h.anti
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    exact_mod_cast hi
  filter_upwards [reprK_le.mpr r, hb, reprK_pow (f (-1)) cap] with i h1 h2 h3
  exact ⟨le_rfl,(pow_le_pow_left₀ zero_le_two h2 cap).trans (h3.ge.trans h1)⟩

lemma gap (hg : g.succ.ble cap = true)
    (p q : ℚ) (hp : Slot.Valid p) (hq : Slot.Valid q) (hlt : p < q) :
    BigOver (giant h g (s q)) (giant h g (s p)) := by
  have r : f (-((s p : ℝ)/(g+1))) ^ cap ≤ f (-((s q : ℝ)/(g+1))) := by
    rw [← h.npow]
    apply h.anti
    rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast grows hp hq hlt) (by positivity)
  have hl := big_large _ _ (start h g hg p hp)
  filter_upwards [reprK_le.mpr r, reprK_pow (f (-((s p : ℝ)/(g+1)))) cap,hl] with _ h1 h2 h3
  exact ⟨h3,h2.ge.trans h1⟩

end Parcel

namespace Facts

variable (x y : K)

theorem sub : x-y = x + -y := sub_eq_add_neg ..
theorem div : x/y = x * y⁻¹ := div_eq_mul_inv ..
theorem smul : x • y = x*y := rfl

theorem absBound : x ≤ |x| ∧ -x ≤ |x| := ⟨le_abs_self _,neg_le_abs _⟩

theorem maxBound : x ≤ max x y ∧ y ≤ max x y := ⟨le_max_left ..,le_max_right ..⟩
theorem maxSplit : max x y = x ∨ max x y = y := by
  rcases le_total x y with h|h
  · right; exact max_eq_right h
  · left; exact max_eq_left h

theorem absSplit : |x| = x ∨ |x| = -x := maxSplit ..

theorem minBound : min x y ≤ x ∧ min x y ≤ y := ⟨min_le_left ..,min_le_right ..⟩
theorem minSplit : min x y = x ∨ min x y = y := by
  rcases le_total x y with h|h
  · left; exact min_eq_left h
  · right; exact min_eq_right h

theorem invSplit :
    (x * x⁻¹ = 1 ∧ ((0 < x ∧ 0 < x⁻¹) ∨ (x < 0 ∧ x⁻¹ < 0))) ∨ (x = 0 ∧ x⁻¹ = 0) := by
  rcases lt_trichotomy 0 x with h|h|h
  · exact Or.inl ⟨mul_inv_cancel₀ h.ne',.inl ⟨h,inv_pos.mpr h⟩⟩
  · simp [← h]
  · exact Or.inl ⟨mul_inv_cancel₀ h.ne,.inr ⟨h,inv_neg''.mpr h⟩⟩

theorem root :
    0 ≤ x.sqrt ∧
    ((0 < x ∧ 0 < x.sqrt ∧ x.sqrt ^ 2 = x) ∨ (x ≤ 0 ∧ x.sqrt = 0)) := by
  refine ⟨x.sqrt_nonneg,?_⟩
  rcases lt_or_ge 0 x with h|h
  · left
    exact ⟨h, K.sqrt_pos.mpr h,K.sq_sqrt h.le⟩
  · right
    exact ⟨h, le_antisymm (not_lt.mp (by rwa [K.sqrt_pos, not_lt])) x.sqrt_nonneg⟩

theorem dialPos (d) (f) (h : Dial d f) (e) : Wrap h x e → 0 < x :=
  fun hw => by rw [hw]; exact h.pos e

theorem natPos (m : ℕ) : (0 : K) < ↑(Nat.succ m) := Nat.cast_pos.mpr m.succ_pos

theorem onePos : 0 < (1:K) := zero_lt_one

theorem sciPos (m e : ℕ) (b : Bool) : (0 : K) < OfScientific.ofScientific m.succ b e := by
  cases b <;> simp [NNRatCast.ofScientific_eq_ite,NNRat.cast_divNat] <;> positivity

theorem posMul : 0 < x → 0 < y → 0 < x*y := mul_pos
theorem posPow (n : ℕ) : 0 < x → 0 < x^n := (pow_pos · _)
theorem posInv : 0 < x → 0 < x⁻¹ := inv_pos.mpr
theorem posEq (h : x = y) : 0 < y → 0 < x := h ▸ id

theorem sign : 0 < x ∨ x < 0 ∨ x = 0 :=
  (lt_trichotomy x 0).elim (fun h => .inr (.inl h)) (Or.elim · (fun h => .inr (.inr h)) .inl)

end Facts

end
end

/-! ## Reification -/

section

open Ultra Ultra.Auction Ultra.Grow ZoomCalc

/-! ## Logic helpers -/
public section
variable (p q r s : Prop)
lemma conj (f : p → r) (g : q → s) : p ∧ q → r ∧ s := And.imp f g
lemma negDisj (f : ¬p → r) (g : ¬q → s) : ¬(p ∨ q) → r ∧ s :=
  fun h => ⟨f (h <| .inl ·), g (h <| .inr ·)⟩
lemma disj (f : p → r) (g : q → s) : p ∨ q → r ∨ s := Or.imp f g
lemma negConj (f : ¬p → r) (g : ¬q → s) : ¬(p ∧ q) → r ∨ s := by
  intro h
  by_cases hp : p
  · exact Or.inr (g (fun hq => h ⟨hp,hq⟩))
  · exact Or.inl (f hp)
lemma dn (f : p → q) : ¬¬p → q := fun h => f (not_not.mp h)

variable [Zoom] (x y : K)
lemma notLe (f : y < x → p) : ¬ x ≤ y → p := fun h => f (not_le.mp h)
lemma notLt (f : y ≤ x → p) : ¬ x < y → p := fun h => f (not_lt.mp h)
lemma notEq (f : x < y → p) (g : y < x → q) : x ≠ y → p ∨ q :=
  fun h => (lt_or_gt_of_ne h).imp f g

lemma absLe : |x| ≤ y ↔ x ≤ y ∧ -x ≤ y := max_le_iff
lemma absLt : |x| < y ↔ x < y ∧ -x < y := max_lt_iff
omit [Zoom] in
lemma posVia (e : p ↔ q) (h : q → r) : p → r := fun h' => h (e.mp h')
omit [Zoom] in
lemma negVia (e : p ↔ q) (h : ¬q → r) : ¬p → r := fun h' => h (mt e.mpr h')

lemma square : 0 ≤ x ^ 2 := sq_nonneg _

lemma ofBase {d : K} {f : ℝ → K} (h : Dial d f) (z : K) (n : ℕ) (g : z = d) :
    Wrap h (z ^ n) ↑n := by rw [g]; exact Wrap.pow h n

end

meta section
open Lean Meta

public structure Config where
  /-- Called on K terms, to return extra proof hints for the task. -/
  extra : Expr → MetaM (Array Expr) := fun _ => pure #[]
  reduce? : Expr → MetaM (Option Expr) := fun _ => pure none
  unfold : Name → Bool := fun _ => false
  aliases : Array Expr := #[]
  /-- Called during reification, to support coefficient plugins. Return
  `(n,d,pf,pos)` where `n,d` represent numerator and denominator
  (Seq coefficient monomials), `pf : View x n d`, `pos : 0 < x`. -/
  stamped : Expr → MetaM (Option (Expr × Expr × Expr × Expr)) := fun _ => pure none

/-- Engine inputs. Rules have positive ∧/∨ trees and `Claim` leaves. -/
public structure Task where
  slots : Array Expr
  hierarchy : Hierarchy
  rules : Array Rule
  /-- Soft optional splits, e.g. signs of factors appearing. -/
  soft : Array Rule

structure DialArg where
  d : Expr
  f : Expr
  proof : Expr

structure Blocks where
  req : Expr
  design : Expr
  block : Expr
  deriving BEq

structure Alias where
  y : Expr
  pf : Expr

abbrev PM := PersistentHashMap

structure Ctx extends Config where
  zoom : Expr
  grid : Nat := 1
  dial : Option DialArg := none
  aliasTbl : PM Expr Alias := {}

structure Pile where
  n : Expr
  d : Expr
  pf : Expr

structure Mono where
  e : Expr
  pf : Expr

structure Frac extends Pile where
  /-- The Pos invariant: both numerator and denominator are pure
  coefficient **monomials**, no non-slot atom. -/
  pos? : Option Expr := none

structure Extra where
  type : Expr
  pf : Expr
  priority : Nat := 1
  soft : Bool := false

structure Cache where
  head : PM Expr Expr := {}
  mono : PM Expr (Option Mono) := {}
  keys : PM Expr (Option Rat) := {}

structure Bag where
  cache : Cache := {}
  views : PM Expr Frac := {}
  piles : PM (Expr × Rat) (Option Pile) := {}
  maps : PM (Expr × Bool) Rule := {}
  /-- Ordinary unknowns to share definitionally equal leaves. -/
  atoms : PM Expr (Array Expr) := {}
  extra : Array Extra := #[]
  need : Nat := 1
  slots : Array (Rat × Expr) := #[]
  blocks : Option Blocks := none

abbrev M := ReaderT Ctx (StateRefT Bag MetaM)

def zz : M Expr := return (← read).zoom
def unit : Expr := mkConst ``one
def truth : Expr := mkConst ``rflTrue

def cc (n : Name) (args : Array Expr) : M Rule := do
  return ⟨resultType (← getConstInfo n).type args, call n args,0⟩

def zc (n : Name) (args : Array Expr) : M Rule := do
  cc n (#[← zz] ++ args)

/-- Cheap mismatch guard. Like price, we expect the ordinary notation,
canonical typeclass instances, and fully elaborated terms.
-/
def expect (x y : Expr) : M Unit := do
  unless x == y do
    unless (← withTransparency .all (isDefEq x y)) do
      throwError "ksolve: unexpected syntax: {y} is not {x}"

def ensureK (x : Expr) : M Unit := do
  expect (call ``K #[← zz]) (← inferType x)

def cv (x : Expr) (n : Name) (args : Array Expr) (pos : Option Expr := none) :
    M Frac := do
  let r ← zc n args
  let t := r.type
  expect x (t.getArg! 1)
  return { n := t.getArg! 2, d := t.getArg! 3, pf := r.proof, pos? := pos }

partial def head (x : Expr) : M Expr := withIncRecDepth do
  if let some y := (← get).cache.head.find? x then return y
  checkSystem "ksolve"
  let y := Build.head x
  let y ←
    match ← (Build.reduce? y).run' { settings := { unfold := (← read).unfold } } with
    | some z => head z
    | none => match ← (← read).reduce? y with
      | some z => head z
      | none => pure y
  modify fun s => { s with cache.head := s.cache.head.insert x y }
  return y

def exactAlias? (x : Expr) : M (Option Alias) := return (← read).aliasTbl.find? x

/-! ### Parsing slot-valued terms -/

def dargs : M (Array Expr) := do
  let some d := (← read).dial | throwError "ksolve: no dial"
  return #[d.d,d.f,d.proof]

def makeMono (x : Expr) (n : Name) (args : Array Expr) : M (Option Mono) := do
  let r ← zc n ((← dargs) ++ args)
  expect x r.type.appFn!.appArg!
  return some ⟨r.type.appArg!,r.proof⟩

partial def mono (d : DialArg) (x : Expr) : M (Option Mono) := withIncRecDepth do
  let x ← head x
  if let some a := (← get).cache.mono.find? x then return a
  checkSystem "ksolve"
  ensureK x
  let a ← go x
  modify fun s => { s with cache.mono := s.cache.mono.insert x a }
  return a
where
  go (x : Expr) : M (Option Mono) := do
    if let some a ← exactAlias? x then
      let some b ← mono d a.y | return none
      return ← makeMono x ``Wrap.eq #[x,a.y,b.e,a.pf,b.pf]
    if x.isApp && x.appFn! == d.f then return ← makeMono x ``Wrap.lift #[x.appArg!]

    match_expr (meta := false) x with
    | HPow.hPow _ β _ _ y n =>
      unless β.isConstOf ``Nat do return none
      let y' ← head y
      let base ← head d.d
      if y' == base then return ← makeMono x ``Wrap.pow #[n]
      let some a ← exactAlias? y' | return none
      if (← head a.y) != base then return none
      makeMono x ``ofBase #[y,n,a.pf]
    | K.sqrt _ y =>
      let some m ← mono d y | return none
      makeMono x ``Wrap.sqrt #[y,m.e,m.pf]
    | _ => return none

structure Ratio where
  m : Nat
  n : Nat
  pf : Expr

def numeral? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else none

def decimal? (e : Expr) : Option (Nat × Bool × Nat) := do
  guard (e.isAppOfArity ``OfScientific.ofScientific 5)
  let m ← (e.getArg! 2).rawNatLit?
  let n ← e.appArg!.rawNatLit?
  guard (n ≤ 256)
  let b := e.getArg! 3
  if b.isConstOf ``Bool.true then return (m,true,n)
  guard (b.isConstOf ``Bool.false)
  return (m,false,n)

def ratio? (p : Expr) : M (Option Ratio) := do
  let p ← head p
  let mk (m n : Nat) (name : Name) (args : Array Expr) : M (Option Ratio) := do
    let r ← cc name args
    expect p r.type.appArg!
    return some ⟨m,n,r.proof⟩
  if let some k := numeral? p then
    if k == 0 then return none
    if k == 1 then mk 1 1 ``Parcel.ratioOne #[]
    else mk k 1 ``Parcel.ratioNat #[num k]
  else
    match decimal? p with
    | some (m,true,e) => mk m (10^e) ``Parcel.ratioSciNeg #[num m, num e]
    | some (m,false,e) => mk (m*10^e) 1 ``Parcel.ratioSciPos #[num m, num e]
    | none => return none

def gargs : M (Array Expr) := do
  return (← dargs).push (num ((← read).grid - 1))

def carve (k : Rat) : Expr := num k.num.toNat

def slot? (n : Expr) : M (Option Expr) := do
  let n ← head n
  match_expr (meta := false) n with
  | Block.s req design b x =>
    let key ←
      if let some k := (← get).cache.keys.find? x then pure k
      else do
        let k ← Market.readKey? x
        modify fun st => { st with cache.keys := st.cache.keys.insert x k }
        pure k
    let some k := key | return none
    let B : Blocks := ⟨req,design,b⟩
    if let some prev := (← get).blocks then
      unless prev == B || ((← withImplicit (isDefEq prev.req req)) &&
          (← withImplicit (isDefEq prev.design design)) &&
          (← withImplicit (isDefEq prev.block b))) do throwError "ksolve: incompatible block slots"
    if let some (_,m) := (← get).slots.find? (·.1 == k) then return some m
    modify fun st => { st with blocks := B, slots := st.slots.push (k,n) }
    return some n
  | _ => return none

def pcl (x : Expr) (n : Name) (args : Array Expr) : M (Option Pile) := do
  let r ← zc n ((← gargs) ++ args)
  expect x (r.type.getArg! 5)
  return some ⟨r.type.appFn!.appArg!,r.type.appArg!,r.proof⟩

partial def parcel (x : Expr) (k : Rat) : M (Option Pile) := withIncRecDepth do
  let x ← head x
  if let some a := (← get).piles.find? (x,k) then return a
  checkSystem "ksolve"
  expect (mkConst ``Real) (← inferType x)
  if k.num.natAbs.log2 > 4096 || k.den.log2 > 4096 then throwError "ksolve: exponents too large"
  let a ← go x k
  modify fun st => { st with
    piles := st.piles.insert (x,k) a,
    need := if a.isSome then st.need.lcm k.den else st.need }
  return a
where
  changeOf (p : Expr) (k l : Rat) (r : Ratio) : Expr :=
    call ``Parcel.changeOf #[p,carve k,carve l,num r.m,num r.n,r.pf,truth]

  go (x : Expr) (k : Rat) : M (Option Pile) := do
    let mk := pcl x
    let add (op : Name) (y z : Expr) : M (Option Pile) := do
      let some a ← parcel y k | return none
      let some b ← parcel z k | return none
      mk op #[y,z,carve k,a.n,a.d,b.n,b.d,a.pf,b.pf]
    let mult (op : Name) (e p : Expr) (r : Ratio) : M (Option Pile) := do
      let l := k * r.m / r.n
      let some a ← parcel e l | return none
      mk op #[e,p,carve k,carve l,a.n,a.d,changeOf p k l r,a.pf]
    if numeral? x == some 0 then return ← mk ``Parcel.zero #[carve k]
    match_expr (meta := false) x with
    | HAdd.hAdd _ _ _ _ y z => add ``Parcel.add y z
    | HSub.hSub _ _ _ _ y z => add ``Parcel.sub y z
    | Neg.neg _ _ y =>
      let some a ← parcel y k | return none
      mk ``Parcel.neg #[y,carve k,a.n,a.d,a.pf]
    | HMul.hMul _ _ _ _ y z =>
      if let some r ← ratio? y then return ← mult ``Parcel.mulLeft z y r
      if let some r ← ratio? z then return ← mult ``Parcel.mulRight y z r
      let y ← head y
      unless y.isAppOfArity ``Neg.neg 3 do return none
      let e := y.appArg!
      -- Require standard real operations throughout.
      expect (mkConst ``Real) (← inferType e)
      expect (mkConst ``Real) (← inferType z)
      let some a ← parcel (← mkAppM ``HMul.hMul #[e,z]) k | return none
      mk ``Parcel.negMul #[e,z,carve k,a.n,a.d,a.pf]
    | HDiv.hDiv _ _ _ _ y p =>
      let some r ← ratio? p | return none
      if r.m == 0 then return none
      let l := k * r.n / r.m
      let some a ← parcel y l | return none
      let pos := call ``Parcel.ratioPos #[p, num (r.m-1), num r.n,r.pf]
      mk ``Parcel.div #[y,p,carve k,carve l,a.n,a.d,changeOf p l k r,pos,a.pf]
    | Nat.cast _ _ n =>
      let some n ← slot? n | return none
      mk ``Parcel.slot #[carve k,n]
    | _ => return none

def asSlot (x : Expr) : M (Option Frac) := do
  let some d := (← read).dial | return none
  let some m ← mono d x | return none
  let some p ← parcel m.e (← read).grid | return none
  let pos := call ``Facts.dialPos #[← zz,x,d.d,d.f,d.proof,m.e,m.pf]
  return some (← cv x ``Parcel.send ((← gargs) ++ #[m.e,p.n,p.d,x,m.pf,p.pf]) pos)

/-! ### Other K terms -/

def queue (r : Extra) : M Unit :=
  modify fun s => { s with extra := s.extra.push r }

def rule (n : Name) (args : Array Expr) (priority := 1) (soft := false) : M Unit := do
  let r ← zc n args
  queue ⟨r.type,r.proof,priority,soft⟩

def sign (x : Expr) (a : Frac) : M Unit :=
  if a.pos?.isSome then pure ()
  else rule ``Facts.sign #[x] 4 true

def literal? (x : Expr) : M (Option Frac) := do
  let z ← zz
  if let some k := numeral? x then
    if k == 0 then return some (← cv x ``View.zero #[])
    if k == 1 then return some (← cv x ``View.posOne #[] (call ``Facts.onePos #[z]))
    return some (← cv x ``View.ofNat #[num k] (call ``Facts.natPos #[z,num (k-1)]))
  let some (m,b,e) := decimal? x | return none
  let pos := if m == 0 then none else some (call ``Facts.sciPos #[z,num (m-1),num e,toExpr b])
  let v ← cv x (if b then ``View.sciNeg else ``View.sciPos) #[num m, num e] pos
  let v := if b then { v with d := call ``nat #[num (10^e)] }
    else { v with n := call ``nat #[num (m * 10^e)] }
  return some v

def atom (x : Expr) : M Frac := do
  let k := x.getAppFn
  let xs := (← get).atoms.findD k #[]
  for y in xs do
    if ← withImplicit (isDefEq x y) then
      return ← cv y ``View.atom #[y]
  modify fun s => { s with atoms := s.atoms.insert k (xs.push x) }
  cv x ``View.atom #[x]

def binary (x y : Expr) (a b : Frac) :=
  #[x,y,a.n,a.d,b.n,b.d,a.pf,b.pf]

partial def view (x : Expr) : M Frac := withIncRecDepth do
  let x ← head x
  if let some a := (← get).views.find? x then return a
  checkSystem "ksolve"
  ensureK x
  let a ← parse x
  for pf in ← (← read).extra x do
    queue { pf, type := ← inferType pf }
  modify fun s => { s with views := s.views.insert x a }
  return a
where
  eq (x : Expr) (e : Alias) : M Frac := do
    let a ← view e.y
    let z ← zz
    cv x ``View.eq #[x,e.y,a.n,a.d,e.pf,a.pf]
      (a.pos?.map fun p => call ``Facts.posEq #[z,x,e.y,e.pf,p])

  rewrite (x : Expr) (n : Name) (y w : Expr) : M Frac := do
    ensureK y
    ensureK w
    let r ← zc n #[y,w]
    expect x r.type.appFn!.appArg!
    eq x ⟨r.type.appArg!,r.proof⟩

  parse (x : Expr) : M Frac := do
    if let some e ← exactAlias? x then return ← eq x e
    if let some a ← literal? x then return a
    if let some a ← asSlot x then return a
    if let some (n,d,pf,pos) ← (← read).stamped x then return { n,d,pf,pos? := some pos }
    let z ← zz
    match_expr (meta := false) x with
    | HAdd.hAdd _ _ _ _ y w =>
      let a ← view y
      let b ← view w
      if a.d == b.d then
        cv x ``View.addEq #[y,w,a.n,a.d,b.n,a.pf,b.pf]
      else cv x ``View.add (binary y w a b)
    | HSub.hSub _ _ _ _ y w => rewrite x ``Facts.sub y w
    | HDiv.hDiv _ _ _ _ y w => rewrite x ``Facts.div y w
    | HSMul.hSMul α _ _ _ y w =>
      if α.isAppOf ``K then rewrite x ``Facts.smul y w
      else atom x
    | Neg.neg _ _ y =>
      let a ← view y
      cv x ``View.neg #[y,a.n,a.d,a.pf]
    | HMul.hMul _ _ _ _ y w =>
      let a ← view y
      let b ← view w
      let pos := (a.pos?.bind fun p => b.pos?.map fun q => call ``Facts.posMul #[z,y,w,p,q])
      if a.pos?.isNone && b.pos?.isNone then
        sign y a
        sign w b
      cv x ``View.mul (binary y w a b) pos
    | Inv.inv _ _ y =>
      let a ← view y
      match a.pos? with
      | some p =>
        cv x ``View.inv #[y,a.n,a.d,a.pf,p] (call ``Facts.posInv #[z,y,p])
      | none =>
        rule ``Facts.invSplit #[y]
        atom x
    | HPow.hPow _ β _ _ y n =>
      unless β.isConstOf ``Nat do return ← atom x
      let some k := n.nat? | return ← atom x
      let a ← view y
      let pos := a.pos?.map fun p => call ``Facts.posPow #[z,y,num k,p]
      sign y a
      -- Can help generate intermediate factors, e.g. to reach x^4.
      if k >= 3 && k <= 6 && pos.isNone then rule ``square #[y]
      cv x ``View.pow #[y,a.n,a.d,num k,a.pf] pos
    | K.sqrt _ y =>
      ensureK y
      rule ``Facts.root #[y]
      atom x
    | K.sin _ y =>
      ensureK y
      rule ``K.abs_sin_le_one #[y]
      atom x
    | K.cos _ y =>
      ensureK y
      rule ``K.abs_cos_le_one #[y]
      atom x
    | Max.max _ _ y w =>
      ensureK y; ensureK w
      rule ``Facts.maxBound #[y,w]
      rule ``Facts.maxSplit #[y,w] 2
      atom x
    | Min.min _ _ y w =>
      ensureK y; ensureK w
      rule ``Facts.minBound #[y,w]
      rule ``Facts.minSplit #[y,w] 2
      atom x
    | _root_.abs _ _ _ y =>
      ensureK y
      rule ``Facts.absBound #[y]
      rule ``Facts.absSplit #[y] 2
      atom x
    | _ => atom x

/-! ### Propositions: map from a proof of p (or of ¬p) to an Engine rule -/

def diff (x y : Expr) : M Frac := do
  let a ← view y
  let b ← view x
  let neg ← zc ``View.neg #[x,b.n,b.d,b.pf]
  let b : Frac := { n := neg.type.appFn!.appArg!, d := b.d, pf := neg.proof }
  let nx := neg.type.getArg! 1
  let r ←
    if a.d == b.d then
      zc ``View.addEq #[y,nx,a.n,a.d,b.n,a.pf,b.pf]
    else zc ``View.add (binary y nx a b)
  return { n := r.type.appFn!.appArg!, d := r.type.appArg!, pf := r.proof }

partial def parseProp (p : Expr) (negative := false) : M Rule := withIncRecDepth do
  let p ← head p
  if let some r := (← get).maps.find? (p,negative) then return r
  checkSystem "ksolve"
  let r ← parse p negative
  expect (if negative then mkNot p else p) r.type.bindingDomain!
  modify fun s => { s with maps := s.maps.insert (p,negative) r }
  return r
where
  cmp (n : Name) (x y : Expr) : M Rule := do
    let d ← diff x y
    zc n #[x,y,d.n,d.d,d.pf]
  out (r : Rule) := r.type.bindingBody!
  parse (p : Expr) (negative : Bool) : M Rule := do
    let pair (n : Name) (a b : Expr) : M Rule := do
      let l ← parseProp a negative
      let r ← parseProp b negative
      cc n #[a,b,out l,out r,l.proof,r.proof]
    let abs? (name : Name) (x y : Expr) : M (Option Rule) := do
      let_expr _root_.abs _ _ _ z := (← head x) | return none
      ensureK z; ensureK y
      let e ← zc name #[z,y]
      let r ← parseProp e.type.appArg! negative
      return some (← cc (if negative then ``negVia else ``posVia)
        #[e.type.appFn!.appArg!,e.type.appArg!,out r,e.proof,r.proof])
    let le (x y : Expr) : M Rule := do
      if let some r ← abs? ``absLe x y then return r
      unless negative do return ← cmp ``View.cmpLe x y
      let r ← cmp ``View.cmpLt y x
      cc ``notLe #[out r,← zz,x,y,r.proof]
    let lt (x y : Expr) : M Rule := do
      if let some r ← abs? ``absLt x y then return r
      unless negative do return ← cmp ``View.cmpLt x y
      let r ← cmp ``View.cmpLe y x
      cc ``notLt #[out r,← zz,x,y,r.proof]
    match_expr (meta := false) p with
    | And a b => pair (if negative then ``negConj else ``conj) a b
    | Or a b => pair (if negative then ``negDisj else ``disj) a b
    | Not a =>
      let r ← parseProp a (!negative)
      if negative then cc ``dn #[a,out r,r.proof]
      else return r
    | LE.le _ _ x y => le x y
    | LT.lt _ _ x y => lt x y
    | GE.ge _ _ x y => le y x
    | GT.gt _ _ x y => lt y x
    | Ne _ x y => parseProp (mkNot (← mkEq x y)) negative
    | Eq _ x y =>
      unless negative do return ← cmp ``View.cmpEq x y
      let l ← cmp ``View.cmpLt x y
      let r ← cmp ``View.cmpLt y x
      cc ``notEq #[out l,out r,← zz,x,y,l.proof,r.proof]
    | _ => throwError "ksolve: expected K comparisons or propositional combinations, got {p}"

def setDial (pf : Expr) : M DialArg := do
  let p ← head (← instantiateMVars (← inferType pf))
  match_expr (meta := false) p with
  | Dial z d f =>
    expect (← zz) z
    return ⟨d,f,pf⟩
  | And l _ =>
    let_expr LT.lt _ _ _ d := (← head l) | bad p
    ensureK d
    let r ← zc ``auto #[d]
    expect p r.type.bindingDomain!
    return ⟨d,r.type.bindingBody!.appArg!, mkApp r.proof pf⟩
  | _ => bad p
where
  bad (p : Expr) : M DialArg := throwError "ksolve: expected Dial or d inequalities, got {p}"

def setAlias (as : PM Expr Alias) (pf : Expr) : M (PM Expr Alias) := do
  let p ← head (← instantiateMVars (← inferType pf))
  let_expr Eq _ x y := p | throwError "ksolve: expected equality"
  ensureK x
  return as.insert (← head x) ⟨y,pf⟩

def initCtx (d : Option Expr) (cfg : Config) : MetaM Ctx := do
  let ctx := { cfg with zoom := ← synthInstance (mkConst ``Zoom) : Ctx }
  let parse : M Ctx := do
    return { ctx with
      dial := ← d.mapM setDial,
      aliasTbl := ← cfg.aliases.foldlM setAlias {} }
  ((parse.run ctx).run' {})

def readRules (hs : Array Expr) : M (Array Rule × Array Rule) := do
  for h in hs do
    let p ← instantiateMVars (← inferType h)
    unless ← isProp p do throwError "ksolve: not a proof {h}"
    queue ⟨p,h,0,false⟩
  let mut i := 0
  let mut hard := #[]
  let mut soft := #[]
  repeat
    let some e := (← get).extra[i]? | break
    if i ≥ 1024 then throwError "ksolve: too many facts"
    let r ← parseProp e.type
    let r : Rule := ⟨r.type.bindingBody!,mkApp r.proof e.pf,e.priority⟩
    if e.soft then soft := soft.push r else hard := hard.push r
    i := i+1
  return (hard,soft)

def hierarchy : M (Array Expr × Hierarchy) := do
  let some b := (← get).blocks | return (#[],⟨1,fun _ _ => default⟩)
  let xs := (← get).slots.qsort fun x y => x.1 < y.1
  let args := #[← zz] ++ (← gargs)
  let atoms := xs.map fun x => call ``Parcel.giant (args.push x.2)
  let args := args ++ #[b.req,b.design,b.block,truth]
  let gap (x y : Auction.Atom) : Expr :=
    let q := xs[x.id-1]!.1
    if y.id == 0 then
      call ``Parcel.start (args ++ #[Market.keyExpr q, Market.validProof q])
    else
      let p := xs[y.id-1]!.1
      call ``Parcel.gap (args ++ #[Market.keyExpr p, Market.keyExpr q,
        Market.validProof p,Market.validProof q,Market.ltProof p q])
  return (atoms,⟨atoms.size + 1,gap⟩)

/-- Collect proof hints (including e.g. negation of a goal).
Grid for slot roots: denominator 1 when possible, retry once using
the denominators encountered; taking it too large can unnecessarily
increase powers appearing in the certificate. In a pass with the
wrong grid, parcel parse results need not have valid proof fields;
we discard them. -/
public def parse (hs : Array Expr) (d : Option Expr) (cfg : Config) : MetaM Task := do
  let ctx ← initCtx d cfg
  let mut grid := 1
  let mut cache := {}
  for _ in [:2] do
    if grid > 2^256 then throwError "ksolve: grid too large"
    let ctx := { ctx with grid := grid }
    let ((rules, soft),s) ← (readRules hs ctx).run { cache }
    if s.need == 1 then
      let (slots,h) ← (hierarchy ctx).run' s
      return { slots, hierarchy := h, rules, soft }
    cache := s.cache
    grid := s.need
  throwError "ksolve: wrong grid"

end
end

/-! ## Search -/

open Ultra Ultra.Auction Ultra.Grow

public lemma split (p q : Prop) (h : p ∨ q) (l : p → False) (r : q → False) : False := h.elim l r

meta section

open Lean

structure State where
  e : Engine
  known : PersistentHashSet Expr := {}
  splits : Array Rule := #[]

partial def step (s : State) (r : Rule) : CoreM State := do
  let ⟨p,h,i⟩ := r
  if s.known.contains p then return s
  let s := { s with known := s.known.insert p }
  match_expr (meta := false) p with
  | Claim t x =>
    let tag := if t.isConstOf ``Tag.weak then Tag.weak else if t.isConstOf ``Tag.strict then
      Tag.strict else Tag.zero
    return { s with e := ← s.e.add tag x h }
  | Or _ _ => return { s with splits := s.splits.push r }
  | And p q =>
    let s ← step s ⟨p,.proj ``And 0 h,i⟩
    step s ⟨q,.proj ``And 1 h,i⟩
  | _ => throwError "ksolve: bad input {p}"

def pick (s : State) : Option Rule := Id.run do
  let mut best := none
  for r in s.splits do
    if best.any (·.priority ≤ r.priority) then continue
    unless s.known.contains r.type.appArg! || s.known.contains r.type.appFn!.appArg! do
      best := some r
  return best

inductive Mode
| light | normal

abbrev Search := StateRefT Nat CoreM

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve

partial def solve (mode : Mode) (hier : Hierarchy) (s : State) :
    Search (Option Expr) := withIncRecDepth do
  checkSystem "ksolve"
  if (← get) == 0 then return none
  modify (·-1)
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve] "{s.e.entries.size} rows"
  let e ← match mode with
    | .light => (s.e.lightSolve hier).run
    | .normal => (s.e.fullSolve hier).run
  match e with
  | .error p => return some p
  | .ok e =>
    let some r := pick s | return none
    let s := { s with e := e }
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve] "split[{r.priority}]"
    let x := r.type.appFn!.appArg!
    let y := r.type.appArg!
    let h := mkFVar (← mkFreshFVarId)
    let branch (p : Expr) := step s ⟨p,h,r.priority⟩
    let some px ← solve mode hier (← branch x) | return none
    unless px.containsFVar h.fvarId! do return some px
    let some py ← solve mode hier (← branch y) | return none
    unless py.containsFVar h.fvarId! do return some py
    let lamb (p b : Expr) := mkLambda `h .default p (b.abstract #[h])
    return some (call ``split #[x,y,r.proof,lamb x px,lamb y py])

public def refute (t : Task) : CoreM Expr := do
  let s ← t.rules.foldlM step { e := Engine.init t.slots {} }
  if let some p ← (solve .light t.hierarchy s).run' 12 then return p
  let s ← t.soft.foldlM step s
  if let some p ← (solve .normal t.hierarchy s).run' 200 then return p
  throwError "ksolve: no contradiction"

open Meta in
public def prove (p : Expr) (hs : Array Expr) (d : Option Expr) (cfg : Config) : MetaM Expr :=
  if (Build.head p).isConstOf ``False then do refute (← parse hs d cfg)
  else withLocalDeclD `hn (mkNot p) fun h => do
    let pf ← refute (← parse (#[h] ++ hs) d cfg)
    return call ``Classical.byContradiction #[p, ← mkLambdaFVars #[h] pf]

open Meta Elab Tactic

public def eval (cfg : Config) (hs : Array Term) (d : Option Term) (as : Array Term) :
    TacticM Unit := closeMainGoalUsing `ksolve fun p _ => do
  let elab1 (stx : Term) := elabTerm stx none
  let d ← d.mapM elab1
  let hs ← hs.mapM elab1
  let as ← as.mapM elab1
  liftMetaM <| withNewMCtxDepth do
    prove (← instantiateMVars p) (← hs.mapM instantiateMVars)
      (← d.mapM instantiateMVars) { cfg with
        aliases := cfg.aliases ++ (← as.mapM instantiateMVars) }

public section

/-- K inequalities and slot powers, see module header. -/
scoped syntax &"ksolve" (" (" &"dial" " := " term ")")? " [" term,* "]"
    (" with " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ksolve $[(dial := $d)]? [$hs,*] $[with [$as,*]]?) =>
    eval {} hs.getElems d (as.map (·.getElems) |>.getD #[])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve
