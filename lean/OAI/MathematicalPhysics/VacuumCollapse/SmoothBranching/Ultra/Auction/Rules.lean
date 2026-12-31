module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Film

/-!
# Rules for `price`

Extending `Grow.Rules`. Propositional rules are phrased positively: their conclusions
are a conjunction/disjunction tree, implication from an atom, or atom. LP-bound
atoms are `Claim`, `Later` of a claim, `Le`/`¬Le`. The proof search in
`Search` knows some of the rules as schemas to fire on atoms like `ET x y` when
they are learned.

See also the end of this file for the lemmas used in reification, going from
user syntax (in particular, nat expressions) to the sequence language.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction

set_option autoImplicit false

@[expose] public section

noncomputable section

open Real Ultra Ultra.Grow Film

local notation:65 x:66 " -ₛ " y:66 => plus x (neg y)
local notation:50 x:51 " ⪯ " y:51 => Le Tolerance.exact x y
local notation:50 x:51 " ≐ₛ " y:51 => Claim Tag.zero (x -ₛ y)

/-! ## Arithmetic rules -/

lemma claim_le (x y : Seq) (h : x ⪯ y) : Claim .weak (y -ₛ x) :=
  Ev.mono h fun hx => sub_nonneg.mpr hx

lemma claim_notLe (x y : Seq) (h : ¬ x ⪯ y) : Claim .strict (x -ₛ y) :=
  Ev.mono (notEL x y h) fun hx => sub_pos.mpr hx

lemma claim_eq (x y : Seq) (h : EE x y) : x ≐ₛ y :=
  Ev.mono h fun hx => sub_eq_zero.mpr hx

lemma claim_pair (x y : Seq) (h : x ⪯ y ∧ y ⪯ x) : x ≐ₛ y :=
  claim_eq _ _ ((Ev.and h.1 h.2).mono fun p => le_antisymm p.1 p.2)

lemma le_row (x y : Seq) (h : EL x y) : Claim .weak (y -ₛ x) := claim_le x y h

lemma lt_row (x y : Seq) (h : ET x y) : ¬ y ⪯ x :=
  ev_not.mp (Ev.mono h fun h => h.not_ge)

lemma p_row (x : Seq) (p : P x) :
    Claim .weak x ∧ (NZ x → ¬ x ⪯ nil) ∧ (N x → Claim .zero x ∧ Claim .zero (v x)) := by
  refine ⟨p, fun h => ?_, fun n => ?_⟩
  · exact lt_row _ _ ((Ev.and p h).mono fun k => k.1.lt_of_ne (Ne.symm k.2))
  · have e : Ev (x inferInstance = 0) := (Ev.and n p).mono fun k => le_antisymm k.1 k.2
    exact ⟨e, e.mono fun e => (congrArg log e).trans log_zero⟩

lemma n_row (x : Seq) (n : N x) :
    Claim .weak (neg x) ∧ (NZ x → ¬ nil ⪯ x) :=
  ⟨Ev.mono n fun n => neg_nonneg.mpr n,
    fun h => lt_row _ _ ((Ev.and n h).mono fun k => k.1.lt_of_ne k.2)⟩

/-! Integer tightening. -/

def Whole (x : Seq) : Prop := Ev (∃ k : ℤ, x inferInstance = k)

lemma whole_eq (x y : Seq) (h : EE x y) :
    (Whole x → Whole y) ∧ (Whole y → Whole x) :=
  ⟨fun g => (Ev.and g h).mono fun p => p.1.imp fun _ e => p.2.symm.trans e,
    fun g => (Ev.and g h).mono fun p => p.1.imp fun _ e => p.2.trans e⟩

lemma round (x y : Seq) (h : ¬ x ⪯ y) (hx : Whole x) (hy : Whole y) :
    Claim .weak ((x -ₛ y) -ₛ one) := by
  filter_upwards [notEL x y h, hx, hy] with i hi xi yi
  obtain ⟨m,xm⟩ := xi
  obtain ⟨n,yn⟩ := yi
  change 0 ≤ x i - y i - 1
  rw [xm, yn] at hi ⊢
  have : 0 ≤ m - n - 1 := by
    have := Int.cast_lt.mp hi
    omega
  exact_mod_cast this

/-! ## Powers -/

-- Real powers get their log law when the base is nonnegative OR the exponent is integral.

lemma whole_power (x y : Seq) (hy : Whole y) :
    (v (power x y)) ≐ₛ (times (v x) y) ∧ (NZ x → NZ (power x y)) := by
  constructor
  · apply claim_eq
    filter_upwards [hy] with i hi
    obtain ⟨k, hk⟩ := hi
    change log (x i ^ y i) = log (x i) * y i
    rw [hk, rpow_intCast, log_zpow, mul_comm]
  · intro h
    filter_upwards [hy,h] with i hi hx
    obtain ⟨k, hk⟩ := hi
    change x i ^ y i ≠ 0
    rw [hk, rpow_intCast]
    exact zpow_ne_zero _ hx

lemma power_misc (x y : Seq) :
    (Fixed x → Fixed y → Fixed (power x y)) ∧
    (NZ (power x y) → NZ y → NZ x) ∧
    (P y → N y → EE (power x y) one) := by
  refine ⟨fun h g => h.binary g (· ^ ·), ?_, ?_⟩
  · intro h g
    filter_upwards [h,g] with i hi gi hx
    simp [power, hx, gi] at hi
  · intro p n
    filter_upwards [p,n] with i pi ni
    simp [power, le_antisymm ni pi, one]

lemma pow_misc (x : Seq) (n : ℕ) :
    (Fixed x → Fixed (pow x n)) ∧ (Whole x → Whole (pow x n)) := by
  refine ⟨fun h => h.unary (· ^ n), fun h => ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨k,hk⟩ := hi
  exact ⟨k^n, by rw [pow, hk, Int.cast_pow]⟩

lemma root_misc (x : Seq) :
    (Fixed x → Fixed (root x)) ∧ (P x → times (root x) (root x) ≐ₛ x) := by
  refine ⟨fun h => h.unary sqrt, fun p => ?_⟩
  apply claim_eq
  exact Ev.mono p fun p => mul_self_sqrt p

lemma inv_misc (x : Seq) :
    (Fixed x → Fixed (inv x)) ∧ (NZ x → times (inv x) x ≐ₛ one) :=
  ⟨fun h => h.unary (·⁻¹), fun h => claim_eq _ _ (Ev.mono h fun h => inv_mul_cancel₀ h)⟩

lemma mul_misc (x y : Seq) :
    (Fixed x → Fixed y → Fixed (times x y)) ∧ (Whole x → Whole y → Whole (times x y)) := by
  refine ⟨fun h g => h.binary g (· * ·), fun h g => ?_⟩
  filter_upwards [h,g] with i hx hy
  obtain ⟨m,xm⟩ := hx
  obtain ⟨n,yn⟩ := hy
  exact ⟨m*n, by rw [times, xm, yn, Int.cast_mul]⟩

/-! ## Sums -/

lemma neg_misc (x : Seq) :
    (Fixed x → Fixed (neg x)) ∧ (Whole x → Whole (neg x)) := by
  refine ⟨fun h => h.unary (- ·), fun h => ?_⟩
  filter_upwards [h] with i hx
  obtain ⟨m,xm⟩ := hx
  exact ⟨-m, by rw [neg, xm, Int.cast_neg]⟩

lemma mag_misc (x : Seq) :
    (Fixed x → Fixed (mag x)) ∧ (P x → mag x ≐ₛ x) ∧ (N x → mag x ≐ₛ neg x) ∧
    (Whole x → Whole (mag x)) := by
  refine ⟨fun h => h.unary abs, fun p => claim_eq _ _ (Ev.mono p abs_of_nonneg),
    fun n => claim_eq _ _ (Ev.mono n abs_of_nonpos), fun h => ?_⟩
  filter_upwards [h] with i hx
  obtain ⟨m,xm⟩ := hx
  exact ⟨|m|, by rw [mag, xm, Int.cast_abs]⟩

lemma add_misc (x y : Seq) :
    (Fixed x → Fixed y → Fixed (plus x y)) ∧ (Whole x → Whole y → Whole (plus x y)) := by
  refine ⟨fun h g => h.binary g (· + ·), fun h g => ?_⟩
  filter_upwards [h,g] with i hx hy
  obtain ⟨m,xm⟩ := hx
  obtain ⟨n,yn⟩ := hy
  exact ⟨m+n, by simp [plus, xm, yn]⟩

local notation "near " x:arg y:arg => (NZ x → v x ⪯ plus (v y) one)
local notation "either " x:arg y:arg z:arg => (NZ x →
  (NZ y ∧ near x y ∧ near z y) ∨ (NZ z ∧ near x z ∧ near y z))

lemma near_aux (x y : Seq) (h : Ev (|x inferInstance| ≤ |y inferInstance| + |y inferInstance|))
    (hx : NZ x) : NZ y ∧ v x ⪯ plus (v y) one := by
  change Ev _ ∧ Ev _
  rw [← ev_and]
  filter_upwards [h,hx] with i hi ha
  have hb : y i ≠ 0 := by intro g; simp [g,ha] at hi
  refine ⟨hb, exp_le_exp.mp ?_⟩
  change exp (log (x i)) ≤ exp (log (y i) + 1)
  rw [exp_add, exp_log_eq_abs ha, exp_log_eq_abs hb]
  rw [← mul_two] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    (by simpa [one_add_one_eq_two] using add_one_le_exp 1) (abs_nonneg _))

lemma either_of_add (x y z : Seq) (h : ∀ i, |x i| ≤ |y i| + |z i|) : either x y z := by
  intro hx
  rcases ev_or.mp (Ev.of_forall (le_total |z inferInstance| |y inferInstance|)) with g|g
  · left
    have p := near_aux x y (g.mono fun t => (h _).trans (by gcongr)) hx
    exact ⟨p.1, fun _ => p.2, fun k => (near_aux z y (g.mono fun t =>
      t.trans (le_add_of_nonneg_right (abs_nonneg _))) k).2⟩
  · right
    have p := near_aux x z (g.mono fun t => (h _).trans (by gcongr)) hx
    exact ⟨p.1, fun _ => p.2, fun k => (near_aux y z (g.mono fun t =>
      t.trans (le_add_of_nonneg_right (abs_nonneg _))) k).2⟩

lemma either_sum (x y : Seq) : either (plus x y) x y :=
  either_of_add _ _ _ (fun _ => abs_add_le _ _)

lemma either_rev (x y : Seq) : (either x (plus x y) y) ∧ (either y (plus x y) x) :=
  ⟨either_of_add _ _ _ (fun i => by simpa [plus] using abs_sub (x i + y i) (y i)),
   either_of_add _ _ _ (fun i => by simpa [plus] using abs_sub (x i + y i) (x i))⟩

/-! ## Exp, log, floor, maximum -/

def expo (x : Seq) : Seq := fun i => exp (x i)
def fl (x : Seq) : Seq := fun i => ⌊x i⌋
def larger (x y : Seq) : Seq := fun i => max (x i) (y i)

lemma expo_rule (x : Seq) :
    (Fixed x → Fixed (expo x)) ∧ P (expo x) ∧ NZ (expo x) ∧ v (expo x) ≐ₛ x ∧
    plus x one ⪯ expo x :=
  ⟨fun h => h.unary exp, Ev.of_forall (exp_pos _).le, Ev.of_forall (exp_pos _).ne',
    claim_eq _ _ (Ev.of_forall (log_exp _)), Ev.of_forall (add_one_le_exp _)⟩

lemma v_fixed (x : Seq) (h : Fixed x) : Fixed (v x) := h.unary log

lemma v_rule (x : Seq) (h : NZ x) :
    (P x → plus (v x) one ⪯ x) ∧ (N x → plus (v x) one ⪯ neg x) := by
  constructor <;> intro p <;> filter_upwards [h,p] with i hi pi
  · exact le_sub_iff_add_le.mp (log_le_sub_one_of_pos (pi.lt_of_ne (Ne.symm hi)))
  · have g := log_le_sub_one_of_pos (neg_pos.mpr (pi.lt_of_ne hi))
    rw [log_neg_eq_log] at g
    exact le_sub_iff_add_le.mp g

lemma fl_rule (x : Seq) :
    Whole (fl x) ∧ (Fixed x → Fixed (fl x)) ∧ EL (fl x) x ∧ ET x (plus (fl x) one) :=
  ⟨Ev.of_forall ⟨_,rfl⟩, fun h => h.unary (fun a => ⌊a⌋), Ev.of_forall (Int.floor_le _),
    Ev.of_forall (Int.lt_floor_add_one _)⟩

lemma larger_rule (x y : Seq) :
    (Fixed x → Fixed y → Fixed (larger x y)) ∧ EL x (larger x y) ∧ EL y (larger x y) ∧
    (EE (larger x y) x ∨ EE (larger x y) y) :=
  ⟨fun h g => h.binary g max, Ev.of_forall (le_max_left _ _), Ev.of_forall (le_max_right _ _),
    ev_or.mp (.of_forall (max_choice _ _))⟩

/-! ## Literals -/

lemma fixed_lit (x : Seq) (n d : ℕ) (h : Lit x n d) :
    Fixed x ∧ times (nat d) x ≐ₛ nat n := by
  refine ⟨⟨_,Ev.of_forall (h.2 _)⟩, claim_eq _ _ (Ev.of_forall ?_)⟩
  intro i
  rw [times, h.2, nat, nat]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr h.1).ne'

lemma whole_lit (x : Seq) (n : ℕ) (h : Lit x n 1) : Whole x :=
  Ev.of_forall ⟨n, by simp [h.2]⟩

lemma bound_log (x : Seq) (n d : ℕ) (h : Lit x n d) (hn : Nat.ble 1 n = true) :
    times (nat d) (v x) ⪯ (nat n -ₛ nat d) ∧
    (nat n -ₛ nat d) ⪯ times (nat n) (v x) := by
  have dn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.ble_eq.mp hn)
  have dd : (0 : ℝ) < d := Nat.cast_pos.mpr h.1
  constructor <;> apply Ev.of_forall <;> intro i
  · change (d:ℝ) * log (x i) ≤ n - d
    rw [h.2]
    exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos dn dd)) dd.le).trans
      (by rw [mul_sub, mul_div_cancel₀ _ dd.ne', mul_one])
  · change (n:ℝ) - d ≤ n * log (x i)
    rw [h.2]
    have q := log_le_sub_one_of_pos (inv_pos.mpr (div_pos dn dd))
    rw [log_inv, inv_div] at q
    have g := mul_le_mul_of_nonneg_left q dn.le
    rw [mul_neg, mul_sub, mul_div_cancel₀ _ dn.ne', mul_one] at g
    simpa using neg_le_neg g

/-! ## Reification

`Rep cast x u`: `u` is a canonical real sequence representing the user expression `x`.
We push ℕ/ℤ casts through the syntax, in particular for exponent arithmetic.
-/

namespace Read

def Rep {α : Type} (cast : α → ℝ) (x : UIdx → α) (u : Seq) : Prop :=
  (fun i => cast (x i)) = u

abbrev cR : ℝ → ℝ := fun x => x
abbrev cN : ℕ → ℝ := fun x => x
abbrev cZ : ℤ → ℝ := fun x => x

def nval (x : UIdx → ℕ) : Seq := fun i => x i
def zval (x : UIdx → ℤ) : Seq := fun i => x i

theorem atomR (x : Seq) : Rep cR x x := rfl
theorem atomN (x : UIdx → ℕ) : Rep cN x (nval x) := rfl
theorem atomZ (x : UIdx → ℤ) : Rep cZ x (zval x) := rfl

theorem wholeN (x : UIdx → ℕ) (u : Seq) : Rep cN x u → Whole u ∧ P u := by
  rintro rfl
  exact ⟨Ev.of_forall ⟨(x inferInstance:ℤ), (Int.cast_natCast _).symm⟩,
    Ev.of_forall (Nat.cast_nonneg _)⟩

theorem wholeZ (x : UIdx → ℤ) (u : Seq) : Rep cZ x u → Whole u := by
  rintro rfl; exact Ev.of_forall ⟨_,rfl⟩

variable (α : Type) (c : α → ℝ)

theorem fixed (k : α) (u : Seq) : Rep c (fun _ => k) u → Fixed u := by
  rintro rfl; exact ⟨_,Ev.of_forall rfl⟩

theorem change (x : UIdx → α) (u w : Seq) : Rep c x u → u = w → Rep c x w :=
  fun h g => Eq.trans h g

set_option quotPrecheck false in -- ∀ binder
local notation "unary " a:arg r:arg f:arg g:arg =>
  (∀ x u, Rep a x u → Rep r (fun i => f (x i)) (g u))
set_option quotPrecheck false in -- ∀ binder
local notation "binary " a:arg b:arg r:arg f:arg g:arg =>
  (∀ x y u w, Rep a x u → Rep b y w → Rep r (fun i => f (x i) (y i)) (g u w))

theorem radd : binary cR cR cR (· + ·) plus := by rintro _ _ _ _ rfl rfl; rfl
theorem rsub : binary cR cR cR (· - ·) (· -ₛ ·) := by rintro _ _ _ _ rfl rfl; rfl
theorem rmul : binary cR cR cR (· * ·) times := by rintro _ _ _ _ rfl rfl; rfl
theorem rdiv : binary cR cR cR (· / ·) (fun u w => times u (inv w)) := by rintro _ _ _ _ rfl rfl; rfl
theorem rpow : binary cR cR cR (· ^ ·) power := by rintro _ _ _ _ rfl rfl; rfl
theorem rmax : binary cR cR cR max larger := by rintro _ _ _ _ rfl rfl; rfl

theorem rneg : unary cR cR (- ·) neg := by rintro _ _ rfl; rfl
theorem rinv : unary cR cR (·⁻¹) inv := by rintro _ _ rfl; rfl

theorem rabs : unary cR cR abs mag := by rintro _ _ rfl; rfl
theorem rlog : unary cR cR log v := by rintro _ _ rfl; rfl
theorem rexpo : unary cR cR exp expo := by rintro _ _ rfl; rfl
theorem rsqrt : unary cR cR sqrt root := by rintro _ _ rfl; rfl
theorem floor : unary cR cZ (⌊·⌋) fl := by rintro _ _ rfl; rfl
theorem rcastN : unary cN cR (fun x : ℕ => (x:ℝ)) (fun u => u) := by rintro _ _ rfl; rfl
theorem rcastZ : unary cZ cR (fun x : ℤ => (x:ℝ)) (fun u => u) := by rintro _ _ rfl; rfl

theorem rnpow : binary cR cN cR (· ^ ·) power := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => (rpow_natCast ..).symm
theorem rzpow : binary cR cZ cR (· ^ ·) power := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => (rpow_intCast ..).symm

private lemma neg_max (x y : ℝ) : -max (-x) (-y) = min x y := by
  rcases le_total x y with h|h
  · rw [max_eq_left (neg_le_neg h), min_eq_left h, neg_neg]
  · rw [max_eq_right (neg_le_neg h), min_eq_right h, neg_neg]

theorem rmin : binary cR cR cR min (fun u w => neg (larger (neg u) (neg w))) := by
  rintro x y _ _ rfl rfl; apply funext; simp [larger, neg, cR, neg_max]

theorem nadd : binary cN cN cN (· + ·) plus := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => Nat.cast_add ..
theorem nmul : binary cN cN cN (· * ·) times := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => Nat.cast_mul ..

theorem nsucc : unary cN cN Nat.succ (fun u => plus u one) := by
  rintro _ _ rfl; exact funext fun _ => Nat.cast_succ _
theorem nsub : binary cN cN cN (· - ·) (fun u w => larger (u -ₛ w) nil) := by
  rintro x y _ _ rfl rfl
  apply funext; intro i
  change ((x i - y i : ℕ):ℝ) = max ((x i:ℝ) - y i) 0
  rcases le_total (y i) (x i) with h|h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
theorem nmax : binary cN cN cN max larger := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => Nat.cast_max ..
theorem nmin : binary cN cN cN min (fun u w => neg (larger (neg u) (neg w))) := by
  rintro _ _ _ _ rfl rfl; apply funext; simp [larger, neg, cN, neg_max, Nat.cast_min]
theorem npow : binary cN cN cN (· ^ ·) power := by
  rintro _ _ _ _ rfl rfl; apply funext; simp [power, cN]
theorem ndiv : binary cN cN cN (· / ·) (fun u w => fl (times u (inv w))) := by
  rintro x y _ _ rfl rfl; apply funext; intro i
  change ((x i / y i : ℕ):ℝ) = ⌊(x i:ℝ) / y i⌋
  rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast]

theorem zadd : binary cZ cZ cZ (· + ·) plus := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => Int.cast_add ..
theorem zmul : binary cZ cZ cZ (· * ·) times := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => Int.cast_mul ..
theorem zneg : unary cZ cZ (- ·) neg := by
  rintro _ _ rfl; exact funext fun _ => Int.cast_neg _
theorem zsub : binary cZ cZ cZ (· - ·) (· -ₛ ·) := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => Int.cast_sub ..
theorem zmax : binary cZ cZ cZ max larger := by
  rintro _ _ _ _ rfl rfl; exact funext fun _ => Int.cast_max ..
theorem zmin : binary cZ cZ cZ min (fun u w => neg (larger (neg u) (neg w))) := by
  rintro _ _ _ _ rfl rfl; apply funext; simp [larger, neg, cZ, neg_max, Int.cast_min]
theorem zpow : binary cZ cN cZ (· ^ ·) power := by
  rintro _ _ _ _ rfl rfl; apply funext; simp [power, cZ, cN]
theorem zcast : unary cN cZ (fun x : ℕ => (x:ℤ)) (fun u => u) := by
  rintro _ _ rfl; exact funext fun _ => Int.cast_natCast _
theorem zabs : unary cZ cZ abs mag := by
  rintro _ _ rfl; exact funext fun _ => Int.cast_abs
theorem ztoNat : unary cZ cN Int.toNat (fun u => larger u nil) := by
  rintro _ _ rfl; apply funext; intro
  change ((Int.toNat _):ℝ) = max ((_:ℤ):ℝ) 0
  rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]

theorem ceil : unary cR cZ (⌈·⌉) (fun u => neg (fl (neg u))) := by
  rintro _ _ rfl; apply funext; simp [fl, neg, cZ, cR, Int.floor_neg]
theorem nfloor : unary cR cN (⌊·⌋₊) (fun u => larger (fl u) nil) := by
  intro x u h
  exact ztoNat _ _ (floor _ _ h)
theorem nceil : unary cR cN (⌈·⌉₊) (fun u => larger (neg (fl (neg u))) nil) := by
  intro x u h
  exact ztoNat _ _ (ceil _ _ h)

-- After parsing a power, specialize literal exponents.

lemma power_zero (x : Seq) : power x nil = one := funext fun _ => Real.rpow_zero _
lemma power_one (x : Seq) : power x one = x := funext fun _ => Real.rpow_one _
lemma power_nat (x : Seq) (n : ℕ) : power x (nat n) = pow x n :=
  funext fun _ => rpow_natCast ..

lemma power_none (x : Seq) : power x (neg one) = inv x := by
  funext i
  change (x i)^(-(1:ℝ)) = (x i)⁻¹
  rw [← Nat.cast_one (R := ℝ), rpow_neg_natCast, zpow_neg, zpow_natCast, pow_one]
lemma power_nnat (x : Seq) (n : ℕ) : power x (neg (nat n)) = inv (pow x n) :=
  funext fun _ => (rpow_neg_natCast ..).trans (by rw [zpow_neg, zpow_natCast]; rfl)

theorem nzero : Rep cN (fun _ => 0) nil := funext fun _ => Nat.cast_zero
theorem noneLit : Rep cN (fun _ => 1) one := funext fun _ => Nat.cast_one
theorem nnat (n : ℕ) : Rep cN (fun _ => n) (nat n) := rfl

theorem zzero : Rep cZ (fun _ => 0) nil := funext fun _ => Int.cast_zero
theorem zone : Rep cZ (fun _ => 1) one := funext fun _ => Int.cast_one
theorem znat (n : ℕ) : Rep cZ (fun _ => n) (nat n) := funext fun _ => Int.cast_natCast _

/-- Reading comparisons on variables of type `α`. Bundles the order operations
so each comparison constant in the reifier doesn't need a typeclass argument. -/
structure Comparisons (α : Type) (c : α → ℝ) where
  le : α → α → Prop
  lt : α → α → Prop
  rep_le : ∀ x y, le x y ↔ c x ≤ c y
  rep_lt : ∀ x y, lt x y ↔ c x < c y
  rep_eq : ∀ x y, x = y ↔ c x = c y

def compR : Comparisons ℝ cR :=
  ⟨(· ≤ ·), (· < ·), fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl⟩
def compN : Comparisons ℕ cN :=
  ⟨(· ≤ ·), (· < ·), fun _ _ => Nat.cast_le.symm,
    fun _ _ => Nat.cast_lt.symm, fun _ _ => Nat.cast_inj.symm⟩
def compZ : Comparisons ℤ cZ :=
  ⟨(· ≤ ·), (· < ·), fun _ _ => Int.cast_le.symm,
    fun _ _ => Int.cast_lt.symm, fun _ _ => Int.cast_inj.symm⟩

section
variable (k : Comparisons α c) (x y : UIdx → α) (u w : Seq)

theorem comp_le : Rep c x u → Rep c y w →
    (Ev (k.le (x inferInstance) (y inferInstance)) ↔ EL u w) := by
  rintro rfl rfl; simp only [EL, k.rep_le]

theorem comp_lt : Rep c x u → Rep c y w →
    (Ev (k.lt (x inferInstance) (y inferInstance)) ↔ ET u w) := by
  rintro rfl rfl; simp only [ET, k.rep_lt]

include k

theorem comp_eq : Rep c x u → Rep c y w →
    (Ev (x inferInstance = y inferInstance) ↔ EE u w) := by
  rintro rfl rfl
  exact ⟨fun h => h.mono (fun g => (k.rep_eq _ _).mp g),
    fun h => Ev.mono h (fun g => (k.rep_eq _ _).mpr g)⟩

theorem comp_ne : Rep c x u → Rep c y w →
    (Ev (x inferInstance ≠ y inferInstance) ↔ EN u w) := by
  intro hx hy
  exact ev_not.trans ((not_congr (comp_eq α c k x y u w hx hy)).trans ev_not.symm)

end

/-! Reading magnitudes. -/

def AtMost (b : Budget) (x y : Seq) : Prop := @x ≲[b] @y
def Below (b : Budget) (x y : Seq) : Prop := @x ≺[b] @y

variable (b : Budget) (x y u w : Seq)

theorem read_atMost :
    Rep cR x u → Rep cR y w → (@x ≲[b] @y ↔ AtMost b u w) := by
  rintro rfl rfl; exact .rfl

theorem read_base :
    Rep cR x u → Rep cR y w → (@x ≲ @y ↔ AtMost Budget.base u w) := by
  rintro rfl rfl; exact Budget.bound_base.symm

theorem not_atMost : ¬AtMost b x y → Below b y x := id

theorem read_little :
    Rep cR x u → Rep cR y w → @x ≺₀[b] @y →
      (NZ u → Below b u w) ∧ (NZ w → Below b u w) := by
  rintro rfl rfl h
  have go := fun g : NZ x => h.resolve_left (ev_not.mp g)
  exact ⟨go, fun g k => go (ofBudget _ _ _ k g).1 k⟩

theorem not_read_little :
    Rep cR x u → Rep cR y w → ¬@x ≺₀[b] @y → NZ u ∧ AtMost b w u := by
  rintro rfl rfl h
  exact ⟨ev_not.mpr (fun g => h (.inl g)), of_not_not (fun g => h (.inr g))⟩

theorem budget_lt (a b : Budget) : (a < b) ↔ ¬ b ≤ a := by
  rw [lt_iff_le_not_ge]; exact ⟨And.right, fun g => ⟨(total_of (·≤·) a b).resolve_right g,g⟩⟩

theorem read_fixed : Rep cR x u → Fixed x → Fixed u := by rintro rfl; exact id

variable (p q : Prop) (P Q : Hy Prop)
theorem imply : (p → q) ↔ ¬p ∨ q := imp_iff_not_or
theorem ev_imply : Ev (P → Q) ↔ Ev (¬P ∨ Q) := by simp only [imp_iff_not_or]
theorem equiv : (p ↔ q) ↔ ((p → q) ∧ (q → p)) := iff_iff_implies_and_implies
theorem ev_equiv : Ev (P ↔ Q) ↔ Ev ((P → Q) ∧ (Q → P)) := by
  exact ⟨fun h => h.mono fun g => ⟨g.mp,g.mpr⟩, fun h => h.mono fun g => ⟨g.1,g.2⟩⟩

theorem ev_unwrap (p : Prop) : Ev p ↔ p := ev_const
theorem not_true : ¬True → False := fun h => h trivial
theorem harmless : ¬False → True := fun _ => trivial

end Read

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction
