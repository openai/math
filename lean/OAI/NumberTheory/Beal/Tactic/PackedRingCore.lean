module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Packed polynomial identity check: soundness

Our packed-ring tactic verifies a commutative-ring identity by Kronecker substitution.
We reduce it to a single kernel integer equality test: substitute widely-separated
powers into LHS - RHS. To pack more tightly for (multi)homogeneous inputs the checker
accepts linear relations on exponents; it verifies them by weighted degree bounds.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Tactic.PackedRing
variable {n : ℕ}

@[expose] public section

/-- Input language. -/
inductive Expr (n : ℕ) where
| var (i : Fin n)
| num (k : ℕ)
| neg (x : Expr n)
| add (x y : Expr n)
| sub (x y : Expr n)
| mul (x y : Expr n)
| pow (x : Expr n) (k : ℕ)

noncomputable section

/-- Interpretation of literals, with special cases for 0 and 1. -/
def literal {R : Type*} [CommRing R] (k : ℕ) : R :=
  if k = 0 then 0 else if k = 1 then 1 else k

/-- Evaluate in a commutative ring.
The direct recursors here are for efficient kernel reduction. -/
def Expr.eval {R : Type*} [CommRing R] (v : Fin n → R) : Expr n → R :=
  Expr.rec v literal (fun _ a => -a)
    (fun _ _ a b => a + b) (fun _ _ a b => a - b) (fun _ _ a b => a * b)
    (fun _ k a => a ^ k)

/-- Majorant expression, replacing subtraction with addition. -/
def Expr.major {R : Type*} [CommSemiring R] (v : Fin n → R) : Expr n → R :=
  Expr.rec v Nat.cast (fun _ a => a)
    (fun _ _ a b => a + b) (fun _ _ a b => a + b) (fun _ _ a b => a * b)
    (fun _ k a => a ^ k)

/-- Bound on absolute coefficient values. -/
def Expr.bound (e : Expr n) : ℕ := Expr.major (fun _ => 1) e

/-- Tropical upper degree. -/
def Expr.upper (w : Fin n → ℤ) : Expr n → WithBot ℤ :=
  Expr.rec (fun i => ↑(w i)) (fun k => if k = 0 then ⊥ else ↑(0 : ℤ))
    (fun _ a => a) (fun _ _ a b => max a b) (fun _ _ a b => max a b)
    (fun _ _ a b => a + b) (fun _ k a => k • a)

/-- Interval length in direction w. -/
def Expr.width (e : Expr n) (w : Fin n → ℤ) : ℕ :=
  ((e.upper w + e.upper (-w)).unbotD 0).toNat

/-- Optional triangular flags for reducing the required digit count. -/
abbrev Hints (n : ℕ) := ℕ → Option (Fin n → ℤ)

def truncate (k : ℕ) (w : Fin n → ℤ) (i : Fin n) : ℤ :=
  if k < i.1 then 0 else w i

def axis (k : ℕ) (i : Fin n) : ℤ := if k = i.1 then 1 else 0

/-- Check whether k-th variable can be skipped via supplied linear flag.
Indeed, a successful check certifies the k-th exponent is determined by
the preceding ones. -/
def Expr.skip (e : Expr n) (hs : Hints n) (k : ℕ) : Bool :=
  match hs k with
  | none => false
  | some w =>
    if h : k < n then w ⟨k, h⟩ != 0 && e.width (truncate k w) == 0 else true

/-- Packing weights for radix encoding exponents. -/
def Expr.weight (e : Expr n) (hs : Hints n) : ℕ → Fin n → ℕ :=
  Nat.rec (fun _ => 0) (fun k prev =>
    if e.skip hs k then prev else
    fun i => (e.width (axis k) + 1) * prev i + (if k = i.1 then 1 else 0))

/-- Kronecker substitution test. -/
def Expr.test (e : Expr n) (hs : Hints n) : ℤ :=
  e.eval (fun i => (e.bound + 1 : ℕ) ^ e.weight hs n i)

end
end

open MvPolynomial

private lemma literal_eq {R : Type*} [CommRing R] (k : ℕ) : (literal k : R) = k := by
  simp [literal]
  split_ifs <;> simp_all

private lemma eval_natural {R : Type*} [CommRing R] (f : ℤ →+* R)
    (v : Fin n → R) (e : Expr n) :
    eval₂Hom f v (e.eval X) = e.eval v := by
  unfold Expr.eval
  induction e <;> simp only [literal_eq, eval₂Hom_X', map_natCast, map_neg,
    map_add, map_sub, map_mul, map_pow, *]

private lemma major_natural {R : Type*} [CommSemiring R] (f : ℕ →+* R)
    (v : Fin n → R) (e : Expr n) :
    eval₂Hom f v (e.major X) = e.major v := by
  unfold Expr.major
  induction e <;> simp only [eval₂Hom_X', map_natCast, map_add, map_mul, map_pow, *]

private def Dominated (p : MvPolynomial (Fin n) ℤ) (q : MvPolynomial (Fin n) ℕ) : Prop :=
  ∀ d, (p.coeff d).natAbs ≤ q.coeff d

section
variable {p p' : MvPolynomial (Fin n) ℤ} {q q' : MvPolynomial (Fin n) ℕ}

private lemma dominated_nat (k : ℕ) : Dominated (n := n) k k := by
  intro d
  rw [← map_natCast (C (R := ℤ) (σ := Fin n)), ← map_natCast (C (R := ℕ) (σ := Fin n)),
    coeff_C, coeff_C]
  split <;> simp

private lemma Dominated.neg (h : Dominated p q) : Dominated (-p) q := by
  intro d; simpa [coeff_neg] using h d

private lemma Dominated.add (h : Dominated p q) (h' : Dominated p' q') :
    Dominated (p + p') (q + q') := by
  intro d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h d) (h' d))

private lemma Dominated.mul (h : Dominated p q) (h' : Dominated p' q') :
    Dominated (p * p') (q * q') := by
  intro d
  rw [coeff_mul, coeff_mul]
  apply (Int.natAbs_sum_le ..).trans
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (h x.1) (h' x.2)

private lemma Dominated.pow (h : Dominated p q) (k : ℕ) : Dominated (p ^ k) (q ^ k) := by
  induction k with
  | zero => simpa using dominated_nat (n := n) 1
  | succ _ ih => simpa only [pow_succ] using ih.mul h

end

private lemma eval_dominated (e : Expr n) : Dominated (e.eval X) (e.major X) := by
  unfold Expr.eval Expr.major
  induction e with
  | var i =>
    intro d
    change Int.natAbs ((X i).coeff d) ≤ (X i).coeff d
    rw [coeff_X, coeff_X]
    split <;> simp
  | num k => simpa only [literal_eq] using dominated_nat (n := n) k
  | neg _ h => exact h.neg
  | add _ _ h h' => exact h.add h'
  | sub _ _ h h' => simpa only [sub_eq_add_neg] using h.add h'.neg
  | mul _ _ h h' => exact h.mul h'
  | pow _ k h => exact h.pow k

private lemma coeff_le_bound (e : Expr n) (d : Fin n →₀ ℕ) :
    Int.natAbs ((e.eval X).coeff d) ≤ e.bound := by
  apply (eval_dominated e d).trans
  unfold Expr.bound
  rw [← major_natural (RingHom.id ℕ)]
  change (e.major X).coeff d ≤ eval₂ _ _ _
  rw [eval₂_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one, RingHom.id_apply]
  by_cases hd : (e.major X).coeff d = 0
  · exact hd ▸ Nat.zero_le _
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (mem_support_iff.mpr hd)

/-- Exponent dot a weight-vector, used over ℤ for width metadata
and over ℕ for the packing map. -/
private def linear {R : Type*} [CommSemiring R] (w : Fin n → R) (d : Fin n →₀ ℕ) : R :=
  ∑ i, w i * (d i : R)

private def Below (w : Fin n → ℤ) (p : MvPolynomial (Fin n) ℤ)
    (b : WithBot ℤ) : Prop := ∀ d ∈ p.support, ↑(linear w d) ≤ b

section
variable {w : Fin n → ℤ} {p q : MvPolynomial (Fin n) ℤ} {a b : WithBot ℤ}

private lemma Below.neg (h : Below w p a) : Below w (-p) a := by
  unfold Below
  rw [support_neg]
  exact h

private lemma Below.add (h : Below w p a) (h' : Below w q b) :
    Below w (p + q) (max a b) := by
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with hp | hq
  · exact le_max_of_le_left (h d hp)
  · exact le_max_of_le_right (h' d hq)

private lemma Below.mul (h : Below w p a) (h' : Below w q b) :
    Below w (p * q) (a + b) := by
  intro d hd
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  have eqn : linear w (i + j) = linear w i + linear w j := by
    simp [linear, mul_add, Finset.sum_add_distrib]
  rw [eqn, WithBot.coe_add]
  exact add_le_add (h i hi) (h' j hj)

private lemma Below.pow (h : Below w p a) (k : ℕ) : Below w (p ^ k) (k • a) := by
  induction k with
  | zero => simp [Below, linear]
  | succ _ ih => simpa only [pow_succ, succ_nsmul] using ih.mul h

end

private lemma upper_correct (e : Expr n) (w : Fin n → ℤ) :
    Below w (e.eval X) (e.upper w) := by
  unfold Expr.eval Expr.upper
  induction e with
  | var i =>
    change Below w (X i) (w i)
    unfold Below
    rw [support_X]
    simp [linear, Finsupp.single_apply]
  | num k =>
    change Below w (literal k) (if k = 0 then ⊥ else ↑(0 : ℤ))
    rw [literal_eq]
    split
    · subst k; simp [Below]
    · intro d hd
      rw [mem_support_iff, ← map_natCast C, coeff_C] at hd
      split at hd
      · subst d; simp [linear]
      · contradiction
  | neg _ h => exact h.neg
  | add _ _ h h' => exact h.add h'
  | sub _ _ h h' => simpa only [sub_eq_add_neg] using h.add h'.neg
  | mul _ _ h h' => exact h.mul h'
  | pow _ k h => exact h.pow k

private noncomputable abbrev poly (e : Expr n) : MvPolynomial (Fin n) ℤ := e.eval X

private lemma width_correct (e : Expr n) (w : Fin n → ℤ)
    {a b : Fin n →₀ ℕ} (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support) :
    linear w a - linear w b ≤ (e.width w : ℤ) := by
  have h := add_le_add (upper_correct e w _ ha) (upper_correct e (-w) _ hb)
  have eqn : linear (-w) b = -linear w b := by simp [linear]
  rw [← WithBot.coe_add, eqn, ← sub_eq_add_neg] at h
  unfold Expr.width
  generalize e.upper w + e.upper (-w) = s at *
  cases s with
  | bot => simp at h
  | coe c => exact le_trans (WithBot.coe_le_coe.mp h) (Int.self_le_toNat _)

private lemma skip_recovers (e : Expr n) (hs : Hints n) {a b : Fin n →₀ ℕ}
    (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support) (k : Fin n)
    (skip : e.skip hs k.val = true)
    (prev : ∀ i : Fin n, i.val < k.val → a i = b i) :
    a k = b k := by
  cases hint : hs k.val with
  | none => simp [Expr.skip, hint] at skip
  | some w =>
    simp [Expr.skip, hint, k.isLt] at skip
    obtain ⟨hw, h0⟩ := skip
    have eqn : linear (truncate k.val w) a = linear (truncate k.val w) b := by
      have h := width_correct e (truncate k.val w) ha hb
      have h' := width_correct e (truncate k.val w) hb ha
      rw [h0] at h h'
      omega
    replace eqn := sub_eq_zero.mpr eqn
    unfold linear at eqn
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k] at eqn
    · simp [truncate] at eqn
      have := mul_left_cancel₀ hw (sub_eq_zero.mp eqn)
      exact_mod_cast this
    · intro i _ hik
      by_cases h : k.val < i.val
      · simp [truncate, h]
      · rw [prev i (by omega), sub_self]
    · simp

private lemma recover_pair {rad x y a b : ℕ}
    (h₁ : (x : ℤ) - y ≤ rad) (h₂ : (y : ℤ) - x ≤ rad)
    (he : (rad + 1) * a + x = (rad + 1) * b + y) :
    a = b ∧ x = y := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have h := Nat.mul_le_mul_left (rad + 1) hab
    rw [Nat.mul_succ] at h
    omega
  · omega
  · have h := Nat.mul_le_mul_left (rad + 1) hab
    rw [Nat.mul_succ] at h
    omega

private lemma injective (e : Expr n) (hs : Hints n) {a b : Fin n →₀ ℕ}
    (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support)
    (m : ℕ) (hm : m ≤ n)
    (he : linear (e.weight hs m) a = linear (e.weight hs m) b) :
    ∀ i : Fin n, i.val < m → a i = b i := by
  induction m with
  | zero => simp
  | succ k ih =>
    let t : Fin n := ⟨k, by omega⟩
    specialize ih (by omega)
    change linear (if e.skip hs k then e.weight hs k else _) a =
      linear (if e.skip hs k then e.weight hs k else _) b at he
    suffices key : (∀ i : Fin n, i.val < k → a i = b i) ∧ a t = b t by
      intro i hi
      obtain lt | eq := lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)
      · exact key.left i lt
      · exact (Fin.ext eq : i = t) ▸ key.right
    by_cases h : e.skip hs k = true
    · rw [ite_eq_left h] at he
      exact ⟨ih he, skip_recovers e hs ha hb t h (ih he)⟩
    · rw [ite_eq_right h] at he
      let r := e.width (axis k) + 1
      have axisEq (i : Fin n) : k = i.val ↔ t = i := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have form (d : Fin n →₀ ℕ) :
          linear (fun i => r * e.weight hs k i + if k = i.1 then 1 else 0) d =
          r * linear (e.weight hs k) d + d t := by
        simp [linear, add_mul, mul_assoc, Finset.sum_add_distrib, axisEq, Finset.mul_sum]
      replace he := (form a).symm.trans (he.trans (form b))
      have ax (d : Fin n →₀ ℕ) : linear (axis k) d = (d t : ℤ) := by
        simp [linear, axis, axisEq]
      have h₁ := width_correct e (axis k) ha hb
      have h₂ := width_correct e (axis k) hb ha
      rw [ax, ax] at h₁ h₂
      obtain ⟨h₃, h₄⟩ := recover_pair h₁ h₂ he
      exact ⟨ih h₃, h₄⟩

private lemma zero_of_test (e : Expr n) (hs : Hints n) (h : e.test hs = 0) : poly e = 0 := by
  let w := e.weight hs n
  let B : ℤ := ↑(e.bound + 1 : ℕ)
  let f := fun d => (poly e).coeff d * B ^ linear w d
  have hc : ∑ d ∈ (poly e).support, f d = 0 := by
    change e.eval (fun i => B ^ w i) = 0 at h
    rw [← eval_natural (RingHom.id ℤ)] at h
    change eval₂ _ _ (poly e) = 0 at h
    rw [eval₂_eq'] at h
    simpa only [f, linear, Nat.cast_id, RingHom.id_apply, ← pow_mul,
      Finset.prod_pow_eq_pow_sum] using h
  by_contra hne
  obtain ⟨a, ha, hmin⟩ := (poly e).support.exists_min_image (linear w)
    (Finset.nonempty_iff_ne_empty.mpr fun he => hne (support_eq_empty.mp he))
  have hd : B ^ (linear w a + 1) ∣ f a := by
    rw [← Finset.add_sum_erase _ f ha] at hc
    rw [eq_neg_of_add_eq_zero_left hc]
    apply dvd_neg.mpr
    refine Finset.dvd_sum fun d hd => ?_
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne (hmin d hm) fun he => hne ?_
    exact Finsupp.ext fun i => injective e hs hm ha n le_rfl he.symm i i.isLt
  have hb : B ≠ 0 := by unfold B; omega
  dsimp only [f] at hd
  rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ hb)] at hd
  have hlt : ((poly e).coeff a).natAbs < B.natAbs := by
    rw [show B.natAbs = e.bound + 1 from Int.natAbs_natCast _]
    exact Nat.lt_succ_iff.mpr (coeff_le_bound e a)
  exact hlt.not_ge (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    (Int.natAbs_dvd_natAbs.mpr hd))

/-- Soundness of the packed check. -/
public theorem equal_of_test {R : Type*} [CommRing R] (v : Fin n → R)
    (a b : Expr n) (hs : Hints n) (h : (Expr.sub a b).test hs = 0) :
    a.eval v = b.eval v := by
  apply sub_eq_zero.mp
  change (Expr.sub a b).eval v = 0
  rw [← eval_natural (Int.castRingHom R)]
  change eval₂Hom _ _ (poly _) = 0
  rw [zero_of_test _ _ h, map_zero]

end OAI.NumberTheory.Beal.Tactic.PackedRing
