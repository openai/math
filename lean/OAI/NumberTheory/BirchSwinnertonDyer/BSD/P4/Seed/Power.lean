module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Cost
public import Mathlib.Data.Nat.Choose.Sum


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

variable {R S : Type*} [Ring R] [Ring S]

structure NilFil (S : Type*) [Ring S] (n : ℕ) where
  small : ℕ → AddSubgroup S
  any : ∀ x, x ∈ small 0
  mul : ∀ {a b x y}, x ∈ small a → y ∈ small b → x*y ∈ small (a+b)
  nil : ∀ {a x}, n ≤ a → x ∈ small a → x = 0

variable {n : ℕ}

namespace NilFil

variable (F : NilFil S n) {a : ℕ} {x y : S}

theorem mul_left (x : S) (hy : y ∈ F.small a) : x*y ∈ F.small a := by
  simpa only [zero_add] using F.mul (F.any x) hy

theorem mul_right (hx : x ∈ F.small a) (y : S) : x*y ∈ F.small a := F.mul hx (F.any y)

theorem pow_mem (hx : x ∈ F.small 1) (k : ℕ) : x^k ∈ F.small k := by
  induction k with
  | zero => exact F.any _
  | succ k ih => rw [pow_succ]; exact F.mul ih hx

theorem pow_nil (hx : x ∈ F.small 1) : x^n = 0 := F.nil le_rfl (F.pow_mem hx n)

theorem pow_sub_mem (h : x-y ∈ F.small a) (k : ℕ) : x^k - y^k ∈ F.small a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← sub_add_sub_cancel _ (y^k * x) _, ← sub_mul, ← mul_sub]
    exact (F.small _).add_mem (F.mul_right ih x) (F.mul_left _ h)

end NilFil

theorem Cost.cast_nat (A : Set R) (k : ℕ) : Cost A (k : R) k := by
  induction k with
  | zero => rw [Nat.cast_zero]; exact Cost.zero
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (ih.add Cost.one).mono (by omega)

/-- Lifts of terms give a lift of their sum. -/
theorem lift_sum_range (π : R →+* S) (A : Set R) (f : ℕ → S) (k m : ℕ)
    (h : ∀ j < m, ∃ z, π z = f j ∧ Cost A z k) :
    ∃ z, π z = ∑ j ∈ Finset.range m, f j ∧ Cost A z (k+m) := by
  induction m with
  | zero => exact ⟨0, by simp, Cost.zero.mono (Nat.zero_le _)⟩
  | succ m ih =>
    obtain ⟨s, hs, cs⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨t, ht, ct⟩ := h m (by omega)
    exact ⟨s+t, by rw [map_add, hs, ht, Finset.sum_range_succ],
      (cs.add ct).mono (by omega)⟩

/-- Input data for one digit. -/
structure RootLifts (π : R →+* S) (F : NilFil S n) (p : ℕ) (A : Set R) where
  digit : ℕ → S
  root : ∀ i < 2*n, digit (i+1)^p = digit i
  x : ℕ → R
  cheap : ∀ i ≤ 2*n, x i ∈ A
  approx : ∀ i ≤ 2*n, digit i - π (x i) ∈ F.small 1
  comm : ∀ i ≤ 2*n, Commute (digit i) (π (x i))
  prime_small : (p : S) ∈ F.small 1
  minus : -1 ∈ A

namespace RootLifts
variable {π : R →+* S} {F : NilFil S n} {p : ℕ} {A : Set R}
variable (D : RootLifts π F p A)

def err (i : ℕ) : S := D.digit i - π (D.x i)

def coeff (i j : ℕ) : R :=
  if j = 0 then D.x (i+1)^p - D.x i
  else D.x (i+1)^(p-j) * (p.choose j : R)

theorem err_expand {i : ℕ} (hi : i < 2*n) :
    D.err i = ∑ j ∈ Finset.range (p+1), π (D.coeff i j) * (D.err (i+1))^j := by
  have expand : D.err i = (D.err (i+1) + π (D.x (i+1)))^p - π (D.x i) := by
    rw [err, err, sub_add_cancel, D.root i hi]
  have hc : Commute (D.err (i+1)) (π (D.x (i+1))) :=
    (D.comm _ (by omega)).sub_left (Commute.refl _)
  rw [expand, hc.add_pow, Finset.sum_range_succ', Finset.sum_range_succ',
    add_sub_assoc]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [coeff, _root_.ite_eq_right (by omega), map_mul, map_pow, map_natCast, mul_assoc]
    exact ((hc.pow_pow ..).mul_right (Nat.cast_commute _ _).symm).eq
  · simp [coeff]

def mark (j : ℕ) : ℕ := if j < 2 then 1 else 0

theorem coeff_small {i : ℕ} (hi : i < 2*n) (j : ℕ) :
    π (D.coeff i j) ∈ F.small (mark j) := by
  unfold mark
  split
  next hj =>
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · have h := F.pow_sub_mem (D.approx (i+1) (by omega)) p
      rw [D.root i hi] at h
      rw [coeff, _root_.ite_eq_left rfl, map_sub, map_pow, ← sub_add_sub_cancel _ (D.digit i) _, ← neg_sub]
      exact (F.small _).add_mem ((F.small _).neg_mem h) (D.approx i hi.le)
    · rw [coeff, _root_.ite_eq_right (by decide), map_mul, map_natCast, Nat.choose_one_right]
      exact F.mul_left _ D.prime_small
  · exact F.any _

def fee (p : ℕ) := p + 2^p + 3

theorem coeff_cost {i : ℕ} (hi : i < 2*n) {j : ℕ} (hj : j < p+1) :
    Cost A (D.coeff i j) (fee p) := by
  have h := Cost.gen (D.cheap (i+1) (by omega))
  have low : p ≤ p + 2^p := Nat.le_add_right _ _
  unfold coeff fee
  split
  · exact ((h.pow p).sub (Cost.gen (D.cheap i hi.le)) D.minus).mono (by omega)
  · have hbinom : p.choose j ≤ 2^p := by
      rw [← Nat.sum_range_choose]
      exact Finset.single_le_sum (f := p.choose) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    exact ((h.pow _).mul (Cost.cast_nat A _)).mono (by omega)

def errs (l : List ℕ) : S := (l.map D.err).prod

theorem errs_small (l : List ℕ) (h : ∀ i ∈ l, i ≤ 2*n) :
    D.errs l ∈ F.small l.length := by
  induction l with
  | nil => exact F.any _
  | cons i l ih =>
    rw [List.length_cons, Nat.add_comm, errs, List.map_cons, List.prod_cons]
    exact F.mul (D.approx i (h i List.mem_cons_self))
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

def branch (i : ℕ) (l : List ℕ) (j : ℕ) : List ℕ := List.replicate j (i+1) ++ l

theorem split_stack {i : ℕ} (hi : i < 2*n) (l : List ℕ) (z : R) :
    π z * D.errs (i :: l) =
      ∑ j ∈ Finset.range (p+1), π (z * D.coeff i j) * D.errs (branch i l j) := by
  rw [errs, List.map_cons, List.prod_cons, D.err_expand hi, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [map_mul, errs, branch, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, mul_assoc]

private theorem stack (fuel : ℕ) (l : List ℕ) (z : R) (k a : ℕ)
    (cheap : Cost A z k) (small : π z ∈ F.small a)
    (depth : ∀ i ∈ l, i + fuel ≤ 2*n)
    (potential : 2*n ≤ fuel + 2*a + l.length) :
    ∃ y, π y = π z * D.errs l ∧ Cost A y (k + fuel*(fee p+p+1)) := by
  induction fuel generalizing l z k a with
  | zero =>
    have hs := F.mul small (D.errs_small l fun i hi => depth i hi)
    exact ⟨0, by rw [map_zero, F.nil (by omega) hs], Cost.zero.mono (Nat.zero_le _)⟩
  | succ fuel ih =>
    cases l with
    | nil =>
      exact ⟨z, by simp [errs], cheap.mono (Nat.le_add_right _ _)⟩
    | cons i l =>
      have idep := depth i List.mem_cons_self
      have hi : i < 2*n := by omega
      have cost : k + (fuel+1)*(fee p+p+1) = k+fee p + fuel*(fee p+p+1) + (p+1) := by
        rw [Nat.succ_mul]; omega
      rw [D.split_stack hi, cost]
      refine lift_sum_range _ _ _ _ _ (fun j hj => ?_)
      refine ih _ _ _ (a + mark j) (cheap.mul (D.coeff_cost hi hj)) ?_ ?_ ?_
      · rw [map_mul]
        exact F.mul small (D.coeff_small hi j)
      · intro t ht
        rcases List.mem_append.mp ht with hr|hr
        · have := (List.mem_replicate.mp hr).2
          omega
        · have := depth t (List.mem_cons_of_mem _ hr)
          omega
      · rw [branch, List.length_append, List.length_replicate]
        rw [List.length_cons] at potential
        unfold mark
        split <;> omega

def bound (p n : ℕ) : ℕ := 2*n*(fee p+p+1)+2

/-- Lift a digit exactly with linear word cost at fixed p. -/
theorem lift_digit : ∃ y, π y = D.digit 0 ∧ Cost A y (bound p n) := by
  obtain ⟨y, hy, cy⟩ := D.stack (2*n) [0] 1 0 0 Cost.one (F.any _)
    (by simp) (by simp)
  refine ⟨y + D.x 0, ?_, (cy.add (Cost.gen (D.cheap 0 (Nat.zero_le _)))).mono ?_⟩
  · rw [map_add, hy]
    simp [errs, err]
  · unfold bound
    omega

/-- Lift all n digits (family indexed by naturals for convenience). -/
theorem lift_sum (b : ℕ → S) (h : ∀ j < n, ∃ T : RootLifts π F p A, T.digit 0 = b j) :
    ∃ y, π y = ∑ j ∈ Finset.range n, (p^j : ℕ) • b j ∧
      Cost A y (n*p + bound p n + n) := by
  refine lift_sum_range _ _ _ _ _ (fun j hj => ?_)
  obtain ⟨T, hT⟩ := h j hj
  obtain ⟨y, hy, cy⟩ := T.lift_digit
  have c := ((Cost.cast_nat A p).pow j).mono (Nat.mul_le_mul_right p hj.le)
  refine ⟨_, ?_, c.mul cy⟩
  rw [map_mul, map_pow, map_natCast, hy, hT, nsmul_eq_mul, Nat.cast_pow]

end RootLifts
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
