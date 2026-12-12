module

public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Polarized series

We use (multivariate) Hurwitz series to do ordered factorization of polarized exponentials
in the clock construction. This gives a compact way to handle the combinatorics
of labelled slots and their square-free variables. A coefficient corresponds to
the contribution for ONE choice of slots (not a sum over choices), and is indexed
by the multiset of slot colors. Thus multiplication carries binomial factors.
The ring works integrally, including over noncommutative rings.

For comparison the univariate polynomial variant is used elsewhere
(`OAI/NumberTheory/Transcendence/Deep/Hurwitz`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

/-- Polarized series in slots colored by `α`, with coefficients in `R`. -/
def Series (α R : Type*) := Multiset α → R

namespace Series

variable {α β R : Type*} [Ring R]

instance : AddCommGroup (Series α R) := inferInstanceAs (AddCommGroup (Multiset α → R))

/-- Read the coefficient on slots with the specified multiset of colors. -/
def coeff (s : Multiset α) : Series α R →+ R where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl

@[ext]
theorem ext {f g : Series α R} (h : ∀ s, coeff s f = coeff s g) : f = g :=
  funext h

/-- Construct a series given coefficients. -/
def ofCoeff (p : Multiset α → R) : Series α R := p

@[simp]
theorem coeff_ofCoeff (p : Multiset α → R) (s : Multiset α) : coeff s (ofCoeff p) = p s :=
  rfl

instance : Mul (Series α R) where
  mul f g := ofCoeff fun s => (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum

theorem coeff_mul (s : Multiset α) (f g : Series α R) :
    coeff s (f * g) = (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum :=
  rfl

@[simp]
theorem coeff_mul_empty (f g : Series α R) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]

instance : NonUnitalNonAssocRing (Series α R) where
  zero_mul _ := by ext; simp [coeff_mul]
  mul_zero _ := by ext; simp [coeff_mul]
  left_distrib _ _ _ := by ext; simp [coeff_mul, mul_add, Multiset.sum_map_add]
  right_distrib _ _ _ := by ext; simp [coeff_mul, add_mul, Multiset.sum_map_add]

/-- Formal partial derivative: insert a new slot. -/
def D (x : α) : Series α R →+ Series α R where
  toFun f := ofCoeff (fun s => coeff (x ::ₘ s) f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_D (x : α) (s : Multiset α) (f : Series α R) :
    coeff s (D x f) = coeff (x ::ₘ s) f :=
  rfl

theorem D_mul (x : α) (f g : Series α R) :
    D x (f * g) = D x f * g + f * D x g := by
  ext
  simp [coeff_mul, coeff_D, add_comm]

open Classical in
/-- Series concentrated at the empty multiset. -/
def const : R →+ Series α R where
  toFun r := ofCoeff fun s => if s = 0 then r else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; split <;> simp

open Classical in
theorem coeff_const (s : Multiset α) (r : R) :
    coeff s (const r) = if s = 0 then r else 0 :=
  rfl

@[simp]
theorem coeff_const_empty (r : R) :
    coeff (0 : Multiset α) (const r) = r := by
  simp [coeff_const]

@[simp]
theorem D_const (x : α) (r : R) : D x (const r) = 0 := by
  ext
  simp [coeff_D, coeff_const]

theorem coeff_const_mul (s : Multiset α) (r : R) (f : Series α R) :
    coeff s (const r * f) = r * coeff s f := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, zero_mul, zero_add, ih]

theorem coeff_mul_const (s : Multiset α) (f : Series α R) (r : R) :
    coeff s (f * const r) = coeff s f * r := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, mul_zero, add_zero, ih]

instance : Ring (Series α R) where
  mul_assoc f g h := by
    ext s
    induction s using Multiset.induction_on generalizing f g h with
    | empty => simp [mul_assoc]
    | cons x s ih =>
      rw [← coeff_D, ← coeff_D]
      simp only [D_mul, add_mul, mul_add, map_add, ih, add_assoc]
  one := const 1
  one_mul f := by ext; exact (coeff_const_mul _ _ _).trans (one_mul _)
  mul_one f := by ext; exact (coeff_mul_const _ _ _).trans (mul_one _)

@[simp]
theorem const_one : const (1 : R) = (1 : Series α R) :=
  rfl

open Classical in
theorem coeff_one (s : Multiset α) :
    coeff s (1 : Series α R) = if s = 0 then 1 else 0 :=
  rfl

@[simp]
theorem coeff_one_empty :
    coeff 0 (1 : Series α R) = 1 :=
  coeff_const_empty _

@[simp]
theorem D_one (x : α) : D x (1 : Series α R) = 0 :=
  D_const _ _

theorem const_mul (x y : R) :
    const (x * y) = (const x : Series α R) * const y := by
  ext
  rw [coeff_const_mul, coeff_const, coeff_const]
  split <;> simp

/-- Pull back the colors along a map. -/
def pull (σ : β → α) : Series α R →+ Series β R where
  toFun f := ofCoeff (fun s => coeff (s.map σ) f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_pull (σ : β → α) (s : Multiset β) (f : Series α R) :
    coeff s (pull σ f) = coeff (s.map σ) f :=
  rfl

theorem D_pull (σ : β → α) (x : β) (f : Series α R) :
    D x (pull σ f) = pull σ (D (σ x) f) := by
  ext; simp [coeff_D, coeff_pull]

@[simp]
theorem pull_one (σ : β → α) : pull σ (1 : Series α R) = 1 := by
  ext
  rw [coeff_pull, coeff_one, coeff_one]
  classical
  exact if_congr Multiset.map_eq_zero rfl rfl

theorem pull_mul (σ : β → α) (f g : Series α R) :
    pull σ (f * g) = pull σ f * pull σ g := by
  ext s
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp [coeff_pull]
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D]
    simp only [D_pull, D_mul, map_add, ih]

/-- Polarized exponential. We will apply this to pairwise commuting letters `T`;
otherwise we simply multiply in one order (which can vary arbitrarily by coefficient). -/
def expo (T : α → R) : Series α R :=
  ofCoeff (fun s => (s.toList.map T).prod)

variable {T : α → R}

theorem coeff_expo (s : Multiset α) (T : α → R) :
    coeff s (expo T) = (s.toList.map T).prod :=
  rfl

@[simp]
theorem coeff_expo_empty (T : α → R) : coeff 0 (expo T) = 1 := by
  simp [coeff_expo]

theorem coeff_expo_list (hc : ∀ x y, Commute (T x) (T y)) (l : List α) :
    coeff (l : Multiset α) (expo T) = (l.map T).prod := by
  have h : List.Perm l (l : Multiset α).toList := Multiset.coe_eq_coe.mp (by simp)
  refine ((h.map T).prod_eq' ?_).symm
  rw [List.pairwise_map]
  exact List.pairwise_of_forall hc

theorem coeff_expo_cons (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = T x * coeff s (expo T) := by
  simpa only [coeff_expo, ← Multiset.cons_coe, Multiset.coe_toList, List.map_cons,
    List.prod_cons] using coeff_expo_list hc (x :: s.toList)

theorem coeff_expo_cons' (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = coeff s (expo T) * T x := by
  have e : ((s.toList ++ [x]) : Multiset α) = x ::ₘ s := by
    rw [← Multiset.coe_add, Multiset.coe_toList, add_comm, Multiset.coe_singleton,
      Multiset.singleton_add]
  rw [← e, coeff_expo_list hc]
  simp [coeff_expo]

theorem D_expo (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = expo T * const (T x) := by
  ext; rw [coeff_D, coeff_mul_const, coeff_expo_cons' hc]

theorem D_expo' (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = const (T x) * expo T := by
  ext; rw [coeff_D, coeff_const_mul, coeff_expo_cons hc]

theorem pull_expo (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α) :
    pull σ (expo T) = expo (T ∘ σ) := by
  ext s
  rw [coeff_pull]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, coeff_expo_cons hc, coeff_expo_cons (T := T ∘ σ) (fun _ _ => hc _ _), ih]
    rfl

end Series

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
