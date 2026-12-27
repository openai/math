module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Tactic.Linarith

/-!
# Real-indexed filtration

Elementary calculus; completeness stated with sequences,
to avoid committing to particular topology or norm instances.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

class Filtered (R : Type*) [Ring R] where
  atLevel : ℝ → R → Prop
  zero a : atLevel a 0
  one : atLevel 0 1
  sub {a x y} : atLevel a x → atLevel a y → atLevel a (x-y)
  mul {a b x y} : atLevel a x → atLevel b y → atLevel (a+b) (x*y)
  mono {a b x} : atLevel b x → a ≤ b → atLevel a x
  exhaustive x : ∃ a, atLevel a x
  separated {x} : (∀ a, atLevel a x) → x = 0

variable {R : Type*} [Ring R] [Filtered R] {a b c : ℝ} {x y : R}

def Fil : ℝ → R → Prop := Filtered.atLevel

def Strong (a : ℝ) (x : R) : Prop :=
  Fil a x ∧ ∃ y, x*y = 1 ∧ y*x = 1 ∧ Fil (-a) y

open Filter

def Fil.Lim (u : ℕ → R) (x : R) : Prop := ∀ a, ∀ᶠ n in atTop, Fil a (u n - x)
def Fil.Cauchy (u : ℕ → R) : Prop := ∀ a, ∃ n, ∀ i ≥ n, ∀ j ≥ n, Fil a (u i - u j)

class Filtered.Complete (R : Type*) [Ring R] [Filtered R] : Prop where
  complete {u : ℕ → R} : Fil.Cauchy u → ∃ x, Fil.Lim u x

namespace Fil

lemma zero : Fil a (0 : R) := Filtered.zero _
lemma one : Fil 0 (1 : R) := Filtered.one
lemma sub (h : Fil a x) (k : Fil a y) : Fil a (x-y) := Filtered.sub h k
lemma neg (h : Fil a x) : Fil a (-x) := by simpa using zero.sub h
lemma add (h : Fil a x) (k : Fil a y) : Fil a (x+y) := by simpa using h.sub k.neg
lemma mul (h : Fil a x) (k : Fil b y) : Fil (a+b) (x*y) := Filtered.mul h k
lemma pow (h : Fil a x) (n : ℕ) : Fil (n*a) (x^n) := by
  induction n with
  | zero => simpa using (one (R := R))
  | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul h

lemma mono (h : Fil a x) (e : b ≤ a) : Fil b x := Filtered.mono h e

lemma exhaustive (x : R) : ∃ a, Fil a x := Filtered.exhaustive x

lemma separated (h : ∀ a, Fil a x) : x = 0 := Filtered.separated h

lemma eq (h : ∀ a, Fil a (x-y)) : x = y := sub_eq_zero.mp (separated h)


def subgroup (R : Type*) [Ring R] [Filtered R] (a : ℝ) : AddSubgroup R where
  carrier := {x | Fil a x}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Fil a (f i)) : Fil a (∑ i ∈ s, f i) :=
  (subgroup R a).sum_mem h

lemma trans {z : R} (h : Fil a (x-y)) (k : Fil a (y-z)) : Fil a (x-z) := by
  simpa using h.add k

lemma symm (h : Fil a (x-y)) : Fil a (y-x) := by simpa using h.neg

lemma of_sub (h : Fil a (x-y)) (k : Fil a y) : Fil a x := by simpa using h.add k

variable {u v : ℕ → R}

lemma Lim.fil (h : Lim u x) (k : ∀ᶠ n in atTop, Fil a (u n)) : Fil a x := by
  obtain ⟨n, h', k'⟩ := ((h a).and k).exists
  exact h'.symm.of_sub k'

lemma Lim.unique (h : Lim u x) (k : Lim u y) : x = y := by
  refine Fil.eq fun a => ?_
  obtain ⟨n, h', k'⟩ := ((h a).and (k a)).exists
  exact h'.symm.trans k'

lemma Lim.const (x : R) : Lim (fun _ => x) x := by
  intro a
  simp [Fil.zero]

lemma Lim.sub (h : Lim u x) (k : Lim v y) : Lim (fun n => u n - v n) (x-y) := by
  intro a
  refine ((h a).and (k a)).mono fun _ hn => ?_
  rw [sub_sub_sub_comm]
  exact hn.1.sub hn.2

lemma Lim.mul (h : Lim u x) (k : Lim v y) : Lim (fun n => u n * v n) (x*y) := by
  obtain ⟨a,ha⟩ := exhaustive x
  obtain ⟨b,hb⟩ := exhaustive y
  intro c
  refine ((h (c-b)).and ((k b).and (k (c-a)))).mono fun n hn => ?_
  apply Fil.trans (y := x * v n)
  · rw [← sub_mul]
    exact (hn.1.mul (hn.2.1.of_sub hb)).mono (by linarith)
  · rw [← mul_sub]
    exact (ha.mul hn.2.2).mono (by linarith)

lemma Cauchy.lim [Filtered.Complete R] (h : Cauchy u) : ∃ x, Lim u x :=
  Filtered.Complete.complete h

lemma Lim.cauchy (h : Lim u x) : Cauchy u := by
  intro a
  obtain ⟨n,H⟩ := eventually_atTop.mp (h a)
  exact ⟨n,fun i hi j hj => (H i hi).trans (H j hj).symm⟩

lemma cauchy_of_step (h : ∀ a, ∀ᶠ n in atTop, Fil a (u (n+1) - u n)) : Cauchy u := by
  intro a
  obtain ⟨n,H⟩ := eventually_atTop.mp (h a)
  have r (i) (e : n ≤ i) : Fil a (u i - u n) := by
    induction i, e using Nat.le_induction with
    | base => simpa using (zero (a := a) (R := R))
    | succ i hi ih => exact (H i hi).trans ih
  exact ⟨n,fun i hi j hj => (r i hi).trans (r j hj).symm⟩

end Fil

instance (S : Subring R) : Filtered S where
  atLevel a x := Fil a (x : R)
  zero _ := Fil.zero
  one := Fil.one
  sub := Fil.sub
  mul := Fil.mul
  mono := Fil.mono
  exhaustive _ := Fil.exhaustive _
  separated h := Subtype.ext (Fil.separated h)

lemma Filtered.Complete.subring (S : Subring R) [Filtered.Complete R]
    (h : ∀ (u : ℕ → R) (x : R), (∀ n, u n ∈ S) → Fil.Lim u x → x ∈ S) :
    Filtered.Complete S := by
  refine ⟨fun {u} hu => ?_⟩
  obtain ⟨x,hx⟩ := Fil.Cauchy.lim (u := fun i => (u i : R)) hu
  exact ⟨⟨x,h _ _ (fun i => (u i).2) hx⟩,hx⟩

namespace Strong

open scoped Ring

lemma fil (h : Strong a x) : Fil a x := h.1

lemma one : Strong 0 (1 : R) := ⟨Fil.one,1,by simp,by simp,by rw [neg_zero]; exact Fil.one⟩

lemma mul (h : Strong a x) (k : Strong b y) : Strong (a+b) (x*y) := by
  obtain ⟨hx,u,e₁,e₂,hu⟩ := h
  obtain ⟨hy,v,f₁,f₂,hv⟩ := k
  exact ⟨hx.mul hy, v*u, by rw [←mul_assoc, mul_assoc x, f₁, mul_one, e₁],
    by rw [←mul_assoc, mul_assoc v, e₂, mul_one, f₂], by simpa using hv.mul hu⟩

lemma isUnit (h : Strong a x) : IsUnit x :=
  let ⟨y,e,f,_⟩ := h.2
  ⟨⟨x,y,e,f⟩,rfl⟩

lemma inverse_mul (h : Strong a x) : x⁻¹ʳ * x = 1 := Ring.inverse_mul_cancel x h.isUnit
lemma mul_inverse (h : Strong a x) : x * x⁻¹ʳ = 1 := Ring.mul_inverse_cancel x h.isUnit

lemma inverse (h : Strong a x) : Strong (-a) x⁻¹ʳ := by
  refine ⟨?_, x, h.inverse_mul, h.mul_inverse, by simpa using h.fil⟩
  obtain ⟨y,e,_,hy⟩ := h.2
  rwa [left_inv_eq_right_inv h.inverse_mul e]

lemma pow (h : Strong a x) (n : ℕ) : Strong (n*a) (x^n) := by
  induction n with
  | zero => simpa using (one (R := R))
  | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul h

lemma zpow {u : Rˣ} (h : Strong a (u : R)) (n : ℤ) :
    Strong (n*a) ((u^n : Rˣ) : R) := by
  have aux : Strong (-a) ((u⁻¹ : Rˣ) : R) := by rw [← Ring.inverse_unit]; exact h.inverse
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    simpa [add_mul] using aux.pow (n+1)

lemma map {S : Type*} [Ring S] [Filtered S] (h : Strong a x) (f : R →+* S)
    (hf : ∀ ⦃a : ℝ⦄ ⦃x : R⦄, Fil a x → Fil a (f x)) : Strong a (f x) := by
  obtain ⟨hx,u,e,d,hu⟩ := h
  exact ⟨hf hx, f u, by rw [←map_mul,e,map_one], by rw [←map_mul,d,map_one], hf hu⟩

lemma mapScale {S : Type*} [Ring S] [Filtered S] (h : Strong a x) (f : R →+* S)
    (hf : ∀ ⦃a : ℝ⦄ ⦃x : R⦄, Fil a x → Fil (b*a) (f x)) : Strong (b*a) (f x) := by
  obtain ⟨hx,u,e,d,hu⟩ := h
  exact ⟨hf hx, f u, by rw [←map_mul,e,map_one], by rw [←map_mul,d,map_one], by simpa using hf hu⟩

lemma neg (h : Strong a x) : Strong a (-x) := by
  obtain ⟨hx,u,e,d,hu⟩ := h
  exact ⟨hx.neg, -u, by simpa, by simpa, hu.neg⟩

variable [Filtered.Complete R]

lemma one_sub (h : Fil a x) (e : 0 < a) : Strong 0 (1-x) := by
  have lim : Fil.Lim (fun n => x^n) 0 := by
    intro b
    obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
    refine eventually_atTop.mpr ⟨n,fun i hi => ?_⟩
    rw [sub_zero]
    exact (h.pow i).mono ((div_le_iff₀ e).mp (hn.le.trans (by exact_mod_cast hi)))
  have c : Fil.Cauchy (fun n => ∑ i ∈ Finset.range n, x^i) := by
    apply Fil.cauchy_of_step
    intro b
    simpa [Finset.sum_range_succ] using lim b
  obtain ⟨y,hy⟩ := c.lim
  have l := (Fil.Lim.const (1:R)).sub lim
  refine ⟨Fil.one.sub (h.mono e.le), y, ?_, ?_, ?_⟩
  · apply ((Fil.Lim.const _).mul hy).unique
    simpa [mul_neg_geom_sum] using l
  · apply (hy.mul (Fil.Lim.const _)).unique
    simpa [geom_sum_mul_neg] using l
  · apply hy.fil
    exact Eventually.of_forall fun n => Fil.sum fun i _ => (h.pow i).mono (by rw [neg_zero]; positivity)

lemma perturb (h : Strong a x) (he : Fil b (x-y)) (e : a < b) : Strong a y := by
  have q := h.inverse.fil.mul he
  have H := h.mul (one_sub q (by linarith))
  rwa [add_zero,mul_sub,mul_one,←mul_assoc,h.mul_inverse,one_mul,sub_sub_cancel] at H

lemma add (h : Strong a x) (k : Fil b y) (e : a < b) : Strong a (x+y) :=
  h.perturb (by simpa using k.neg) e

lemma sub (h : Strong a x) (k : Fil b y) (e : a < b) : Strong a (x-y) :=
  h.perturb (by simpa) e

end Strong

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
