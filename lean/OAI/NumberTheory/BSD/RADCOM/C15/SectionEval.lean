module
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Testing homogeneous ideal membership with arbitrary evaluations

`SectionEval D R S` is a flexible relation saying some elements of R,
as homogeneous elements in degrees in D, can be evaluated in S.
An example: those sections of standard width which are norm-integral
can be evaluated into any quotient of their graded ring.

The zero test `SectionEval.decompose` gives homogeneous ideal membership
by checking just that the output has a zero value if any assigned values
of input generators are zero. No explicit validity requirements (on either
generators or output) and no dependent types in downstream calculations.
This is intended for `ImgLE` (and local) literal kernel tests of the final
comparison and extraction steps.
-/

namespace OAI.NumberTheory.BSD.RADCOM

universe u v w

@[expose] public section

/-- Evaluation on some elements in some degrees. -/
structure SectionEval (D : Type*) (R : Type*) (S : Type*) [AddCommGroup D] [CommRing R] [CommRing S] where
  Val : D → R → S → Prop
  unique : ∀ {d x a b}, Val d x a → Val d x b → a = b
  zero : ∀ d, Val d 0 0
  one : Val 0 1 1
  neg : ∀ {d x a}, Val d x a → Val d (-x) (-a)
  add : ∀ {d x y a b}, Val d x a → Val d y b → Val d (x + y) (a + b)
  mul : ∀ {d e x y a b}, Val d x a → Val e y b → Val (d + e) (x * y) (a * b)

end

namespace SectionEval

variable {D : Type u} {R : Type v} [AddCommGroup D] [CommRing R]

@[expose] public section

variable {S : Type*} [CommRing S]
variable {v : SectionEval D R S}
variable {d e : D} {x y : R} {a b : S}

lemma Val.cast (hx : v.Val d x a) (h : d = e) : v.Val e x a := h ▸ hx
lemma Val.congr (hx : v.Val d x a) (h : a = b) : v.Val d x b := h ▸ hx

lemma Val.unique (hx : v.Val d x a) (hy : v.Val d x b) : a = b :=
  v.unique hx hy

lemma Val.neg (hx : v.Val d x a) : v.Val d (-x) (-a) := v.neg hx

lemma Val.add (hx : v.Val d x a) (hy : v.Val d y b) :
    v.Val d (x + y) (a + b) := v.add hx hy

lemma Val.sub (hx : v.Val d x a) (hy : v.Val d y b) :
    v.Val d (x - y) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Val.mul (hx : v.Val d x a) (hy : v.Val e y b) :
    v.Val (d + e) (x * y) (a * b) := v.mul hx hy

lemma Val.pow (hx : v.Val d x a) (n : ℕ) :
    v.Val (n • d) (x ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using v.one
  | succ n ih =>
    rw [succ_nsmul, pow_succ, pow_succ]
    exact ih.mul hx

lemma Val.pow₀ {x : R} {a : S} (hx : v.Val 0 x a) (n : ℕ) :
    v.Val 0 (x ^ n) (a ^ n) :=
  (hx.pow n).cast (smul_zero n)

variable (v)

lemma natCast (n : ℕ) : v.Val 0 n n := by
  induction n with
  | zero => simpa using v.zero 0
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact ih.add v.one

lemma intCast (n : ℤ) : v.Val 0 n n := by
  cases n with
  | ofNat n => simpa using v.natCast n
  | negSucc n =>
    change v.Val 0 ↑(-(n.succ : ℤ)) ↑(-(n.succ : ℤ))
    simpa using (v.natCast n.succ).neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → R} {g : ι → S}
    (h : ∀ i ∈ s, v.Val d (f i) (g i)) :
    v.Val d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using v.zero d
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Values exist on a specified class. -/
def Covers (H : D → R → Prop) : Prop := ∀ ⦃d x⦄, H d x → ∃ a, v.Val d x a

/-- Closure conditions on a chosen graded class. -/
structure Closed (H : D → R → Prop) : Prop where
  zero : ∀ d, H d 0
  neg : ∀ {d x}, H d x → H d (-x)
  add : ∀ {d x y}, H d x → H d y → H d (x + y)
  one : H 0 1
  mul : ∀ {d e x y}, H d x → H e y → H (d + e) (x * y)

end

open scoped DirectSum

section
variable (A : D → AddSubgroup R) [SetLike.GradedMonoid A]
local notation "η" => DirectSum.of (fun d => A d)

/-- Evaluate from a hom on the whole graded ring. -/
private def ofHom [DecidableEq D] {S : Type*} [CommRing S]
    (f : (⨁ d, A d) →+* S) : SectionEval D R S where
  Val d x s := ∃ hx, f (η d ⟨x, hx⟩) = s
  unique := by
    rintro d x _ _ ⟨hx, rfl⟩ ⟨_, rfl⟩
    rfl
  zero d := by
    refine ⟨zero_mem _, ?_⟩
    change f (η d 0) = _
    rw [map_zero, map_zero]
  one := ⟨SetLike.one_mem_graded A, map_one f⟩
  neg := by
    rintro d x _ ⟨hx, rfl⟩
    refine ⟨neg_mem hx, ?_⟩
    rw [← map_neg, ← map_neg]
    rfl
  add := by
    rintro d x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
    refine ⟨add_mem hx hy, ?_⟩
    rw [← map_add, ← map_add]
    rfl
  mul := by
    rintro d e x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
    refine ⟨SetLike.GradedMul.mul_mem hx hy, ?_⟩
    rw [← map_mul, DirectSum.of_mul_of]
    rfl

private theorem consequent {S : Type w} [CommRing S] {ι : Type*} [Fintype ι]
    (g : ι → S) (p : S →+ R) {x : R}
    (h : ∀ (T : Type w) [CommRing T] (f : S →+* T),
      (∀ i, f (g i) = 0) → ∃ a, p a = x ∧ f a = 0) :
    ∃ r : ι → S, x = ∑ i, p (g i * r i) := by
  let I : Ideal S := Submodule.span S (Set.range g)
  obtain ⟨a, ha, h0⟩ := h _ (Ideal.Quotient.mk I) fun i =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  refine ⟨r, ?_⟩
  rw [← ha, ← hr, map_sum]
  exact Finset.sum_congr rfl (fun i _ => congrArg p (mul_comm _ _))

omit [SetLike.GradedMonoid A] in
private def coeff (d : D) : (⨁ d, A d) →+ R where
  toFun x := x d
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem factor_homogeneous [DecidableEq D] (d e : D) (y : R) [Decidable (y ∈ A e)]
    (r : ⨁ d, A d) :
    ∃ z, z ∈ A (d-e) ∧
      coeff A d ((if h : y ∈ A e then η e ⟨y,h⟩ else 0) * r) = y * z := by
  by_cases hy : y ∈ A e
  · refine ⟨_, (r (d-e)).property, ?_⟩
    rw [dite_eq_left hy]
    have h := DirectSum.coe_of_mul_apply_add A (i := e) ⟨y,hy⟩ r (d-e)
    rw [add_sub_cancel] at h
    exact h
  · exact ⟨0, zero_mem _, by rw [dite_eq_right hy, zero_mul, map_zero, mul_zero]⟩

private theorem decomposeAux
    {d : D} {x : R} {ι : Type*} [Fintype ι] {e : ι → D} {y : ι → R}
    (htest : ∀ (S : Type (max u v)) [CommRing S] (v : SectionEval D R S),
      v.Covers (fun t a => a ∈ A t) →
      (∀ (i : ι) {a}, v.Val (e i) (y i) a → a = 0) →
      v.Val d x 0) :
    ∃ z : ι → R, (∀ i, z i ∈ A (d - e i)) ∧ x = ∑ i, y i * z i := by
  classical
  -- Invalid generators have no assigned values; replace by zero.
  let g (i : ι) : ⨁ d, A d := if h : y i ∈ A (e i) then η _ ⟨y i, h⟩ else 0
  obtain ⟨r, hr⟩ := consequent g (coeff A d) (x := x) (by
    intro S _ f hf
    obtain ⟨hx,h0⟩ := htest S (ofHom A f) (fun _ _ h => ⟨_, h, rfl⟩) (by
      rintro i _ ⟨hi,rfl⟩
      simpa only [g, hi, dite_true] using hf i)
    refine ⟨η d ⟨x,hx⟩, ?_, h0⟩
    change (η d ⟨x,hx⟩ d).val = x
    rw [DirectSum.of_eq_same])
  have hi := fun i => factor_homogeneous A d (e i) (y i) (r i)
  exact ⟨fun i => (hi i).choose, fun i => (hi i).choose_spec.1,
    hr.trans (Finset.sum_congr rfl fun i _ => (hi i).choose_spec.2)⟩

end

/-- It suffices for homogeneous ideal membership that an assigned zero value
can be deduced whenever all assigned values at the generators are zero. -/
public theorem decompose {H : D → R → Prop} (hc : Closed H)
    {d : D} {x : R} {ι : Type*} [Fintype ι] {e : ι → D} {y : ι → R}
    (htest : ∀ (S : Type (max u v)) [CommRing S] (v : SectionEval D R S),
      v.Covers H →
      (∀ (i : ι) {a}, v.Val (e i) (y i) a → a = 0) →
      v.Val d x 0) :
    ∃ z : ι → R, (∀ i, H (d - e i) (z i)) ∧ x = ∑ i, y i * z i := by
  let A (t : D) : AddSubgroup R :=
    { carrier := {x | H t x}
      zero_mem' := hc.zero t
      add_mem' := hc.add
      neg_mem' := hc.neg }
  have : SetLike.GradedMonoid A := { one_mem := hc.one, mul_mem := fun {_ _} => hc.mul }
  exact decomposeAux A htest

end SectionEval
end OAI.NumberTheory.BSD.RADCOM
