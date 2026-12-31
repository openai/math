module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Residue field for soft-bounded Robinson scalars

For the finite-dimensional incidence and genericity arguments (in particular, those
stating noncoincidence for **all** words with coefficients of subpower height) it is
convenient to reduce equations modulo positive price. This gives another ordered field.
A nonzero residue means price exactly zero; this does *not* mean bounded above and below
by positive standard reals!

Definitions in `ADS.ZoomCalc`:

* `RF`, the ordered residue field
* `RF.ring`, the subring of elements with price at least zero
* `RF.reduce`, the quotient map (with the ring as its domain)
* `res`, residue function on `K` (extended by zero)

Primarily for algebraic manipulations; we will not need to evaluate general transcendental
functions in this field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

variable [Zoom] {x y : K}

/-- Subring of elements with price at least zero. -/
@[expose] def RF.ring : Subring K where
  carrier := {x | Price 0 x}
  zero_mem' := show Price 0 (0 : K) from .zero
  one_mem' := show Price 0 (1 : K) from .one
  add_mem' {a b} hx hy := show Price 0 (a+b) from .add hx hy
  neg_mem' {a} hx := show Price 0 (-a) from .neg hx
  mul_mem' {a b} hx hy := show Price 0 (a*b) from
    .mono (.mul hx hy) (zero_add _).ge

private def negligible : Ideal RF.ring where
  carrier := {x | High 0 (x : K)}
  zero_mem' := High.zero
  add_mem' hx hy := High.add hx hy
  smul_mem' x _ hy := (Price.mul_high x.property hy).mono (zero_add _).ge

/-- Ordered residue field. -/
def RF : Type := (↥RF.ring ⧸ negligible)

namespace RF

theorem mem_ring : x ∈ ring ↔ Price 0 x := Iff.rfl

section Field

private local instance : CommRing RF :=
  inferInstanceAs (CommRing (↥ring ⧸ negligible))

private def f : ring →+* RF := Ideal.Quotient.mk negligible

private theorem surj : Function.Surjective f := Ideal.Quotient.mk_surjective

private theorem kernel {a : ring} : f a = 0 ↔ High 0 (a : K) :=
  Ideal.Quotient.eq_zero_iff_mem

private theorem isField : IsField RF where
  mul_comm := mul_comm
  exists_pair_ne :=
    ⟨f 1, 0, fun h => (ExactPrice.one (A:=K)).low (kernel.mp h)⟩
  mul_inv_cancel {b} hb := by
    obtain ⟨a, rfl⟩ := surj b
    have h : Low 0 (a : K) := fun e => hb (kernel.mpr e)
    let c : ring := ⟨(a : K)⁻¹, h.inv.mono neg_zero.ge⟩
    have e : a * c = 1 := Subtype.ext (mul_inv_cancel₀ h.ne_zero)
    exact ⟨f c, by rw [← map_mul, e, map_one]⟩

@[no_expose] instance : Field RF := isField.toField

end Field

/-- Reduction homomorphism. -/
def reduce : ring →+* RF := f

theorem reduce_surjective : Function.Surjective reduce := surj

theorem reduce_eq_zero {a : ring} : reduce a = 0 ↔ High 0 (a : K) := kernel

private def cone : RingCone RF where
  carrier := {z | ∃ a : ring, reduce a = z ∧ 0 ≤ a}
  zero_mem' := ⟨_, map_zero _, le_rfl⟩
  one_mem' := ⟨_, map_one _, zero_le_one⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨_, map_add _ _ _, add_nonneg ha hb⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨_, map_mul _ _ _, mul_nonneg ha hb⟩
  eq_zero_of_mem_of_neg_mem' := by
    rintro _ ⟨a,rfl,ha⟩ ⟨b,e,hb⟩
    have h : reduce (a + b) = 0 := by rw [map_add, e, add_neg_cancel]
    apply reduce_eq_zero.mpr
    apply (reduce_eq_zero.mp h).of_abs_le
    exact (abs_of_nonneg ha).le.trans
      ((le_add_of_nonneg_right hb).trans (le_abs_self _))

private local instance : HasMemOrNegMem cone where
  mem_or_neg_mem z := by
    obtain ⟨a,rfl⟩ := reduce_surjective z
    rcases le_total 0 a with h|h
    · exact .inl ⟨a,rfl,h⟩
    · exact .inr ⟨_,map_neg _ _,neg_nonneg.mpr h⟩

open Classical in
@[no_expose] instance : LinearOrder RF := .mkOfAddGroupCone cone

instance : IsStrictOrderedRing RF := by
  have : IsOrderedRing RF := .mkOfCone cone
  exact IsOrderedRing.toIsStrictOrderedRing RF

theorem reduce_monotone : Monotone reduce := by
  intro a b h
  show reduce b - reduce a ∈ cone
  exact ⟨_, map_sub _ _ _, sub_nonneg.mpr h⟩

end RF

open Classical in
/-- Residue, extended by zero outside the valuation ring. -/
def res (x : K) : RF := if h : Price 0 x then RF.reduce ⟨x,h⟩ else 0

namespace RF

theorem res_eq (hx : Price 0 x) : res x = reduce ⟨x,hx⟩ := dite_eq_left hx

theorem res_eq_zero (hx : Price 0 x) : res x = 0 ↔ High 0 x := by
  rw [res_eq hx]
  exact reduce_eq_zero

theorem res_of_not_price (hx : ¬ Price 0 x) : res x = 0 := dite_eq_right hx

theorem res_ne_zero : res x ≠ 0 ↔ ExactPrice 0 x := by
  constructor
  · intro h
    by_cases hx : Price 0 x
    · exact ⟨hx, mt (res_eq_zero hx).mpr h⟩
    · exact (h (res_of_not_price hx)).elim
  · exact fun h => mt (res_eq_zero h.price).mp h.low

@[simp] theorem res_coe (x : ring) : res x = reduce x := res_eq x.property

theorem exists_res (a : RF) : ∃ x : K, Price 0 x ∧ res x = a := by
  obtain ⟨x,rfl⟩ := reduce_surjective a
  exact ⟨_,x.property,res_coe x⟩

@[simp] theorem res_zero : res 0 = 0 := (res_coe 0).trans (map_zero _)

@[simp] theorem res_one : res 1 = 1 := (res_coe 1).trans (map_one _)

@[simp] theorem res_neg (x : K) : res (-x) = -res x := by
  by_cases hx : Price 0 x
  · rw [res_eq hx.neg, res_eq hx]
    exact map_neg reduce ⟨_,hx⟩
  · rw [res_of_not_price (mt price_neg_iff.mp hx), res_of_not_price hx, neg_zero]

theorem res_add (hx : Price 0 x) (hy : Price 0 y) : res (x+y) = res x + res y := by
  rw [res_eq (hx.add hy), res_eq hx, res_eq hy]
  exact map_add reduce ⟨_,hx⟩ ⟨_,hy⟩

theorem res_sub (hx : Price 0 x) (hy : Price 0 y) : res (x-y) = res x - res y := by
  rw [res_eq (hx.sub hy), res_eq hx, res_eq hy]
  exact map_sub reduce ⟨_,hx⟩ ⟨_,hy⟩

theorem res_mul (hx : Price 0 x) (hy : Price 0 y) : res (x*y) = res x * res y := by
  rw [res_eq ((hx.mul hy).mono (zero_add _).ge), res_eq hx, res_eq hy]
  exact map_mul reduce ⟨_,hx⟩ ⟨_,hy⟩

theorem res_eq_res (hx : Price 0 x) (hy : Price 0 y) :
    res x = res y ↔ High 0 (x-y) := by
  rw [← sub_eq_zero, ← res_sub hx hy, res_eq_zero (hx.sub hy)]

@[simp] theorem res_inv (x : K) : res x⁻¹ = (res x)⁻¹ := by
  by_cases h : res x = 0
  · rw [h,inv_zero]
    by_contra e
    have h' := (res_ne_zero.mp e).inv
    rw [inv_inv,neg_zero] at h'
    exact res_ne_zero.mpr h' h
  · apply (inv_eq_of_mul_eq_one_right _).symm
    have he := res_ne_zero.mp h
    rw [← res_mul he.price (he.low.inv.mono neg_zero.ge), mul_inv_cancel₀ he.ne_zero, res_one]

theorem res_div (hx : Price 0 x) (hy : Low 0 y) : res (x/y) = res x / res y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, res_mul hx (hy.inv.mono neg_zero.ge), res_inv]

theorem res_pow (hx : Price 0 x) (n : ℕ) : res (x^n) = (res x)^n := by
  rw [res_eq ((hx.pow n).mono (mul_zero _).ge), res_eq hx]
  exact map_pow reduce ⟨_,hx⟩ n

theorem res_sum {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, Price 0 (f i)) :
    res (∑ i ∈ s, f i) = ∑ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, res_zero]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Price 0 (f j) := fun j hj => h _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      res_add (h _ (Finset.mem_insert_self ..)) (.sum hs), ih hs]

theorem res_prod {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, Price 0 (f i)) :
    res (∏ i ∈ s, f i) = ∏ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, res_one]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Price 0 (f j) := fun j hj => h _ (Finset.mem_insert_of_mem hj)
    have hp : Price 0 (∏ i ∈ s, f i) := (Price.prod hs).mono (Finset.sum_const_zero).ge
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      res_mul (h _ (Finset.mem_insert_self ..)) hp, ih hs]

theorem res_le_res (hx : Price 0 x) (hy : Price 0 y) (h : x ≤ y) : res x ≤ res y := by
  rw [res_eq hx,res_eq hy]
  exact reduce_monotone h

theorem res_nonneg (h : 0 ≤ x) : 0 ≤ res x := by
  by_cases hx : Price 0 x
  · exact res_zero ▸ res_le_res .zero hx h
  · exact (res_of_not_price hx).ge

@[simp] theorem res_abs (x : K) : res |x| = |res x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (res_nonneg h)]
  · have hx := res_nonneg (neg_nonneg.mpr h)
    rw [res_neg, neg_nonneg] at hx
    rw [abs_of_nonpos h, abs_of_nonpos hx, res_neg]

/-- Canonical embedding. -/
def real : ℝ →+* RF := reduce.comp (K.real.codRestrict ring Price.real)

theorem res_real (x : ℝ) : res (K.real x) = real x := res_eq (.real x)

theorem real_strictMono : StrictMono real :=
  Monotone.strictMono_of_injective
    (fun _ _ h => reduce_monotone (show K.real _ ≤ K.real _ from K.real_strictMono.monotone h))
    real.injective

@[simp] theorem res_natCast (n : ℕ) : res n = (n : RF) := by
  simpa only [map_natCast] using res_real n
@[simp] theorem res_ofNat (n : ℕ) [n.AtLeastTwo] : res ofNat(n) = ofNat(n) := res_natCast n
@[simp] theorem res_intCast (n : ℤ) : res n = (n : RF) := by
  simpa only [map_intCast] using res_real n
@[simp] theorem res_ratCast (n : ℚ) : res n = (n : RF) := by
  simpa only [map_ratCast] using res_real n

end RF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
