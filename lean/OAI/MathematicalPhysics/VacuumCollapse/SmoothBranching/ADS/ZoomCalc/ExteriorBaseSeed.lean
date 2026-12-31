module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Robinson field for symbolic high-frequency operations

We often need the *same* expression simultaneously to many orders:
the discarded term at one price, the linear term in a different scale
calculation, certain derivatives, etc. It's helpful that an asymptotic
expansion to all (standard) orders determines exactly one answer modulo
flat errors.

At a given "zoom", or positive infinitesimal scale, our set-up is this:
* The scalar field `K` (Robinson field): moderate modulo flat.
  Ordered field.
* Valuation, or price. A quantity has price `p` when bounded by
  (scale)^p up to **subpower losses**.
* We also have the ordinary ultrapower language, the way in and out of
  these symbolic operations; e.g. "evaluate `f` at any reading of `x`".
* And we'll build a calculus over the scalar field. In particular we can
  differentiate and keep track of widths and regularity without having
  to count derivatives in advance.

This file constructs `K` and its representation relation `Reads`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

noncomputable section

open Ultra

/-! ### Representation -/

/-- `Raw` type for a shape and the reading relation. -/
class Reps (A : Type) (Raw : outParam Type) where
  Reads : A → Hy Raw → Prop
  exists_reads (a : A) : ∃ x, Reads a x
  unique {x : Hy Raw} {a b : A} : Reads a x → Reads b x → a = b
  congr {x y : Hy Raw} {a : A} : Reads a x → Ev (x = y) → Reads a y

/-- Raw type. -/
abbrev Raw (A : Type) {R : Type} [Reps A R] := R

/-- The value is represented by this family. -/
abbrev Reads {A R : Type} [Reps A R] (a : A) (x : Hy R) : Prop := Reps.Reads a x

variable {A R : Type} [Reps A R] {x y : Hy R} {a b : A}

theorem exists_reads (a : A) : ∃ x, Reads a x := Reps.exists_reads a

theorem Reads.uniq (ha : Reads a x) (hb : Reads b x) : a = b := Reps.unique ha hb

theorem Reads.congr (hx : Reads a x) (h : Ev (x = y)) : Reads a y := Reps.congr hx h

theorem Reads.eq (hx : Reads a x) (hy : Reads b y) (h : Ev (x = y)) : a = b :=
  (hx.congr h).uniq hy

/-! ### Power scale -/

class Zoom where
  eps : Hy ℝ
  pos [UIdx] : 0 < eps
  tiny : eps ≺ 1

variable [Zoom]

@[expose] def Zoom.big : Hy ℝ := Zoom.eps⁻¹

theorem Zoom.huge : Huge 0 Zoom.big := by
  intro x hx
  obtain ⟨c, hc⟩ := std_zero_iff.mp hx
  have hc' : Ev (c < Zoom.big) := by
    by_contra hno
    apply Zoom.tiny
    refine .of_at c ?_
    refine (ev_not.mpr hno).mono ?_
    intro i hi
    rw [abs_one, abs_of_pos Zoom.pos]
    exact (div_le_iff₀ Zoom.pos).mp (by rw [one_div]; exact le_of_not_gt hi)
  filter_upwards [hc',hc] with i hi h
  exact h.trans_lt hi

theorem Zoom.big_pos [UIdx] : 0 < Zoom.big := inv_pos.mpr Zoom.pos

/-- Raw scale to a given power. -/
@[expose] def stepR (p : ℝ) : Hy ℝ := Zoom.big ^ (-p)

variable {p q : ℝ}

theorem stepR_eq [UIdx] (p : ℝ) : stepR p = Zoom.eps ^ p := by
  rw [stepR, Real.rpow_neg Zoom.big_pos.le, Zoom.big, Real.inv_rpow Zoom.pos.le, inv_inv]

theorem stepR_pos [UIdx] (p : ℝ) : 0 < stepR p :=
  Real.rpow_pos_of_pos Zoom.big_pos _

@[simp] theorem stepR_zero [UIdx] : stepR 0 = 1 := by simp only [stepR, neg_zero, Real.rpow_zero]

theorem stepR_add [UIdx] (p q : ℝ) : stepR (p+q) = stepR p * stepR q := by
  simp only [stepR, neg_add, Real.rpow_add Zoom.big_pos]

theorem stepR_neg [UIdx] (p : ℝ) : stepR (-p) = (stepR p)⁻¹ := Real.rpow_neg Zoom.big_pos.le _

theorem stepR_lt (h : p < q) : Ev (stepR q < stepR p) :=
  Zoom.huge.one_lt.mono fun hx => Real.rpow_lt_rpow_of_exponent_lt hx (neg_lt_neg h)

/-! ### Moderate and flat families -/

abbrev wide : Budget := Budget.poly 0 Zoom.big

@[expose] def Moderate (x : Hy ℝ) : Prop := x ≲[wide] 1
@[expose] def Flat (x : Hy ℝ) : Prop := x ≺[wide] 1

variable {x y : Hy ℝ}

theorem stepR_wide (p : ℝ) : stepR p ≐[wide] 1 := Zoom.huge.same_poly_rpow (.const _)

theorem moderate_stepR (p : ℝ) : Moderate (stepR p) := (stepR_wide p).1

theorem not_flat_stepR (p : ℝ) : ¬ Flat (stepR p) := fun h => h (stepR_wide p).2

namespace Moderate

theorem bound (hx : Moderate x) : x ≲[wide] 1 := hx

theorem const (c : ℝ) : Moderate c := Budget.Bound.const c

theorem add (hx : Moderate x) (hy : Moderate y) : Moderate (x+y) := hx.bound.add hy
theorem neg (hx : Moderate x) : Moderate (-x) := hx.bound.neg
theorem sub (hx : Moderate x) (hy : Moderate y) : Moderate (x-y) := hx.bound.sub hy

theorem mul (hx : Moderate x) (hy : Moderate y) : Moderate (x*y) := hx.bound.mul_left hy

theorem of_bound (hy : Moderate y) (h : x ≲[wide] y) : Moderate x := h.trans hy

theorem congr (hx : Moderate x) (h : Ev (x = y)) : Moderate y :=
  hx.of_bound (.of_ev_eq (h.mono Eq.symm))

end Moderate

namespace Flat

theorem moderate (h : Flat x) : Moderate x := Budget.StrictBound.bound h

theorem zero : Flat 0 := by
  intro h
  exact ev_not.mp (h.nz (.of_forall one_ne_zero)) (.of_forall rfl)

theorem of_bound (hy : Flat y) (h : x ≲[wide] y) : Flat x := fun g => hy (g.trans h)

theorem congr (hx : Flat x) (h : Ev (x = y)) : Flat y :=
  hx.of_bound (.of_ev_eq (h.mono Eq.symm))

theorem of_zero (h : Ev (x = 0)) : Flat x := zero.of_bound (.of_ev_eq h)

theorem add (hx : Flat x) (hy : Flat y) : Flat (x+y) := by
  rcases wide.total x y with h | h
  · exact hy.of_bound (h.add .rfl)
  · exact hx.of_bound (.add .rfl h)

theorem neg (hx : Flat x) : Flat (-x) := hx.of_bound (.neg .rfl)

theorem sub (hx : Flat x) (hy : Flat y) : Flat (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul_left (hy : Flat y) (hx : Moderate x) : Flat (x*y) :=
  hy.of_bound (hx.bound.mul_left .rfl)

theorem lt (hx : Flat x) (p : ℝ) : Ev (|x| < stepR p) := by
  have h : x ≺[wide] stepR p := fun g => hx ((stepR_wide p).2.trans g)
  exact h.strict.lt.mono fun e => e.trans_eq (abs_of_pos (stepR_pos _))

end Flat

theorem wide_iff :
    x ≲[wide] y ↔ ∃ p : ℝ, Ev (|x| ≤ stepR p * |y|) := by
  rw [Zoom.huge.bound_poly_iff]
  refine ⟨?_, fun ⟨p,h⟩ => ⟨_, .const (-p), h⟩⟩
  rintro ⟨d, hd, h⟩
  obtain ⟨q, hq⟩ := std_zero_iff.mp hd
  refine ⟨-q, ?_⟩
  filter_upwards [hq,h] with i hq h
  rwa [stepR, neg_neg, ← hq]

theorem moderate_iff : Moderate x ↔ ∃ p : ℝ, Ev (|x| ≤ stepR p) := by
  simp only [Moderate, wide_iff, abs_one, mul_one]

theorem of_not_flat (hx : ¬ Flat x) : 1 ≲[wide] x := not_not.mp hx

theorem lo_of_not_flat (hx : ¬ Flat x) : ∃ p : ℝ, Ev (stepR p ≤ |x|) := by
  obtain ⟨q,h⟩ := wide_iff.mp (of_not_flat hx)
  refine ⟨-q, h.mono fun h => ?_⟩
  rw [stepR_neg, ← one_div, div_le_iff₀' (stepR_pos q)]
  rwa [abs_one] at h

theorem flat_iff : Flat x ↔ ∀ p : ℝ, Ev (|x| < stepR p) := by
  refine ⟨Flat.lt, fun h => ?_⟩
  by_contra hn
  obtain ⟨p,hp⟩ := lo_of_not_flat hn
  exact ev_not.mp (hp.mono not_lt.mpr) (h p)

theorem nz_of_not_flat (hx : ¬ Flat x) : Ev (x ≠ 0) :=
  (of_not_flat hx).nz (.of_forall one_ne_zero)

theorem moderate_inv (hx : ¬ Flat x) : Moderate x⁻¹ := by
  obtain ⟨p,hp⟩ := lo_of_not_flat hx
  refine moderate_iff.mpr ⟨-p, hp.mono fun h => ?_⟩
  rw [abs_inv, stepR_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (stepR_pos p) h

/-! ### The field, as a quotient ring -/

private def small : Subring (UIdx → ℝ) where
  carrier := {f | Moderate @f}
  zero_mem' := Moderate.const 0
  one_mem' := Moderate.const 1
  add_mem' hx hy := Moderate.add hx hy
  mul_mem' hx hy := Moderate.mul hx hy
  neg_mem' hx := Moderate.neg hx

private def negligible : Ideal small where
  carrier := {f | Flat (@f.val)}
  zero_mem' := Flat.zero
  add_mem' hx hy := Flat.add hx hy
  smul_mem' x _ hy := Flat.mul_left hy x.property

/-- The Robinson field. -/
def K : Type := (↥small ⧸ negligible)

@[instance_reducible] private def ringK : CommRing K :=
  inferInstanceAs (CommRing (↥small ⧸ negligible))

section
attribute [local instance] ringK

private def quotient : small →+* K := Ideal.Quotient.mk negligible

private theorem kernel {f : small} : quotient f = 0 ↔ Flat (@f.val) :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Implementation of `Reads` for `K`. -/
def ReadsK (a : K) (x : Hy ℝ) : Prop := ∃ h : Moderate x, quotient ⟨@x,h⟩ = a

instance : Reps K ℝ where
  Reads := ReadsK
  exists_reads a := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := negligible) a
    exact ⟨@f.val, f.property, hf⟩
  unique := by
    rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    rfl
  congr := by
    rintro x y a ⟨hx,rfl⟩ h
    refine ⟨hx.congr h, ?_⟩
    rw [← sub_eq_zero, ← map_sub, kernel]
    exact Flat.of_zero (h.mono fun he => sub_eq_zero.mpr he.symm)

variable {a b : K}

theorem Reads.moderate (hx : Reads a x) : Moderate x := hx.1

theorem Moderate.exists_value (hx : Moderate x) : ∃ a : K, Reads a x := ⟨_,hx,rfl⟩

private theorem isField : IsField K where
  mul_comm := mul_comm
  exists_pair_ne := by
    refine ⟨quotient 1, 0, fun e => ?_⟩
    have h : Flat 1 := kernel.mp e
    exact h .rfl
  mul_inv_cancel {a} ha := by
    obtain ⟨x,hx,rfl⟩ := exists_reads a
    have h : ¬ Flat x := mt (kernel (f:=⟨_,hx⟩)).mpr ha
    refine ⟨quotient ⟨fun i => (@x i)⁻¹, moderate_inv h⟩, ?_⟩
    rw [← map_one quotient, ← sub_eq_zero, ← map_mul, ← map_sub, kernel]
    exact Flat.of_zero ((nz_of_not_flat h).mono fun h => sub_eq_zero.mpr (mul_inv_cancel₀ h))

@[no_expose] instance : Field K := isField.toField

end

variable {a b : K}

namespace Reads

theorem flat_iff (hx : Reads a x) : Flat x ↔ a = 0 := by
  obtain ⟨h,rfl⟩ := hx
  exact (kernel (f:=⟨_,h⟩)).symm

theorem zeroK : Reads (0:K) 0 := ⟨.const _, quotient.map_zero⟩
theorem oneK : Reads (1:K) 1 := ⟨.const _, quotient.map_one⟩

theorem addK (hx : Reads a x) (hy : Reads b y) : Reads (a+b) (x+y) := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  exact ⟨hx.add hy, quotient.map_add ⟨_,hx⟩ ⟨_,hy⟩⟩

theorem mulK (hx : Reads a x) (hy : Reads b y) : Reads (a*b) (x*y) := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  exact ⟨hx.mul hy, quotient.map_mul ⟨_,hx⟩ ⟨_,hy⟩⟩

theorem negK (hx : Reads a x) : Reads (-a) (-x) := by
  obtain ⟨hx,rfl⟩ := hx
  exact ⟨hx.neg, map_neg quotient ⟨_,hx⟩⟩

end Reads

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
