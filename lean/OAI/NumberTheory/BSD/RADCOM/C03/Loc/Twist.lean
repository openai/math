module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Shift
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Line

/-!
# Shifts as central factors; shift effects on degree and maps

`shift_mul` expands `shift (A*B)` putting shift on the first factor;
`mul_shift` expands with shift on the last factor. Likewise `shiftArr`
and `shiftCut`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob Cut OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (v : W.Place) (t : ℝ) {A B : W.C.Ob}

@[wt] theorem Bundle.shift (a : W.Bundle A) : W.Bundle (v.shift t A) :=
  (v.bundle_shift t).mpr a

namespace Place

attribute [wt] bundle_line isLine

@[simp] theorem r_line : W.r (v.line t) = 1 :=
  (v.isLine t).r

@[simp] theorem r_shift (A) : W.r (v.shift t A) = W.r A :=
  (v.isLine t).r_mul _

@[simp] theorem tor_shift : W.Tor (v.shift t A) ↔ W.Tor A :=
  (v.isLine t).tor_mul

theorem d_shift (A) :
    W.d (v.shift t A) = W.d A + v.weight * t * W.r A := by
  rw [shift, (v.isLine t).d_mul, v.d_line]

theorem charge_shiftCut {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) =
      W.charge U + v.weight * t * len (W.η.cut U) := by
  rw [shiftCut, (v.isLine t).charge_full_mul u, v.d_line]

end Place

namespace Tor

@[wt] theorem shift (a : W.Tor A) : W.Tor (v.shift t A) :=
  (v.tor_shift t).mpr a

theorem d_shift (a : W.Tor A) : W.d (v.shift t A) = W.d A := by
  rw [v.d_shift, a.r_eq, mul_zero, add_zero]

theorem charge_shiftCut (a : W.Tor A) {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) = W.charge U := by
  rw [v.charge_shiftCut t u, a.cut u]
  simp

end Tor

variable [W.Strict] {g : W.G.Arr}

theorem Integral.shift (h : W.Integral A B g) :
    W.Integral (v.shift t A) (v.shift t B) g :=
  (v.isLine t).integral h

theorem Isom.shift (h : W.Isom A B g) :
    W.Isom (v.shift t A) (v.shift t B) g :=
  (v.isLine t).isom h

theorem Below.shift (h : W.Below A B) :
    W.Below (v.shift t A) (v.shift t B) :=
  (v.isLine t).below h

namespace Place

theorem integral_shift :
    W.Integral (v.shift t A) (v.shift t B) g ↔ W.Integral A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem isom_shift :
    W.Isom (v.shift t A) (v.shift t B) g ↔ W.Isom A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem below_shift :
    W.Below (v.shift t A) (v.shift t B) ↔ W.Below A B :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[simp, wt] theorem eta_shift (A) :
    W.η.ob (v.shift t A) = W.η.ob A :=
  (v.isLine t).eta_ob _

@[simp] theorem eta_shiftArr (f) :
    W.η.arr (v.shiftArr t f) = W.η.arr f :=
  (v.isLine t).eta_arr _

@[simp] theorem eta_shiftCut (U) :
    W.η.cut (v.shiftCut t U) = W.η.cut U :=
  (v.isLine t).eta_cut _

theorem lift_shift (A B g) :
    W.lift (v.shift t A) (v.shift t B) g = v.shiftArr t (W.lift A B g) := by
  by_cases h : W.Integral A B g
  · exact (v.isLine t).lift_mul h
  rw [lift, dite_eq_right (mt (v.integral_shift t).mp h), lift, dite_eq_right h, shiftArr_zero_arr]

theorem incl_shift (A B) :
    W.incl (v.shift t A) (v.shift t B) = v.shiftArr t (W.incl A B) := by
  rw [incl, incl, eta_shift, lift_shift]

theorem roof_shift (A) :
    W.roof (v.shift t A) = v.shiftArr t (W.roof A) :=
  (v.isLine t).roof_mul A

theorem central_line : (v.line t).Central :=
  (v.isLine t).central

theorem shift_eq_right (X) : v.shift t X = X * (v.line t) :=
  (v.central_line t).mul_comm X

theorem mul_shift (X Y : W.C.Ob) :
    v.shift t (X * Y) = X * v.shift t Y := by
  rw [shift_eq_right, shift_eq_right, mul_assoc]

theorem shiftArr_eq_right (X) : v.shiftArr t X = X * (v.line t).id :=
  (v.central_line t).id_comm X

theorem mul_shiftArr (X Y : W.C.Arr) :
    v.shiftArr t (X * Y) = X * v.shiftArr t Y := by
  rw [shiftArr_eq_right, shiftArr_eq_right, mul_assoc]

theorem shiftCut_eq_right (X) : v.shiftCut t X = X * (v.line t).full :=
  (v.central_line t).full_comm X

theorem mul_shiftCut (X Y : W.C.Cut) :
    v.shiftCut t (X * Y) = X * v.shiftCut t Y := by
  rw [shiftCut_eq_right, shiftCut_eq_right, mul_assoc]

theorem shift_comm (w : W.Place) (s) (X) :
    v.shift t (w.shift s X) = w.shift s (v.shift t X) := by
  rw [w.shift_eq_right, shift_mul, w.shift_eq_right]

theorem shift_mul_shift (s) (X Y : W.C.Ob) :
    v.shift t X * v.shift s Y = v.shift (t+s) (X * Y) := by
  rw [← shift_mul, ← mul_shift, ← shift_add]

theorem shiftArr_comm (w : W.Place) (s) (X) :
    v.shiftArr t (w.shiftArr s X) = w.shiftArr s (v.shiftArr t X) := by
  rw [w.shiftArr_eq_right, shiftArr_mul, w.shiftArr_eq_right]

theorem shiftArr_mul_shiftArr (s) (X Y : W.C.Arr) :
    v.shiftArr t X * v.shiftArr s Y = v.shiftArr (t+s) (X * Y) := by
  rw [← shiftArr_mul, ← mul_shiftArr, ← shiftArr_add]

theorem shiftCut_comm (w : W.Place) (s) (X) :
    v.shiftCut t (w.shiftCut s X) = w.shiftCut s (v.shiftCut t X) := by
  rw [w.shiftCut_eq_right, shiftCut_mul, w.shiftCut_eq_right]

theorem shiftCut_mul_shiftCut (s) (X Y : W.C.Cut) :
    v.shiftCut t X * v.shiftCut s Y = v.shiftCut (t+s) (X * Y) := by
  rw [← shiftCut_mul, ← mul_shiftCut, ← shiftCut_add]

theorem swap_shift_left (X Y) :
    (v.shift t X).swap Y = v.shiftArr t (X.swap Y) :=
  (v.central_line t).swap_mul_left ..

theorem swap_shift_right (X Y : W.C.Ob) :
    X.swap (v.shift t Y) = v.shiftArr t (X.swap Y) :=
  (v.central_line t).swap_mul_right ..

theorem apart_shift_left : (v.shift t A).Apart B ↔ A.Apart B := by
  rw [Apart, swap_shift_left, ← shift_mul, ← shiftArr_id, shiftArr_inj]
  rfl

theorem apart_shift_right : A.Apart (v.shift t B) ↔ A.Apart B := by
  rw [apart_comm, apart_shift_left, apart_comm]

end Place

end OAI.NumberTheory.BSD.RADCOM.Coh
