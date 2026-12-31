module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lat

/-!
# A sector detector
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith
open scoped Ac

variable {R : Arith} {u v : R.Place} (h : v.Under u)

/-- At v, scalar jump. -/
def bell (A : R.Bundle) : u.Lat A :=
  ⟨A.form.shift v 1, 0,1, by
    simpa using Form.shift_mono v (le_refl A.form) zero_le_one,
    Form.vadd_mono (h 1 zero_le_one) le_rfl⟩

lemma lat_bell {T : Arith} (m : Map R T)
    (k : (m.place v).Under (m.place u)) (A : R.Bundle) :
    m.lat rfl (bell h A) = bell k (m.bundle A) := by
  apply Place.Lat.ext
  change m.form (A.form.shift v 1) = (m.bundle A).form.shift (m.place v) 1
  rw [m.form_shift rfl,AddMap.form_bundle]

lemma bell_edge (A : R.Bundle) :
    (0 : u.Lat A).Edge (bell h A) (v.reduce 0 1 A.obj) := by
  have e := Place.Lat.Edge.scalar v 0 1 A
  rw [min_eq_left zero_le_one,Place.Lat.Edge,v.form_scalarLat,Form.shift_zero] at e
  exact e

variable [LMS.RevalueAPI.{0}]

lemma bell_rank (A : Row R.B) (e : u.Eval) :
    rk (e.pt (bell h A.bdl)) = e.len (v.window 0 1) := by
  have eqn := e.value_sub (bell_edge h A.bdl)
  rw [Place.reduce_obj,e.len_tensor A.bdl (h.isLocal (v.isLocal_window ..)),
    Place.Eval.value_zero,sub_zero] at eqn
  rw [e.rank_pt,eqn]
  exact mul_div_cancel_left₀ _ A.dim_ne_zero


lemma bell_picks (A : Row R.B) (e : u.Eval) :
    0 < dist 0 (e.pt (bell h A.bdl)) ↔ e.Picks v := by
  rw [Place.Eval.Picks, ←bell_rank h A e, dist_pos]
  have hz := e.pt_mono (bell_edge h A.bdl).le
  rw [e.pt_zero] at hz
  rcases hz.eq_or_lt with hx|hx
  · simp [← hx]
  · exact iff_of_true hx.ne (by simpa using rk_strictMono hx)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
