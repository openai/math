module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree

/-!
# Capacity shift for darkening
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {u : R.UnitForm}

theorem Form.chi_eclipse {X : R.C} [IsBundle X] (hu : u ≤ 0) (w : ℝ) (S : Sb X) :
    R.chi w (u.eclipse S).obj = R.chi (w + u.deg) S.obj := by
  rw [chi, deg_eclipse hu, rk_eclipse hu, chi]
  ring

namespace Bundle

variable (A : R.Bundle)

theorem chi_dark (hu : u ≤ 0) (w : ℝ) :
    R.chi w (A.dark u).obj = R.chi (w + u.deg) A.obj := by
  rw [chi, deg_dark _ hu, rk_dark _ hu, chi]
  ring

theorem capacity_dark [R.Coherent] (hu : u ≤ 0) (w : ℝ) :
    R.capacity w (A.dark u).obj = R.capacity (w + u.deg) A.obj := by
  apply le_antisymm
  · refine R.capacity_obj_le fun S hs ↦ ?_
    have hr : A.Rational (A.fiber S) := ⟨S,rfl⟩
    let T := A.sat (A.fiber S)
    have ht : S ≤ u.eclipse T := by
      rw [A.eclipse_sat hu T hr.isSat.2]
      exact le_inf hs (hr.le_sat_iff.mpr le_rfl)
    have ht' : R.rk S.obj = R.rk (u.eclipse T).obj := by
      rw [Form.rk_eclipse hu, ← A.rank_fiber, ← A.rank_fiber T]
      simp only [T, hr.fiber_sat]
    apply le_trans _ (R.sb_le_capacity _ T)
    rw [← Form.chi_eclipse hu, chi, chi, ht']
    gcongr
    exact R.deg_le_of_le ht ht'
  · refine R.capacity_le fun S ↦ ?_
    rw [← Form.chi_eclipse hu]
    apply R.chi_le_capacity_obj
    rw [← A.eclipse_top hu]
    exact u.eclipse_monotone le_top

end Bundle

theorem Form.capacity_eclipse [R.Coherent] {X : R.C} [IsBundle X]
    (hu : u ≤ 0) (w : ℝ) (S : Sb X) :
    R.capacity w (u.eclipse S).obj = R.capacity (w + u.deg) S.obj := by
  let A := Bundle.of S.obj
  have he : u.eclipse S = S.incl.push (A.dark u) := by
    rw [← A.eclipse_top hu, ← u.eclipse_push, Mor.push_top, Sb.range_incl]
  rw [he, R.capacity_push_of_monic w S.incl_monic]
  exact A.capacity_dark hu w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
