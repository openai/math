module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Bounding χ by capacity after paying a debt
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) [R.Coherent] {X Y : R.C}

theorem chi_le_push (ν : ℝ) (f : Mor X Y) (V : Sb X) :
    R.chi ν V.obj ≤ R.chi ν (f.push V).obj + R.capacity ν f.ker.obj := by
  rw [R.chi_push, sub_add, le_sub_self_iff, sub_nonpos]
  exact R.chi_le_capacity_obj ν inf_le_right

theorem capacity_pull_le (ν : ℝ) (f : Mor X Y) (L : Sb Y) :
    R.capacity ν (f.pull L).obj ≤ R.capacity ν L.obj + R.capacity ν f.ker.obj :=
  R.capacity_obj_le fun V h ↦ (R.chi_le_push ν f V).trans
    (add_le_add (R.chi_le_capacity_obj ν (Mor.push_le_iff .. |>.mpr h)) le_rfl)

variable {R} {ν c : ℝ} {U L : Sb X}

theorem Owes.le_capacity (h : R.Owes ν U L c) : R.chi ν U.obj ≤ R.capacity ν L.obj + c := by
  obtain ⟨V, _, h, hc⟩ := h
  exact (sub_le_iff_le_add'.mp hc).trans (add_le_add (R.chi_le_capacity_obj ν h) le_rfl)

theorem Owes.bound {f : Mor X Y} {L : Sb Y} (h : R.Owes ν U (f.pull L) c)
    (hk : R.capacity ν f.ker.obj = 0) :
    R.chi ν U.obj ≤ R.capacity ν L.obj + c := by
  have hp := R.capacity_pull_le ν f L
  rw [hk, add_zero] at hp
  exact h.le_capacity.trans (add_le_add hp le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
