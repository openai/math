module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape

/-!
# Elementary properties of a shape
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : Shape E) (n : V 3)

lemma cdQ : ContDiff ℝ ∞ s.Q := contDiff_const.sub s.cdP

lemma Q_apply (u : E) : s.Q n u = u - s.P n u := rfl

lemma P_add_Q (u : E) : s.P n u + s.Q n u = u := add_sub_cancel ..

lemma P_split (L : End E) (u : E) : s.P n (L u) =
    s.P n (L (s.P n u)) + s.P n (L (s.Q n u)) := by
  rw [← map_add, ← map_add, P_add_Q]

lemma sym_id : s.Sym (ContinuousLinearMap.id ℝ E) := fun _ _ => rfl

lemma sym_zero : s.Sym 0 := fun u v => by simp

variable {s n}

namespace Sym

variable {L M : End E}

lemma add (hL : s.Sym L) (hM : s.Sym M) : s.Sym (L + M) :=
  fun u v => by simp [hL u v, hM u v]

lemma sub (hL : s.Sym L) (hM : s.Sym M) : s.Sym (L - M) :=
  fun u v => by simp [hL u v, hM u v]

lemma smul (hL : s.Sym L) (r : ℝ) : s.Sym (r • L) :=
  fun u v => by simp [hL u v]

end Sym

namespace At

variable (h : s.At n) (u v : E)
include h

lemma sym_main (r : ℝ) (i : Option Axis) : s.Sym (s.main n r i) :=
  match i with
  | some .time => h.symT
  | some .radial => (h.symP.smul _).sub (h.symA.smul _)
  | some (.ang i) => h.symB i
  | none => h.symP.smul _

lemma PQ : s.P n (s.Q n u) = 0 := by rw [Q_apply, map_sub, h.PP, sub_self]

lemma AQ : s.A n (s.Q n u) = s.A n u := by rw [Q_apply, map_sub, h.AP, sub_zero]

lemma g_split : s.g u v = s.g u (s.P n v) + s.g (s.Q n u) v := by
  rw [← h.symP u v, ← add_apply, ← map_add, P_add_Q]

lemma g_P : s.g u (s.P n v) = s.g (s.P n u) (s.T n (s.P n v)) := by
  rw [h.TP, h.symP, h.PP]

lemma g_A : s.g u (s.A n v) = s.g (s.Q n u) (s.A n (s.Q n v)) := by
  rw [h.AQ, ← h.symA u v, ← h.symA (s.Q n u) v, h.AQ]

lemma g_T : s.g u (s.T n v) = s.g u (s.P n v) + s.g (s.Q n u) (s.T n (s.Q n v)) := by
  have hz : s.g (s.P n u) (s.T n (s.Q n v)) = 0 := by
    rw [← h.symT, h.TP, h.symP, h.PQ, map_zero]
  have hproj : s.g (s.Q n u) (s.T n (s.Q n v)) = s.g u (s.T n (s.Q n v)) := by
    rw [Q_apply, map_sub, sub_apply, hz, sub_zero]
  rw [hproj, ← map_add, ← h.TP v, ← map_add, P_add_Q]

lemma nonnegT : 0 ≤ s.g u (s.T n u) := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (h.posT u hu).le

lemma nonnegP : 0 ≤ s.g u (s.P n u) := by rw [h.g_P]; exact h.nonnegT _

lemma nonnegA : 0 ≤ s.g u (s.A n u) := by
  rw [h.g_A]
  by_cases hQ : s.Q n u = 0
  · simp [hQ]
  · exact (h.posA _ hQ (h.PQ u)).le

lemma posAP (hu : u ≠ 0) : 0 < s.g u (s.A n u) + s.g u (s.P n u) := by
  by_cases hp : s.P n u = 0
  · exact add_pos_of_pos_of_nonneg (h.posA u hu hp) (h.nonnegP u)
  · rw [h.g_P]
    exact add_pos_of_nonneg_of_pos (h.nonnegA u) (h.posT _ hp)

end At

lemma Good.skew_op (hs : s.Good) (a : Axis) (u v : E) :
    s.g (s.spin.op a u) v = -s.g u (s.spin.op a v) := by
  cases a with
  | time | radial => simp
  | ang i => exact hs.skew i u v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape
