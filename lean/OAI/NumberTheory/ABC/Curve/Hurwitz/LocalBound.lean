module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.TraceBounds
import OAI.NumberTheory.ABC.Curve.Hurwitz.Semisimplicity
import OAI.NumberTheory.ABC.Curve.Hurwitz.FiniteCokernel
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Local trace count
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

public theorem fiber_defect_bound : FiberDefectBound := by
  intro k A _ _ _ _ _ _ _ _ _ _ N h hN
  classical
  have := finite_coker k A
  let m := (LinearMap.charpoly (T k A)).roots
  have hd (a : k) : (fiber A a).ncard + m.count a = N := by
    rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, gen_eq h]
    exact (single_mode A a).2.trans hN
  have hc : m.card = finrank k (Coker k A) :=
    IsAlgClosed.card_roots_eq_natDegree.trans (LinearMap.charpoly_natDegree _)
  refine ⟨⟨fun a => (single_mode A a).1, fun a => Nat.le.intro (hd a), ?_⟩,
    inferInstance, m.toFinset, ?_⟩
  · exact m.toFinset.eventually_cofinite_notMem.mono fun a ha => by
      simpa [Multiset.count_eq_zero.mpr (show a ∉ m by simpa using ha)] using hd a
  · rw [← hc, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_le_sum fun a _ => Nat.le_sub_of_add_le' (hd a).le

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
