module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath

/-!
# Gluing Cauchy solutions

One equation (including source) on two adjacent closed time intervals.
Given solutions meeting on displacement & velocity, glue in the class `QSol`.
Indeed the Cauchy pairs glue, acceleration agrees too as it's determined
by the Cauchy pair; use the pair formulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open Filter Set
open scoped Topology

variable {n : ℕ}

public theorem YPath.union_of_closed
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → YData E} {I J : Set ℝ}
    (hI : YPath n I y) (hJ : YPath n J y)
    (cI : IsClosed I) (cJ : IsClosed J) : YPath n (I ∪ J) y := by
  apply (YPath.of_field (hI.field.union_of_isClosed hJ.field cI cJ)).congr
  rintro t (h | h)
  · exact (hI.has t h).val_bundle.symm
  · exact (hJ.has t h).val_bundle.symm

variable {ι : Type} [Fintype ι] {a b c : ℝ} {Q : QEq ι}
  {f u v : X 4 → ι → ℝ} {y : ℝ → YData (ι → ℝ)}

-- Convenient to use the pair equation for all t: outside the interval
-- it's vacuous (within-derivatives along the interval).

theorem QSol.pairAll (hu : QSol n (Icc a b) Q f u)
    (he : EqOn y (ydata u) (Icc a b)) (t x) :
    Q.pairEq f y (Icc a b) t x := by
  by_cases ht : t ∈ Icc a b
  · unfold QSym.pairEq
    rw [he ht]
    exact ⟨(hu.pairEq ht x).1.congr_of_mem (fun _ h => by rw [he h]) ht,
      (hu.pairEq ht x).2.congr_of_mem (fun _ h => by rw [he h]) ht⟩
  · have hb : 𝓝[Icc a b] t = ⊥ := by
      rw [← notMem_closure_iff_nhdsWithin_eq_bot, isClosed_Icc.closure_eq]
      exact ht
    constructor <;> rw [hasDerivWithinAt_iff_isLittleO, hb] <;> simp

theorem QSol.accCont (hu : QSol n (Icc a b) Q f u)
    (he : EqOn y (ydata u) (Icc a b)) :
    ContinuousOn (fun z : X 4 => Q.spatial (z 0) (y (z 0)) z.tail + f z)
      (slab (Icc a b)) := by
  have hc : ContinuousOn (pds [0, 0] u) (slab (Icc a b)) :=
    fun z hz => ((hu.smooth z hz).pds _ (l := 0) (by simp)).continuousAt.continuousWithinAt
  refine hc.congr fun z hz => ?_
  rw [he hz, Q.spatial_ydata, X.cons_tail, hu.eqn z hz]
  simpa using hu.smooth z hz

/-- Glue two adjacent solutions meeting on the Cauchy pair. -/
public theorem QSol.glue (hu : QSol n (Icc a b) Q f u)
    (hv : QSol n (Icc b c) Q f v)
    (hn : 4 ≤ n) (hab : a ≤ b) (hbc : b ≤ c) (he : ydata u b = ydata v b) :
    ∃ w, QSol n (Icc a c) Q f w ∧ EqOn (ydata w) (ydata u) (Icc a b) ∧
      EqOn (ydata w) (ydata v) (Icc b c) := by
  obtain rfl | hab' := hab.eq_or_lt
  · exact ⟨v, hv, by simpa using he.symm, fun _ _ => rfl⟩
  let z t := if t ≤ b then ydata u t else ydata v t
  have zu : EqOn z (ydata u) (Icc a b) := fun _ ht => ite_eq_left ht.2
  have zv : EqOn z (ydata v) (Icc b c) := by
    intro t ht
    obtain rfl | ht' := ht.1.eq_or_lt
    · simpa [z] using he
    · exact ite_eq_right ht'.not_ge
  have I := Icc_union_Icc_eq_Icc hab hbc
  suffices ∃ w, QSol n (Icc a c) Q f w ∧ EqOn (ydata w) z (Icc a c) by
    obtain ⟨w, hw, hz⟩ := this
    rw [← I] at hz
    exact ⟨w, hw, (hz.mono subset_union_left).trans zu, (hz.mono subset_union_right).trans zv⟩
  apply exists_qSol_of_pairEq (hab'.trans_le hbc) hn
  · rw [← I]
    exact (hu.path.congr zu).union_of_closed (hv.path.congr zv) isClosed_Icc isClosed_Icc
  · intro t _ x
    rw [← I]
    obtain ⟨ul, ur⟩ := hu.pairAll zu t x
    obtain ⟨vl, vr⟩ := hv.pairAll zv t x
    exact ⟨ul.union vl, ur.union vr⟩
  · rw [← I]
    have hc (a b) : IsClosed (slab (Icc a b)) :=
      isClosed_Icc.preimage (continuous_apply _)
    exact (hu.accCont zu).union_of_isClosed (hv.accCont zv) (hc ..) (hc ..)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
