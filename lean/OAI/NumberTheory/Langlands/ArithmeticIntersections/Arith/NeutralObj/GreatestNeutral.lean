module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ClearRank

/-!
# Closed ideals of neutral cuts
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {R : Arith} [R.Coherent]

/-- Directed families of neutral cuts have neutral upper bounds
approached arbitrarily closely in rank. (We need no supremum
property in the whole coherent lattice.) -/
theorem NeutralObj.upper {X : R.C} (hx : NeutralObj X)
    (S : Set (Sb X)) (hne : S.Nonempty) (hd : DirectedOn (· ≤ ·) S)
    (hn : ∀ U ∈ S, NeutralObj U.obj) :
    ∃ W : Sb X, NeutralObj W.obj ∧ W ∈ upperBounds S ∧
      ∀ ε > (0 : ℝ), ∃ U ∈ S, R.rk W.obj - R.rk U.obj < ε := by
  have := hx.isBundle
  let A := Bundle.of X
  have ha : A.Neutral := Bundle.neutral_iff.mpr hx
  have : Nonempty S := hne.to_subtype
  have : IsDirectedOrder S := hd.isDirectedOrder
  let f (U : S) : A.Cut := A.fiber U.val
  let Z := ⨆ U, f U
  have := RankMetric.supConvergenceClass A.Cut
  have ht : Tendsto f atTop (𝓝 Z) :=
    tendsto_atTop_iSup fun _ _ h ↦ A.monotone_fiber h
  have hz : A.Clear Z :=
    ha.isRankSub_clear.isClosed.mem_of_tendsto ht (.of_forall fun U ↦
      ha.clear_of_neutral (hn U U.property) rfl)
  refine ⟨A.sat Z, hz.sat_neutral ha, fun U hU ↦
    hz.asRat.le_sat_iff.mpr (le_iSup f ⟨U,hU⟩), fun ε hε ↦ ?_⟩
  obtain ⟨U,hU⟩ := (((continuous_rk.tendsto Z).comp ht).eventually
    (lt_mem_nhds (sub_lt_self (rk Z) hε))).exists
  refine ⟨U, U.property, ?_⟩
  rw [hz.asRat.rk_at_sat, sub_lt_comm, ← A.rank_fiber]
  exact hU

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
