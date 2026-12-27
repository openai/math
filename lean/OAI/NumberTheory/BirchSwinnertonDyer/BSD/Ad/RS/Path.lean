module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-! Cofinite subsets of ℂ. -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric

variable (U : Set ℂ) [Fact Uᶜ.Finite]

lemma lineOpen : IsOpen U := isClosed_compl_iff.mp (Fact.out (p:=Uᶜ.Finite)).isClosed

instance linePath : PathConnectedSpace U := by
  have hf : Uᶜ.Finite := Fact.out
  rw [← isPathConnected_iff_pathConnectedSpace]
  simpa using hf.countable.isPathConnected_compl_of_one_lt_rank (by norm_num [Complex.rank_real_complex])

instance : LocallyPathConnectedSpace U := (lineOpen U).locallyPathConnectedSpace

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
