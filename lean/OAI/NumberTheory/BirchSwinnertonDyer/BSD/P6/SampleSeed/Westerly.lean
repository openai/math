module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Clean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SampleIVWind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Thaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

/-!
# Local vanishing for positive samples
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common Common.Hodge P4

variable (Y : SampleSeed) (n : ℕ)

lemma drWeights (h : 0 < n) : (Y.obj n).DRWeights 1 (n + 1) :=
  Y.positive_weights n (Y.major_succ h)

lemma mk_bijective (h : 0 < n) (p : Nat.Primes) :
    Function.Bijective (Tangent.mk (base p) ((Y.obj n).localRep p).V) := by
  exact (Coeff.drWeights_iff_hodge.mp (Y.drWeights n h) p).2.mk_bijective (by decide)

lemma flow (h : 0 < n) : (Y.obj n).Flow := by
  refine ⟨Y.fixed n h, Y.h0 n h, fun p => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨S,hS⟩ := Y.exists_supports
    obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset (insert p S)
    obtain ⟨hne,hq⟩ := not_or.mp (mt Finset.mem_insert.mpr hq)
    refine Coeff.skeletal_of_local q (Y.dual_of_surj n (localFrob ℚ_[q])⁻¹ ?_)
    refine ((Module.End.isUnit_iff _).mp ?_).surjective
    rw [LinearMap.isUnit_iff_isUnit_det, hS.det hq (Ne.symm hne), isUnit_iff_ne_zero]
    exact_mod_cast (Y.δ_pos n q).ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
