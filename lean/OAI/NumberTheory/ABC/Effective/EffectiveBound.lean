module

public import OAI.NumberTheory.ABC.Effective.Statement
import OAI.NumberTheory.ABC.Effective.Search
import OAI.NumberTheory.ABC.Effective.PrimitiveRecursion
import OAI.NumberTheory.ABC.Effective.OptimalMultiplier

/-!
# Effective abc from the logarithmic radical bound
-/

namespace OAI.NumberTheory.ABC.Effective

/-- The large-height inequality implies Theorem A, including the optimal multiplier. -/
public theorem effective_abc_of_log_radical_bound (hB : LogRadicalBound) : EffectiveBound where
  bound _ hδ a b c ha hb hadd hcop :=
    cutoff_mem_multipliers hB hδ a b c ⟨ha, hb, hadd, hcop⟩
  strict _ hδ _ _ _ ht := ratio_lt_seed_of_cutoff_le hB hδ ht
  optimal δ hδ :=
    ⟨finite_cut δ, optimum_pos δ, isLeast_optimum hB hδ, isGreatest_optimum δ⟩
  inputs := rat_pos_num_den
  threshold_eq _ _ := threshold_eq
  comparison p _ _ hq t u _ _ := compareLE_iff p hq t u
  enumeration _ _ hp hq := ⟨winners_ne_nil hp hq, fun _ => mem_winners_global hB hp hq⟩
  value _ _ := maximumPower_spec
  effective :=
    ⟨primrec_threshold, primrec_winners, primrec_maximumPower, primrec_dyadic⟩

end OAI.NumberTheory.ABC.Effective
