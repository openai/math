module

public import OAI.NumberTheory.Langlands.BZ.WhInduction
import OAI.NumberTheory.Langlands.BZ.WhCalc.WhTriple

/-!
# Closure for WhInduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem whInduction : AllWhInduction :=
  fun _ _ => {
    open_section h _ _ := WhCalc.exists_section h
    compact_onOpen := WhCalc.compact _ _
    wh_ext_onOpen := WhCalc.wh_ext _
    inducedWh_integral := fun hψ m _ h => WhCalc.integral_wh h _ hψ m
    inducedWh_cutoff := fun hψ m _ h => WhCalc.hasCutoff h _ hψ m
    inducedWh_ne_zero := fun hψ m _ _ => WhCalc.induced_ne_zero m hψ
    inducedWh_isLowerAssoc := fun hψ m _ _ _ _ _ _ hf L M N v =>
      congrArg (fun W => W.val v) (WhCalc.assoc hf hψ m L M N)
  }

end OAI.NumberTheory.Langlands.BZ
