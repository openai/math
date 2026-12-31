module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.UltraStable
import OAI.NumberTheory.Langlands.BUP.Setup.UltraComplete
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Proof of the bounded ultraproduct theorem
-/

public section

namespace OAI.NumberTheory.Langlands.BUP

open DG

theorem law [RoofLaw] : Law where
  priced {I U C _ _ K s} m := by
    have := m.pre_isStable
    have v := K.pre.quotient_verdier _ m.kernel_thick
    refine K.valid_of_existence v (fun _ => ⟨s,m⟩) (fun t n => ?_)
    have h : Setup (D := (K.pre.quot K.kernel).triCat) (K := K) t (K.pre.quotient K.kernel).h :=
      ⟨n, v.toFractions, (K.pre.quotient K.kernel).exact⟩
    exact ⟨h.price, h.complete, h.charge, h.mass, h.r⟩
  large U C _ P := by
    let K := large U C P
    have : Stable K.pre := large_pre_isStable ..
    exact K.valid_of_existence (K.pre.quotient_verdier _ (large_kernel_thick ..))
      (fun h => False.elim h) (fun _ h => False.elim h.priced)

end OAI.NumberTheory.Langlands.BUP
