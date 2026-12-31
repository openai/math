module
public import OAI.NumberTheory.Langlands.RibbonAPI
import OAI.CategoryTheory.Langlands.RibbonGr.GrRibbon
import OAI.NumberTheory.Langlands.Ribbon.Push
import OAI.CategoryTheory.Langlands.RibbonGr.GradeTrim
import OAI.CategoryTheory.Langlands.RibbonGr.GradeFull

/-!
# Returning the ribbons

As the graded extension already fits in the EC size bound, return the
whole extension. No parameters need to be fixed here.
-/

namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open ArithmeticIntersections Arith

public theorem prove : Ribbon.API where
  exists_ribbon {R Λ} h := by
    let := h.full
    let := h.trimmed
    let := full R
    obtain ⟨r⟩ := h.returns (emb R) (emb_strong _) inferInstance (size h.size h.large)
    obtain ⟨j,_⟩ := r.l.eventually_mem_set.mpr Filter.univ_mem |>.exists
    exact ⟨_, (valid R).push j.strong⟩
