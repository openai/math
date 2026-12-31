module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# Predicate comparing Euler data across an extension
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.EulerData

open _root_.NumberField Filter
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]


/-- Induction compatibility for Euler data over an extension.
D over the smaller field should correspond to inducing E. -/
structure IsInduction (D : EulerData K) (f : K →+* L) (E : EulerData L) : Prop where
  finite (v : FinPlace K) :
    D.localFinite v = ∏ w ∈ v.over f, E.localFinite w
  infinite (v : InfinitePlace K) :
    D.arch v = ∑ w : InfinitePlace L with w.comap f = v, E.arch w
  conductor : D.conductor = E.conductor

end OAI.NumberTheory.Langlands.EulerData
