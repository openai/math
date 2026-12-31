module

public import OAI.NumberTheory.Langlands.ED.Mirror
public import OAI.NumberTheory.Langlands.ED.Model.Cast
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.ED.MirrorModel
import OAI.NumberTheory.Langlands.AG.SectionClosure

/-! # MirrorLaw instance -/

public section

namespace OAI.NumberTheory.Langlands.ED.Standard

scoped instance : MirrorLaw := by
  have := AG.sectionCartierAPI K0
  exact Model.mirrorLaw

lemma cast_mirrors {k : Type} [Field k] (α β : K0 →+* k) :
    Mirrors (α := α) (β := β) (Model.castIso α β) := by
  have := AG.sectionCartierAPI K0
  exact Model.cast_mirrors α β

end OAI.NumberTheory.Langlands.ED.Standard
