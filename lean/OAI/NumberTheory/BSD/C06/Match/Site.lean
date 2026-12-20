module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure

/-!
# Systems and extensions for splitting and descent

Here a system has minimal enrichment data, not even any chosen places.
For applications, the rest of the arithmetic enrichment can be transferred
along strong maps, so the extension results can be used even in a more
enriched setting. We do not impose torsion completeness; in final output
we can additionally ensure this.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.AC

structure Site where
  A : AC
  [tensor : A.Tensor]
  [dense : A.Dense]
  [tilted : A.Tilted]
  [trimmed : A.Trimmed]
  [ntensor : A.Ntensor]
  [scalable : A.Scalable]
  shifts (s : ℝ) : ∃ B : A.Bundle, B.rank = 1 ∧ B.Semistable s

namespace Site

attribute [instance] tensor dense tilted trimmed ntensor scalable

/-- Extension of systems. -/
structure Ext (S : Site) where
  T : Site
  F : Strong S.A T.A

end Site

end OAI.NumberTheory.BSD.AC
