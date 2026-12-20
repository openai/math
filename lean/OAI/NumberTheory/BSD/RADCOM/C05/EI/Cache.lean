module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Q

/-!
Further cached-instance shortcuts for Euler space. Open
`scoped OAI.NumberTheory.BSD.RADCOM.Energy.Euler.Cache` to activate if you have many
algebraic manipulations with Euler forms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy.Euler.Cache

variable {B : Blocks} {v : Dims B}

abbrev fastZero : Zero (Euler v) := inferInstance
abbrev fastAdd : Add (Euler v) := inferInstance
abbrev fastSub : Sub (Euler v) := inferInstance
abbrev fastNeg : Neg (Euler v) := inferInstance
abbrev fastSMul : SMul ℝ (Euler v) := inferInstance
abbrev fastAddMonoid : AddMonoid (Euler v) := inferInstance
abbrev fastAddGroup : AddGroup (Euler v) := inferInstance
abbrev fastAddCommGroup : AddCommGroup (Euler v) := inferInstance
abbrev fastPseudoMetricSpace : PseudoMetricSpace (Euler v) := inferInstance
abbrev fastUniformSpace : UniformSpace (Euler v) := inferInstance
abbrev fastPseudoEMetricSpace : PseudoEMetricSpace (Euler v) := inferInstance
abbrev fastAddZeroClass : AddZeroClass (Euler v) := inferInstance

attribute [scoped instance 1100]
  fastZero fastAdd fastSub fastNeg fastSMul fastAddMonoid
  fastAddGroup fastAddCommGroup fastPseudoMetricSpace
  fastUniformSpace fastPseudoEMetricSpace fastAddZeroClass

end OAI.NumberTheory.BSD.RADCOM.Energy.Euler.Cache
