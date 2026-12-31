module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Space

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed

set_option maxSynthPendingDepth 3

/-- Typeclass cache for large finite-dimensional real spaces. -/
class FastBox (E : Type) where
  [ng : NormedAddCommGroup E]
  [ns : NormedSpace ℝ E]
  [fd : FiniteDimensional ℝ E]

namespace FastBox

attribute [implicit_reducible] ng ns

-- Leaf boxes
instance : FastBox ℝ := {}
instance : FastBox ℂ := {}
instance (ι : Type) [Fintype ι] : FastBox (EuclideanSpace ℝ ι) := {}
instance (ι : Type) [Fintype ι] : FastBox (EuclideanSpace ℂ ι) := {}

section

variable (E : Type) [b : FastBox E]

scoped instance (priority := 1001) : NormedAddCommGroup E := b.ng
scoped instance (priority := 1001) : SeminormedAddCommGroup E := b.ng.toSeminormedAddCommGroup
scoped instance (priority := 1001) : AddCommGroup E := b.ng.toAddCommGroup
scoped instance (priority := 1001) : AddCommMonoid E := b.ng.toAddCommMonoid
scoped instance (priority := 1001) : AddMonoid E := b.ng.toAddMonoid
scoped instance (priority := 1001) : AddGroup E := b.ng.toAddGroup
scoped instance (priority := 1001) : Add E := b.ng.toAdd
scoped instance (priority := 1001) : Zero E := b.ng.toZero
scoped instance (priority := 1001) : Neg E := b.ng.toNeg
scoped instance (priority := 1001) : Sub E := b.ng.toSub

scoped instance (priority := 1001) : Norm E := b.ng.toNorm
scoped instance (priority := 1001) : MetricSpace E := b.ng.toMetricSpace
scoped instance (priority := 1001) : PseudoMetricSpace E := b.ng.toPseudoMetricSpace
scoped instance (priority := 1001) : UniformSpace E := b.ng.toUniformSpace
scoped instance (priority := 1001) : TopologicalSpace E := b.ng.toUniformSpace.toTopologicalSpace
scoped instance (priority := 1001) : Dist E := b.ng.toDist

scoped instance (priority := 1001) : NormedSpace ℝ E := b.ns
scoped instance (priority := 1001) : Module ℝ E := b.ns.toModule
scoped instance (priority := 1001) : SMul ℝ E := b.ns.toSMul

scoped instance (priority := 1001) : FiniteDimensional ℝ E := b.fd

include b
scoped instance (priority := 1001) : ContinuousAdd E := inferInstance
scoped instance (priority := 1001) : ContinuousSub E := inferInstance
scoped instance (priority := 1001) : ContinuousNeg E := inferInstance
scoped instance (priority := 1001) : ContinuousSMul ℝ E := inferInstance
scoped instance (priority := 1001) : ContinuousConstSMul ℝ E := inferInstance
scoped instance (priority := 1001) : IsTopologicalAddGroup E := inferInstance
scoped instance (priority := 1001) : IsUniformAddGroup E := inferInstance
scoped instance (priority := 1001) : IsBoundedSMul ℝ E := inferInstance
scoped instance (priority := 1001) : NormSMulClass ℝ E := inferInstance
scoped instance (priority := 1001) : Module.Free ℝ E := inferInstance
scoped instance (priority := 1001) : IsNoetherian ℝ E := inferInstance
scoped instance (priority := 1001) : T2Space E := inferInstance
scoped instance (priority := 1001) : ProperSpace E := inferInstance
scoped instance (priority := 1001) : CompleteSpace E := inferInstance
scoped instance (priority := 1001) : SecondCountableTopology E := inferInstance

end

-- Leave some scalar operations alone (e.g. for arithmetic tactics).
attribute [scoped instance 1002]
  Real.instAdd Real.instZero Real.instNeg Real.instSub Real.norm
  Complex.instAdd Complex.instZero Complex.instNeg Complex.instSub Complex.instNorm

instance (E F : Type) [FastBox E] [FastBox F] : FastBox (E × F) := {}
instance (ι E : Type) [Fintype ι] [FastBox E] : FastBox (ι → E) := {}

end FastBox

namespace FastBoxCLM

open scoped FastBox

scoped instance (E F : Type) [FastBox E] [FastBox F] : FastBox (E →L[ℝ] F) := {}

end FastBoxCLM

end OAI.MathematicalPhysics.NewtonianGravity
