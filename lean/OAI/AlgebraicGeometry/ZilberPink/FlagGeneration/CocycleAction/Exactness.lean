module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.PairExtension

/-!
# Exactness for the Betti and arithmetic fundamental groups
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

variable {T H : Hall} (f : Pass T H) (x : T.Mark)

abbrev Kb := (pb f x).ker
abbrev Ka := ((pa f x).toMonoidHom).ker

def subSea : Kb f x →* Ka f x :=
  ((compareLoops x).comp (Kb f x).subtype).codRestrict _ (by
    intro g
    change pa f x (compareLoops x g) = 1
    rw [pa_sea, show pb f x g = 1 from g.property,map_one])

structure Sound (A : Type) : Prop where
  exactLoop : LoopExact f.pt
  free : Nonempty (Kb f x ≃* FreeGroup A)
  ontoB : Function.Surjective (pb f x)
  ontoA : Function.Surjective (pa f x)
  dense : DenseRange (subSea f x)
  extend {n : Type} [DecidableEq n] [Fintype n] (ρ : BettiLoops x →* Matrix n n ℚ)
    (whole : ∀ g, IntegralMatrix ℤ (ρ g)) :
    ∃ L : C(Ka f x, Matrix n n ℚ_[2]), ∀ g : Kb f x,
      L (subSea f x g) = (ρ g).map (algebraMap ℚ ℚ_[2])
