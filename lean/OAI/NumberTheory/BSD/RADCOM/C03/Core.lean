module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Shape

/-! Ambient arithmetic categories. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable (W : Coh)

/-- The standard package: strict metric coherent arithmetic category,
tilted tensor compatibility, free shape on generic category. -/
class Core extends W.Strict, W.Metric, W.TiltCompat where
  free : W.G.FreeShape

attribute [instance] Core.free

/-- Trimmed at the object level: generic objects are all intervals of
bundles up to isomorphism. Often used alongside Dense. -/
class Trimmed : Prop where
  interval (X : W.G.Ob) :
    ∃ A lo hi f, W.Host A hi ∧ lo ≤ hi ∧
      (f :ₒ (W.η.ob A).cell lo hi ⟶ X) ∧ f.Iso

/-- Invertible neutral bundles of every rank. -/
class Scaled : Prop where
  exists_scale (t : ℝ) : 0 < t →
    ∃ A B f, W.Neutral A ∧ W.Neutral B ∧ W.r A = t ∧ (f :ₒ A * B ⟶ 1) ∧ f.Iso

end OAI.NumberTheory.BSD.RADCOM.Coh
