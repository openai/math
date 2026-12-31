module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import Mathlib.Analysis.Calculus.ContDiff.Defs


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public section
namespace SmoothRepresentative

variable [Scale]
variable {X Y : Type} {E F : ℕ → Type}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [Model X E] [Model Y F]

/-- Smooth through arbitrary fixed orders with polynomial growth of derivatives. -/
structure TameAt (g : ∀ i, E i → F i) (x : ∀ i, E i) : Prop where
  contDiffAt (k : ℕ) : Ev i, ContDiffAt ℝ k (g i) (x i)
  poly (k : ℕ) : PolyGrowth (fun i ↦ iteratedFDeriv ℝ k (g i) (x i))

/-- Tame at every representative. -/
def TameOn (g : ∀ i, E i → F i) (S : Set X) : Prop :=
  ∀ ⦃x z⦄, z ∈ S → Represents x z → TameAt g x

/-- Smooth representative on S. -/
structure SMRepOn (g : ∀ i, E i → F i) (f : X → Y) (S : Set X) : Prop where
  tameOn : TameOn g S
  repOn : RepOn g f S

abbrev SMRep (g : ∀ i, E i → F i) (f : X → Y) :=
  SMRepOn g f Set.univ

end SmoothRepresentative

end

end OAI.Analysis.AsymptoticField
