module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Mask
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Read

/-!
# Price of a profile read

We define the normalized cost by arbitrary representing list; well-definedness
and finiteness follow from the finite-read theorem.

All contexts are implicitly centered by the `Price.center` evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {K E G : Type} [Field K] [AddCommGroup G] [Finite G]
variable (p : ColdPrice K)

/-- Normalized cost of reading `x` on `f` in the centered context `V`,
meaning: the price increment for one read, minus that list's baseline.
When the label type `E` is nonempty the infimum is over a singleton
set of costs (`readCost_mask`, `Profile.exists_mask`). -/
def readCost [Finite E] (V : View Plane E) (x : E → G) (f : Profile) : ℝ :=
  sInf {r | ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane),
    Profile.mask s = f ∧ p.maskCost V x s = r}

/-- Semantic invariant for knowledge: cost vanishes, even upon further
extension. An extension retains all information from `V`, acting on labels by
composition with any map `j`. -/
def Valid (V : View Plane E) (x : E → G) (f : Profile) : Prop :=
  ∀ ⦃E' : Type⦄ [Finite E'] [Nonempty E'] (W : View Plane E') (j : E' → E),
    V.comap j ≤ W.center →
      p.readCost W (x ∘ j) f = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
