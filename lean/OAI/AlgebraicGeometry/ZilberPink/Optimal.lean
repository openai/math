module

public import OAI.AlgebraicGeometry.ZilberPink.Varieties

/-!
# Optimal subvarieties and special closure

The predicate `special` is fixed by the ambient variety. The algorithm
receives only the equations of the input subvariety.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG

variable {S : Type} [Var S]

/-- Optimal for a given amplitude. Integer differences allow us to work also
with analogues where there are extra coordinates (and potentially "negative
defect"). `zcl Z ∩ Y = Z` says `Z` is a relatively closed subset of `Y`. -/
structure OptimalFor (a : Set S → ℕ) (Y Z : Set S) : Prop where
  irr : ZI Z
  closed : zcl Z ∩ Y = Z
  lt (W : Set S) : ZI W → zcl W ∩ Y = W → Z ⊂ W →
    (a Z : ℤ) - dimZ Z < (a W : ℤ) - dimZ W

variable (special : Set S → Prop)

/-- Special closure of `Z` (meeting its specification on irreducible inputs). -/
def specialClosure (Z : Set S) : Set S :=
  ⋂ W, ⋂ (_ : special W) (_ : zcl Z ⊆ W), W

/-- Specifications justifying this usage: special subvarieties are
irreducible closed subvarieties and this intersection gives the smallest. -/
structure SpecialSpec : Prop where
  irr : ∀ W, special W → ZI W
  closed : ∀ W, special W → ZC W
  least : ∀ Z, ZI Z →
    IsLeast {W | special W ∧ zcl Z ⊆ W} (specialClosure special Z)

def amplitude (Z : Set S) : ℕ :=
  dimZ (specialClosure special Z)

def defect (Z : Set S) : ℕ :=
  amplitude special Z - dimZ Z

/-- Optimal in `Y` (also when `Y` is reducible). -/
abbrev Optimal (Y Z : Set S) : Prop :=
  OptimalFor (amplitude special) Y Z

end OAI.AlgebraicGeometry.ZilberPink
