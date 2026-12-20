module
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Slope.TiltCylinder
public import OAI.NumberTheory.BSD.C03.Grid.Pure

/-!
# Bundle tilts

Bridge between abstract grids and bundles. Good iff good cylinder,
under the tilted hypothesis and positivity of opposite rank.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC

open Bundle

theorem tilted_iff (A : AC) [A.Tensor] :
    A.Tilted ↔ ∀ B C : A.Bundle, (B.rect C).Tilted B.D C.D (B ⊗ᵦ C).D :=
  ⟨fun _ => Tilted.convolution, fun h => ⟨h⟩⟩

namespace Bundle
variable {A : AC} [A.Tensor] [A.Tilted] (B C : A.Bundle)

theorem tilted : (B.rect C).Tilted B.D C.D (B ⊗ᵦ C).D :=
  Tilted.convolution B C

theorem good_tens_top_iff (h : 0 < C.rank) {X : B.Cut} :
    (B ⊗ᵦ C).Good (X ⊗ₛ ⊤) ↔ B.Good X :=
  (B.tilted C).reg_left B.closed_D C.closed_D (B ⊗ᵦ C).closed_D h

theorem good_top_tens_iff (h : 0 < B.rank) {Y : C.Cut} :
    (B ⊗ᵦ C).Good (⊤ ⊗ₛ Y) ↔ C.Good Y :=
  (B.tilted C).reg_right B.closed_D C.closed_D (B ⊗ᵦ C).closed_D h

end Bundle
end OAI.NumberTheory.BSD.AC
