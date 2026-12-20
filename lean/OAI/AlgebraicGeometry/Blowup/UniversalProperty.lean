module

public import OAI.AlgebraicGeometry.IdealSheaf.Cartier

/-!
# Universal property of the blowup

A blowup represents lifts of morphisms whose pullback of the center is
an effective Cartier divisor. In `ReesModel`, the theorem
`hasUniversalProperty_iff_isBlowup` identifies this property with the
affine-local construction via the Proj of the Rees algebra.
-/

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.Blowup
open CategoryTheory _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The ordinary blowup of `I`. Terminal among morphisms turning `I` into an
effective Cartier divisor. This characterizes the blowup and its structure
map uniquely up to unique isomorphism.

The affine-local Proj characterization is `IsBlowup`. -/
structure HasUniversalProperty (I : X.IdealSheafData) (f : Y ⟶ X) : Prop where
  isCartier : IdealSheaf.IsCartier (I.comap f)
  universal : ∀ {T : Scheme.{u}} (g : T ⟶ X), IdealSheaf.IsCartier (I.comap g) →
    ∃! l : T ⟶ Y, l ≫ f = g

noncomputable section

/-- A chosen blowup (scheme and map). -/
def chosen (I : X.IdealSheafData) : Σ Y : Scheme.{u}, Y ⟶ X :=
  have : Nonempty (Σ Y : Scheme.{u}, Y ⟶ X) := ⟨⟨X, 𝟙 X⟩⟩
  Classical.epsilon fun b => HasUniversalProperty I b.2

def source (I : X.IdealSheafData) : Scheme.{u} :=
  (chosen I).1

def projection (I : X.IdealSheafData) : source I ⟶ X :=
  (chosen I).2

theorem hasUniversalProperty_projection_of_exists (I : X.IdealSheafData)
    (h : ∃ (Y : Scheme.{u}) (f : Y ⟶ X), HasUniversalProperty I f) :
    HasUniversalProperty I (projection I) := by
  obtain ⟨Y, f, hf⟩ := h
  exact Classical.epsilon_spec (p := fun b : (Σ Y : Scheme.{u}, Y ⟶ X) => HasUniversalProperty I b.2)
    ⟨⟨Y, f⟩, hf⟩

end

end OAI.AlgebraicGeometry.Blowup
end
