module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-!
# Some classical morphism API
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable (k : Type) [CommRing k]

/-- The proper quasi-finite criterion (for schemes). -/
class ProperFiniteAPI : Prop where
  near {X Y : Space k} [IsScheme Y] {f : X ⟶ Y}
    (hf : Proper f) {y} (hy : (ptMap f ⁻¹' {y}).Finite) :
    ∃ s : Set Y.Pt, IsOpen s ∧ y ∈ s ∧ FiniteMap (pb.snd f (Y.onSet s).ι)
  global {X Y : Space k} [IsScheme Y] {f : X ⟶ Y}
    (hf : Proper f) (h : ∀ y : Y.Pt, ∃ z, y ⤳ z ∧ (ptMap f ⁻¹' {z}).Finite) :
    FiniteMap f

alias Proper.finite_near := ProperFiniteAPI.near
alias Proper.finite_of_specializes := ProperFiniteAPI.global

variable {k} in
lemma Proper.finite_of_fibers [ProperFiniteAPI k]
    {X Y : Space k} [IsScheme Y] {f : X ⟶ Y}
    (hf : Proper f) (h : ∀ y : Y.Pt, (ptMap f ⁻¹' {y}).Finite) :
    FiniteMap f :=
  hf.finite_of_specializes fun y => ⟨y, by rfl, h y⟩

/-- Étaleness can be tested étale locally on the source. -/
class EtaleSourceAPI : Prop where
  local_of {X Y : Space k} {f : X ⟶ Y} (hr : Representable f)
    (h : ∀ x : X.Pt, ∃ (U : Space k) (g : U ⟶ X),
      Etale g ∧ x ∈ Set.range (ptMap g) ∧ Etale (g ≫ f)) : Etale f

variable {k} in
lemma Representable.etale_descend [EtaleSourceAPI k]
    {X Y U : Space k} {f : X ⟶ Y} (hr : Representable f)
    {g : U ⟶ X} (hg : Etale g) (hs : Function.Surjective (ptMap g)) (h : Etale (g ≫ f)) :
    Etale f :=
  EtaleSourceAPI.local_of hr fun x => ⟨U, g, hg, hs x, h⟩

end OAI.NumberTheory.Langlands.AG
