module

public import OAI.NumberTheory.BSD.Cat.TensorRightComm
public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.InterchangeMore
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Wire

/-!
# Stitching the pair-trial markers

Bookkeeping for the split isomorphism from a joint test to
the two trial legs on a shared vertical part.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Rank
open ShaFiniteness Stage Obj

variable {C : Stage} [C.Tensor]
variable {X A T Y Z V X' A' T' Y' Z' V' Z₂ V₂ : C.Obj}

def stitch (x : X ≅ₒ A ⊗ₒ T) (a : A ≅ₒ (Y ⊗ₒ Z) ⊗ₒ Z₂) (t : T ≅ₒ V ⊗ₒ V₂) :
    X ≅ₒ (Y ⊗ₒ Z ⊗ₒ V) ⊗ₒ Z₂ ⊗ₒ V₂ :=
  (((x.trans (a.tens t)).trans (interchange ..)).trans ((assoc ..).tens (.refl _)))

variable {x : X ≅ₒ A ⊗ₒ T} {a : A ≅ₒ (Y ⊗ₒ Z) ⊗ₒ Z₂} {t : T ≅ₒ V ⊗ₒ V₂}

lemma stitch_pair
    {b : A ≅ₒ (Y ⊗ₒ Z₂) ⊗ₒ Z} {u : T ≅ₒ V₂ ⊗ₒ V}
    (ha : a.trans (rightComm ..) = b)
    (ht : t.trans (braid ..) = u) :
    (stitch x a t).trans (rightComm ..) = stitch x b u := by
  subst b u
  dsimp only [stitch, rightComm, interchange]
  string_diagram

lemma stitch_sq
    {x' : X' ≅ₒ A' ⊗ₒ T'} {a' : A' ≅ₒ (Y' ⊗ₒ Z') ⊗ₒ Z₂} {t' : T' ≅ₒ V' ⊗ₒ V₂}
    {f : X ⟶ₒ X'} {α : A ⟶ₒ A'} {τ : T ⟶ₒ T'} {y : Y ⟶ₒ Y'} {z : Z ⟶ₒ Z'} {v : V ⟶ₒ V'}
    (hx : Sq x.hom x'.hom f (α ⊗ₕ τ))
    (ha : Sq a.hom a'.hom α ((y ⊗ₕ z) ⊗ₕ Z₂.id))
    (ht : Sq t.hom t'.hom τ (v ⊗ₕ V₂.id)) :
    Sq (stitch x a t).hom (stitch x' a' t').hom f ((y ⊗ₕ z ⊗ₕ v) ⊗ₕ (Z₂ ⊗ₒ V₂).id) := by
  rw [← id_tens_id]
  exact ((hx.vert (ha.tens ht)).vert (interchange_sq ..)).vert
    ((assoc_sq ..).tens (.vid _))

private lemma swap_cut (u : A.Cut) (v : Z.Cut) (w : V.Cut) (t : T.Cut) :
    (interchange ..).hom.map ((u ⊗ₛ v) ⊗ₛ w ⊗ₛ t) = (u ⊗ₛ w) ⊗ₛ v ⊗ₛ t := by
  simp [interchange, Hom.comp_map, Iso.trans_hom]

lemma stitch_cut {W : X.Cut} {B : A.Cut} {D : (Y ⊗ₒ Z).Cut}
    (hx : x.hom.map W = B ⊗ₛ ⊤) (ha : D ⊗ₛ ⊤ ≤ a.hom.map B) :
    (assoc ..).hom.map (D ⊗ₛ ⊤) ⊗ₛ ⊤ ≤ (stitch x a t).hom.map W := by
  simp only [stitch, Iso.trans_hom, Iso.tens_hom, Iso.refl_hom, Hom.comp_map, hx,
    Hom.map_tens, t.hom_map_top]
  refine le_trans ?_ (Hom.map_mono _ (Hom.map_mono _ (Cut.tens_mono ha le_rfl)))
  rw [← Cut.top_tens_top (X := V) (Y := V₂), swap_cut, Cut.top_tens_top, Hom.map_tens, Hom.id_map]

end OAI.NumberTheory.BSD.C07.Rank
