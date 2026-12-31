module

public import OAI.NumberTheory.Langlands.DG.Cat
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Rectangular DG collage

For strict functors `F : C → E`, `G : D → E`, take disjoint union,
with cross hom complexes from C to D given by E.
The inclusions are strictly fully faithful, as is the extension to E
on the cross homs. All three maps are definitionally identity on
the respective hom complexes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Collage

open Sum

universe u v w

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}} (F : Strict C E) (G : Strict D E)

abbrev hom : C.Obj ⊕ D.Obj → C.Obj ⊕ D.Obj → Ch
  | inl X, inl Y => C.hom X Y
  | inl X, inr Y => E.hom (F.obj X) (G.obj Y)
  | inr _, inl _ => Ch.pure 0 (Empty → ℚ)
  | inr X, inr Y => D.hom X Y

instance instSubsingleton (X Y) : Subsingleton (hom F G (.inr X) (.inl Y)) :=
  inferInstanceAs (Subsingleton (Empty → ℚ))

def id : (X : C.Obj ⊕ D.Obj) → hom F G X X
  | inl X => C.id X
  | inr X => D.id X

def comp : {X Y Z : C.Obj ⊕ D.Obj} →
    hom F G Y Z →ₗ[ℚ] hom F G X Y →ₗ[ℚ] hom F G X Z
  | inl _, inl _, inl _ => C.comp
  | inl _, inl _, inr _ => (E.comp.flip ∘ₗ F.map.val).flip
  | inl _, inr _, inr _ => E.comp ∘ₗ G.map.val
  | inr _, inr _, inr _ => D.comp
  | _, _, _ => 0

def cat : DGCat where
  Obj := C.Obj ⊕ D.Obj
  hom := hom F G
  id := id F G
  comp := comp F G
  id_deg X := by cases X <;> simp [hom, id]
  d_id X := by cases X <;> simp [hom, id]
  id_comp {X Y} := by
    cases X <;> cases Y
    · exact fun f => C.id_comp f
    · simp [hom, id, comp, G.map_id]
    · exact fun _ => Subsingleton.elim ..
    · exact fun f => D.id_comp f
  comp_id {X Y} := by
    cases X <;> cases Y
    · exact fun f => C.comp_id f
    · simp [hom, id, comp, F.map_id]
    · exact fun _ => Subsingleton.elim ..
    · exact fun f => D.comp_id f
  comp_deg {X Y Z} := by
    cases X <;> cases Y <;> cases Z <;> intro j i g f hg hf
    · exact C.comp_deg hg hf
    · exact E.comp_deg hg (F.map.deg hf)
    · exact Deg.zero _ _
    · exact E.comp_deg (G.map.deg hg) hf
    · exact Deg.zero _ _
    · exact Deg.zero _ _
    · exact Deg.zero _ _
    · exact D.comp_deg hg hf
  d_comp {X Y Z} := by
    cases X <;> cases Y <;> cases Z <;> simp [hom, comp]
    · exact fun _ hg => C.d_comp _ hg
    · intro j g f hg
      rw [E.d_comp _ hg, F.map.d]
    · intro j g f hg
      rw [E.d_comp _ (G.map.deg hg), G.map.d]
    · exact fun _ hg => D.d_comp _ hg
  assoc {W X Y Z} := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      simp [hom, comp, F.map_comp, G.map_comp, DGCat.assoc]

def left : Strict C (cat F G) where
  obj := inl
  map := .id _
  map_id _ := rfl
  map_comp _ _ := rfl

def right : Strict D (cat F G) where
  obj := inr
  map := .id _
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev obj : C.Obj ⊕ D.Obj → E.Obj
  | inl X => F.obj X
  | inr X => G.obj X

def map : {X Y : C.Obj ⊕ D.Obj} → Chain (hom F G X Y) (E.hom (obj F G X) (obj F G Y))
  | inl _, inl _ => F.map
  | inl _, inr _ => .id _
  | inr _, inl _ => { val := 0, deg := by simp, d := by simp }
  | inr _, inr _ => G.map

lemma map_comp {X Y Z} (g : hom F G Y Z) (f : hom F G X Y) :
    (map F G).val (comp F G g f) = E.comp ((map F G).val g) ((map F G).val f) := by
  cases X <;> cases Y <;> cases Z <;>
    simp [map, comp, hom, obj, Chain.id, F.map_comp, G.map_comp]

/-- Extension back to the target. -/
def fold : Strict (cat F G) E where
  obj := obj F G
  map := map F G
  map_id X := by
    cases X
    · exact F.map_id _
    · exact G.map_id _
  map_comp := map_comp F G

lemma fold_left : (fold F G).comp (left F G) = F := rfl

lemma fold_right : (fold F G).comp (right F G) = G := rfl

end OAI.NumberTheory.Langlands.DG.Collage
