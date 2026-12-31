module

public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.Lin
import OAI.NumberTheory.Langlands.DG.Cell.Discrete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Enhancement out of nonpositively graded categories when negative
Ext vanishes.
-/

open CategoryTheory

/-- Concentrated (as graded) in nonpositive degrees. -/
def DGCat.Nonpos (C : DGCat) : Prop :=
  ∀ (X Y : C.Obj) (n : ℤ), 0 < n → ∀ x : C.hom X Y, Deg n x → x = 0

theorem lin.nonpos (C : Type*) [Category.{0} C] [Preadditive C] [Linear ℚ C] :
    (lin C).Nonpos := by
  intro X Y n h x hx
  by_contra ne
  exact (ne_of_gt h) (hx.unique (deg C x) ne)

/-- No negative Ext. -/
def DGCat.NoNeg (C : DGCat) (X Y : C.Obj) : Prop :=
  ∀ n : ℤ, n < 0 → Subsingleton ((C.hom X Y).H n)

namespace DGCat.Nonpos

variable {C : DGCat.{0}} {D : DGCat}

/-- Existence of enhancement over the given ordinary functor. -/
theorem enhance (h : C.Nonpos)
    (f : C.Obj ⥤ D.Obj) [f.Additive]
    (n : ∀ X Y, D.NoNeg (f.obj X) (f.obj Y)) :
    ∃ F : Enh C D, F.h = f :=
  Cell.neg_enhance (DGCat.bar_negative h) f n

/-- Between such enhancements, all ordinary transformations lift uniquely. -/
theorem bijective (h : C.Nonpos)
    (F G : Enh C D)
    (n : ∀ X Y, D.NoNeg (F.ob X) (G.ob Y)) :
    Function.Bijective ((underlying C D).map (X := F) (Y := G)) :=
  Cell.neg_bijective (DGCat.bar_negative h) F G n

theorem noNeg (h : C.Nonpos)
    (F G : Enh C D)
    (n : ∀ X Y, D.NoNeg (F.ob X) (G.ob Y)) :
    (C ⇉ D).NoNeg F G :=
  Cell.noNeg (DGCat.bar_negative h) n

end DGCat.Nonpos

namespace lin

variable (C : Type*) [Category.{0} C] [Preadditive C] [Linear ℚ C]

def unwrapObj : (lin C).Obj → C := fun x => x

/-- Projection from the artificially wrapped homotopy category. -/
def unwrap : (lin C).Obj ⥤ C where
  obj := unwrapObj C
  map {X Y} f := (ι C).preimage (X := unwrapObj C X) (Y := unwrapObj C Y) f
  map_id X := (ι C).preimage_id (X := unwrapObj C X)
  map_comp {X Y Z} := (ι C).preimage_comp (X := unwrapObj C X) (Y := unwrapObj C Y)
    (Z := unwrapObj C Z)

theorem map_unwrap {X Y : (lin C).Obj} (f : X ⟶ Y) :
    (ι C).map ((unwrap C).map f) = f :=
  (ι C).map_preimage (X := unwrapObj C X) (Y := unwrapObj C Y) f

instance : (unwrap C).Additive where
  map_add {_ _ _ _} := by
    apply (ι C).map_injective
    rw [map_unwrap,Functor.map_add,map_unwrap,map_unwrap]
    rfl

theorem ι_unwrap : ι C ⋙ unwrap C = 𝟭 C :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq ((ι C).preimage_map f))


end lin

namespace lin
variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C] {D : DGCat}

@[instance_reducible]
def forget (C : Type) [Category.{0} C] [Preadditive C] [Linear ℚ C] (D : DGCat) :
    Enh (lin C) D ⥤ (C ⥤ D.Obj) :=
  underlying (lin C) D ⋙ (Functor.whiskeringLeft _ _ _).obj (ι C)

theorem enhance (f : C ⥤ D.Obj) [f.Additive]
    (n : ∀ X Y, D.NoNeg (f.obj X) (f.obj Y)) :
    ∃ F : Enh (lin C) D, ι C ⋙ F.h = f := by
  obtain ⟨F,e⟩ := (nonpos C).enhance (unwrap C ⋙ f) (fun _ _ => n _ _)
  exact ⟨F, by rw [e,← Functor.assoc,ι_unwrap,Functor.id_comp]⟩

theorem bijective (F G : Enh (lin C) D)
    (n : ∀ X Y, D.NoNeg (F.ob X) (G.ob Y)) :
    Function.Bijective ((forget C D).map (X := F) (Y := G)) := by
  let w := (Functor.whiskeringLeft _ _ D.Obj).obj (ι C)
  have h : Function.Bijective (w.map (X := F.h) (Y := G.h)) :=
    ⟨w.map_injective,w.map_surjective⟩
  exact h.comp ((nonpos C).bijective F G n)

end lin
end OAI.NumberTheory.Langlands.DG
