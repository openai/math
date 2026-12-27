module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Comparison induced by a coefficient change

An exact functor between abelian categories gives change of coefficients on
chart sheaves, and this commutes with quotient slots. We record the induced
matrix comparisons and coherence.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
-- Using definitional equality for functor composites throughout
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable (F : C ⥤ D) (G : D ⥤ E)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

namespace Txn
open Sh

/-- Comparison for a chart-level identification. -/
def viaPush {X : Sh I T C} {Y : Sh I T D} (e : (Sh.push F).obj X ≅ Y) :
    Txn F (TMap.id T) X Y where
  app := (Γpush F X ≪≫ Γiso e).app
  naturality h := (Γpush F X ≪≫ Γiso e).hom.naturality (homOfLE h)
  conc h := by exact (Concentrated.push F h).of_iso e

variable {X X' : Sh I T C} {Y Y' : Sh I T D} {Z : Sh I T E}

@[reassoc (attr := simp)]
lemma viaPush_π (e : (Sh.push F).obj X ≅ Y) (d : T) (c : Chart I) :
    ((viaPush F e).app d).hom ≫ Γπ Y d c =
      F.map (Γπ X d c) ≫ (e.hom.app d).app c := by
  simp [viaPush]

lemma viaPush_id :
    viaPush (𝟭 C) (X := X) (Iso.refl X) = id X := by
  ext d
  apply Γ_hom_ext
  intro c
  erw [viaPush_π]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma viaPush_trans (e : (Sh.push F).obj X ≅ Y) (i : (Sh.push G).obj Y ≅ Z) :
    viaPush (F ⋙ G) (X := X) ((Sh.push G).mapIso e ≪≫ i) =
      (viaPush F e).trans (viaPush G i) := by
  ext d
  apply Γ_hom_ext
  intro c
  erw [viaPush_π]
  symm
  erw [trans_app, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    viaPush_π, ← G.map_comp_assoc, viaPush_π, G.map_comp_assoc]
  rfl

lemma viaPush_def (e : (Sh.push F).obj X ≅ Y) :
    viaPush F e = (Txn.push F X).trans (ofIso e) := by rfl

variable {F}

lemma rel_viaPush {d : T} {f : Sat X X' d} {g : Sat Y Y' d}
    {e : (Sh.push F).obj X ≅ Y} {e' : (Sh.push F).obj X' ≅ Y'}
    (h : (f.push F).append e'.hom = g.prepend e.hom) :
    (viaPush F e).Rel (viaPush F e') f g :=
  (rel_push F f).trans (rel_ofIso _ _ _ _ h)

lemma natRel_viaPush {f : X ⟶ X'} {g : Y ⟶ Y'}
    {e : (Sh.push F).obj X ≅ Y} {e' : (Sh.push F).obj X' ≅ Y'}
    (h : (Sh.push F).map f ≫ e'.hom = e.hom ≫ g) :
    (viaPush F e).NatRel (viaPush F e') f g := by
  intro x
  unfold viaPush
  simp only [Iso.app_hom, Iso.trans_hom, Γiso_hom, NatTrans.comp_app, Category.assoc,
    TMap.id_apply]
  have hsec : F.map ((Γmap f).app x) ≫ (Γpush F X').hom.app x =
      (Γpush F X).hom.app x ≫ (Γmap ((Sh.push F).map f)).app x :=
    secPush_naturality F _
  erw [← Category.assoc, hsec, Category.assoc, ← NatTrans.comp_app, ← Γmap_comp, h]
  rw [Γmap_comp, NatTrans.comp_app]

variable (F)

lemma viaPush_refl : viaPush F (X := X) (Iso.refl _) = Txn.push F X := by
  ext d
  apply Γ_hom_ext
  intro c
  change _ = (Γpush F X).hom.app d ≫ _
  erw [viaPush_π, Γpush_hom_π]
  exact Category.comp_id _

lemma push_id : Txn.push (𝟭 C) X = id X :=
  (viaPush_refl _).symm.trans viaPush_id

end Txn

namespace Sh
open QSlot

def pushSlot (X : Sh I T C) (ps : List (Cut T)) :
    (push F).obj (QSlot X ps) ≅ QSlot ((push F).obj X) ps :=
  (asIso (comparison X ps ((Functor.whiskeringRight _ _ _).obj F))).symm

variable (X : Sh I T C) (ps : List (Cut T))

@[reassoc (attr := simp)]
lemma pushSlot_inv
    {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : Sh I T C) (ps : List (Cut T)) :
    π ((push F).obj X) ps ≫ (pushSlot F X ps).inv = (push F).map (π X ps) :=
  π_comparison _ _ _

@[reassoc (attr := simp)]
lemma pushSlot_hom
    {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : Sh I T C) (ps : List (Cut T)) :
    (push F).map (π X ps) ≫ (pushSlot F X ps).hom = π ((push F).obj X) ps :=
  π_inv_comparison _ _ _

lemma pushSlot_id :
    pushSlot (𝟭 C) X ps = Iso.refl _ := by
  apply Iso.ext
  erw [← cancel_epi (π X ps), Iso.refl_hom, Category.comp_id]
  exact pushSlot_hom (𝟭 C) X ps

lemma pushSlot_nil :
    pushSlot F X [] = Iso.refl _ := by
  apply Iso.ext
  have h := pushSlot_hom F X []
  change (push F).map (𝟙 X) ≫ _ = 𝟙 _ at h
  simpa using! h

lemma pushSlot_trans :
    pushSlot (F ⋙ G) X ps =
      (push G).mapIso (pushSlot F X ps) ≪≫ pushSlot G _ _ := by
  apply Iso.ext
  erw [← cancel_epi ((push (F ⋙ G)).map (π X ps)), pushSlot_hom, Iso.trans_hom,
    Functor.mapIso_hom]
  erw [← (push G).map_comp_assoc ((push F).map _), pushSlot_hom, pushSlot_hom]
  rfl

end Sh

namespace Txn

/-- Comparison on slots, even without regularity. -/
@[expose] def pushSlot (X : Sh I T C) (ps : List (Cut T)) :
    Txn F (TMap.id T) (QSlot X ps) (QSlot ((Sh.push F).obj X) ps) :=
  viaPush F (Sh.pushSlot F X ps)

variable (X : Sh I T C) (ps : List (Cut T))

lemma pushSlot_id : pushSlot (𝟭 C) X ps = id (QSlot X ps) := by
  erw [pushSlot, Sh.pushSlot_id]
  exact viaPush_id

lemma pushSlot_trans :
    pushSlot (F ⋙ G) X ps =
      (pushSlot F X ps).trans (pushSlot G ((Sh.push F).obj X) ps) := by
  erw [pushSlot, Sh.pushSlot_trans]
  exact viaPush_trans _ _ _ _

lemma pushSlot_nil : pushSlot F X [] = push F X := by
  erw [pushSlot, Sh.pushSlot_nil]
  exact viaPush_refl _

lemma natRel_push_π :
    (push F X).NatRel (pushSlot F X ps) (QSlot.π X ps) (QSlot.π ((Sh.push F).obj X) ps) := by
  rw [← viaPush_refl]
  exact natRel_viaPush ((Sh.pushSlot_hom ..).trans (Category.id_comp _).symm)

end Txn

open Sh
variable {X Y Z : Sh I T C} {ps qs rs : List (Cut T)} {d e : T}

/-- Change coefficients on an arrow between slots. -/
@[expose] def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.pushSlot (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    Sat (QSlot ((push F).obj X) ps) (QSlot ((push F).obj Y) qs) d :=
  ((f.push F).append (Sh.pushSlot F Y qs).hom).prepend (Sh.pushSlot F X ps).inv

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.pushSlot_eq
    {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : Sh I T C} {ps qs : List (Cut T)} {d : T}
    (f : Sat (QSlot X ps) (QSlot Y qs) d)
    (g : Sat (QSlot ((push F).obj X) ps) (QSlot ((push F).obj Y) qs) d) :
    f.pushSlot F = g ↔
      (f.push F).append (Sh.pushSlot F Y qs).hom = g.prepend (Sh.pushSlot F X ps).hom := by
  constructor
  · rintro rfl
    apply Sat.ext
    intro x y h
    exact ((Sh.pushSlot F X ps).app x).hom_inv_id_assoc _ |>.symm
  · intro h
    rw [Sat.pushSlot, h]
    apply Sat.ext
    intro x y h
    exact ((Sh.pushSlot F X ps).app x).inv_hom_id_assoc _

lemma Txn.rel_pushSlot (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    (Txn.pushSlot F X ps).Rel (Txn.pushSlot F Y qs) f (f.pushSlot F) :=
  rel_viaPush ((Sat.pushSlot_eq ..).mp rfl)

@[reassoc] lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.pushSlot_square
    {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : Sh I T C} {ps qs : List (Cut T)} {d : T}
    (f : Sat (QSlot X ps) (QSlot Y qs) d) (x y h) :
    (f.push F).app x y h ≫ (Sh.pushSlot F Y qs).hom.app y =
      (Sh.pushSlot F X ps).hom.app x ≫ (f.pushSlot F).app x y h :=
  ((Sh.pushSlot F X ps).app x).hom_inv_id_assoc _ |>.symm

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.pushSlot_comp
    (f : Sat (QSlot X ps) (QSlot Y qs) d) (g : Sat (QSlot Y qs) (QSlot Z rs) e) :
    (f.comp g).pushSlot F = (f.pushSlot F).comp (g.pushSlot F) := by
  apply (Sat.pushSlot_eq ..).mpr
  have : (f.comp g).push F = (f.push F).comp (g.push F) :=
    Sat.ext fun _ _ _ => by simp only [Sat.push, Sat.comp_app', Sat.map_app, Functor.map_comp]
  rw [this]
  apply Sat.ext
  intro x y h
  rw [Sat.append_app, Sat.prepend_app, Sat.comp_app', Sat.comp_app', Category.assoc,
    Sat.pushSlot_square, Sat.pushSlot_square_assoc]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.pushSlot_id :
    (Sat.id (QSlot X ps)).pushSlot F = Sat.id _ := by
  apply (Sat.pushSlot_eq ..).mpr
  exact Sat.ext fun x y h => (Sh.pushSlot F X ps).hom.naturality (homOfLE (by simpa using h))

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.id_pushSlot
    (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    f.pushSlot (𝟭 C) = f := by
  apply (Sat.pushSlot_eq ..).mpr
  erw [Sh.pushSlot_id, Sh.pushSlot_id]
  exact Sat.ext fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
