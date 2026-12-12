import OAI.CategoryTheory.DG.MarkedComparison

/-!
A small family of DG categories supplies models and strict comparison maps for right roofs.
-/

/-! ## Small model categories and roofs -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

open MarkedDG

structure SmallHomCover where
  code (X Y : MarkedDG) : Type
  arrow {X Y : MarkedDG} : code X Y → (X ⟶ Y)
  surj {X Y : MarkedDG} : Surjective (@arrow X Y)

def SmallHomCover.ofSmall [LocallySmall.{0} MarkedDG] : SmallHomCover where
  code X Y := Shrink.{0} (X ⟶ Y)
  arrow := (equivShrink _).symm
  surj := (equivShrink _).symm.surjective

structure SmallModelFamily where
  smallHomCover : SmallHomCover
  Slot : Type
  model : Slot → DG.DGCat

namespace SmallModelFamily

def ofSmall (R : SmallHomCover) (S : Set DG.DGCat) (s : Small.{0} S) : SmallModelFamily where
  smallHomCover := R
  Slot := Shrink.{0} S
  model i := ((equivShrink S).symm i).val

lemma ofSmall_range (R : SmallHomCover) (S : Set DG.DGCat) (s : Small.{0} S) :
    Set.range (ofSmall R S s).model = S := by
  ext X
  constructor
  · rintro ⟨i, rfl⟩; exact ((equivShrink S).symm i).property

  · intro hx
    obtain ⟨i, h⟩ := (equivShrink.{0} S).symm.surjective ⟨X, hx⟩
    exact ⟨i, congrArg Subtype.val h⟩

variable (P : SmallModelFamily) {X Y : MarkedDG}

abbrev HomCode (Y : MarkedDG) (i : P.Slot) :=
  (Y.dgCat ⟶ P.model i) ⊕ P.smallHomCover.code Y (P.model i).marked

def arrow {i} : P.HomCode Y i → (Y ⟶ (P.model i).marked)
  | .inl f => strict f
  | .inr c => P.smallHomCover.arrow c

lemma arrow_surjective {i} : Surjective (fun t : P.HomCode Y i => P.arrow t) := by
  intro a
  obtain ⟨c, rfl⟩ := P.smallHomCover.surj a
  exact ⟨.inr c, rfl⟩

structure WeakTarget (Y : MarkedDG) where
  slot : P.Slot
  homCode : P.HomCode Y slot
  dk : DKEquivalence (P.arrow homCode)

namespace WeakTarget
variable {P}

abbrev model (s : P.WeakTarget Y) : DGCat := P.model s.slot

abbrev targetLeg (s : P.WeakTarget Y) : Y ⟶ s.model.marked := P.arrow s.homCode

structure Hom (s t : P.WeakTarget Y) where
  map : s.model ⟶ t.model
  tag : Y.Obj → ArrowUnit t.model.marked.dg
  via : Comparison (s.targetLeg ≫ strict map) t.targetLeg tag

variable {s t r : P.WeakTarget Y}

lemma Hom.dk (f : WeakTarget.Hom s t) : DKEquivalence (strict f.map) :=
  s.dk.of_comp_right (f.via.symm.dk t.dk)

def Hom.id (s : P.WeakTarget Y) : WeakTarget.Hom s s where
  map := 𝟙 _
  tag := 1
  via := by rw [strict_id, comp_id]; exact .refl _

def Hom.comp (f : WeakTarget.Hom s t) (g : WeakTarget.Hom t r) : WeakTarget.Hom s r where
  map := f.map ≫ g.map
  tag y := (strict g.map).arrowUnit (f.tag y) * g.tag y
  via := by rw [strict_comp, ← assoc]; exact (f.via.post _).trans g.via

lemma Hom.ext {f g : WeakTarget.Hom s t} (e : f.map = g.map) (w : ∀ y, f.tag y = g.tag y) :
    f = g := by
  cases f; cases g
  exact Hom.mk.injEq .. |>.mpr ⟨e, funext w⟩

instance : SmallCategory (P.WeakTarget Y) where
  Hom := WeakTarget.Hom
  id := Hom.id
  comp := WeakTarget.Hom.comp
  id_comp f := Hom.ext (id_comp f.map) fun y => by
    change (strict f.map).arrowUnit 1 * f.tag y = _
    rw [map_one, one_mul]
  comp_id f := Hom.ext (comp_id f.map) fun y => by
    change (strict (𝟙 _)).arrowUnit (f.tag y) * 1 = _
    rw [mul_one, strict_id, id_arrowUnit]
  assoc f g h := Hom.ext (assoc f.map g.map h.map) fun y => by
    change (strict h.map).arrowUnit ((strict g.map).arrowUnit (f.tag y) * g.tag y) * h.tag y =
      (strict (g.map ≫ h.map)).arrowUnit (f.tag y) * ((strict h.map).arrowUnit (g.tag y) * h.tag y)
    rw [map_mul, mul_assoc, strict_comp, comp_arrowUnit]

lemma id_map (s : P.WeakTarget Y) : (𝟙 s : s ⟶ s).map = 𝟙 _ := rfl

lemma id_tag (s : P.WeakTarget Y) (y) : (𝟙 s : s ⟶ s).tag y = 1 := rfl

lemma comp_map (f : s ⟶ t) (g : t ⟶ r) : (f ≫ g).map = f.map ≫ g.map := rfl

lemma comp_tag (f : s ⟶ t) (g : t ⟶ r) (y) :
    (f ≫ g).tag y = (strict g.map).arrowUnit (f.tag y) * g.tag y := rfl

end WeakTarget

structure LabelledRoof (a : X ⟶ Y) where
  weakTarget : P.WeakTarget Y
  sourceLeg : X.dgCat ⟶ weakTarget.model
  comparison : X.Obj → ArrowUnit weakTarget.model.marked.dg
  via : Comparison (strict sourceLeg) (a ≫ weakTarget.targetLeg) comparison

namespace LabelledRoof
variable {P} {a : X ⟶ Y}

structure Hom (A B : P.LabelledRoof a) where
  right : A.weakTarget ⟶ B.weakTarget
  source_comm : A.sourceLeg ≫ right.map = B.sourceLeg
  comparison_comm (x) : (strict right.map).arrowUnit (A.comparison x) * right.tag (a.obj x) = B.comparison x

variable {A B D : P.LabelledRoof a}

lemma Hom.ext {f g : LabelledRoof.Hom A B} (e : f.right = g.right) : f = g := by
  cases f; cases g; cases e; rfl

instance : SmallCategory (P.LabelledRoof a) where
  Hom := LabelledRoof.Hom
  id A := ⟨𝟙 _, comp_id _, fun _ => by rw [WeakTarget.id_map, WeakTarget.id_tag, strict_id, id_arrowUnit, mul_one]⟩
  comp f g := ⟨f.right ≫ g.right, by rw [WeakTarget.comp_map, ← assoc, f.source_comm, g.source_comm], fun _ => by
    rw [WeakTarget.comp_map, WeakTarget.comp_tag, strict_comp, comp_arrowUnit, ← mul_assoc, ← map_mul, f.comparison_comm, g.comparison_comm]⟩
  id_comp f := Hom.ext (id_comp f.right)
  comp_id f := Hom.ext (comp_id f.right)
  assoc f g h := Hom.ext (assoc f.right g.right h.right)

end LabelledRoof

end SmallModelFamily

end

end OAI.CategoryTheory.DG
