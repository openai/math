module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Preservation of predicate transport

Suppose that two realizations of an additive category in (possibly
different) abelian categories are related by maps on subobjects. If these
are bounded lattice homomorphisms respecting arrow actions (in a weak,
inequality sense: preservation of `MapsTo`), they preserve images and
preimages under all arrows, hence all basic positive-primitive operations.
-/

@[expose] public section

universe v v' v'' u u' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {R : Type u} {A : Type u'} {B : Type u''}
  [Category.{v} R] [Category.{v'} A] [Abelian A] [Category.{v''} B] [Abelian B]

structure CutMap (F : R ⥤ A) (G : R ⥤ B) where
  map {X : R} : Subobject (F.obj X) → Subobject (G.obj X)
  bot (X : R) : map (X := X) ⊥ = ⊥
  top (X : R) : map (X := X) ⊤ = ⊤
  sup {X : R} (a b : Subobject (F.obj X)) : map (a ⊔ b) = map a ⊔ map b
  inf {X : R} (a b : Subobject (F.obj X)) : map (a ⊓ b) = map a ⊓ map b
  maps {X Y : R} {f : X ⟶ Y} {a b} : Subobject.MapsTo (F.map f) a b →
    Subobject.MapsTo (G.map f) (map a) (map b)

namespace CutMap

variable [Preadditive R] {F : R ⥤ A} {G : R ⥤ B} [F.Additive] [G.Additive]
  (φ : CutMap F G) {X Y : R}

lemma push_section {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X)
    (a : Subobject (F.obj X)) :
    φ.map (a.push (F.map i)) = (φ.map a).push (G.map i) := by
  set b := a.push (F.map i)
  refine le_antisymm ?_ (φ.maps (.push _ _)).push_le
  let k := 𝟙 Y - r ≫ i
  have ik : i ≫ k = 0 := by simp [k, reassoc_of% h]
  have hk : Subobject.MapsTo (F.map k) b ⊥ := by
    apply Subobject.MapsTo.comp_push.mp
    rw [← F.map_comp, ik, F.map_zero]
    exact .zero ..
  have hr : Subobject.MapsTo (F.map r) b a :=
    Subobject.MapsTo.comp_push.mp (by rw [← F.map_comp, h, F.map_id]; exact .id _)
  have hk' := φ.maps hk
  rw [φ.bot] at hk'
  apply Subobject.MapsTo.id_iff.mp
  have e : r ≫ i + k = 𝟙 Y := by simp [k]
  rw [← G.map_id, ← e, G.map_add, G.map_comp]
  exact ((φ.maps hr).comp (.push ..)).add (hk'.mono_right bot_le)

lemma pull_retraction {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X)
    (a : Subobject (F.obj X)) :
    φ.map (a.pull (F.map r)) = (φ.map a).pull (G.map r) := by
  set b := a.pull (F.map r)
  refine le_antisymm (φ.maps (.pull _ _)).le_pull ?_
  let k := 𝟙 Y - r ≫ i
  have kr : k ≫ r = 0 := by simp [k, h]
  have hk : Subobject.MapsTo (F.map k) ⊤ b :=
    Subobject.MapsTo.comp_pull.mp (by rw [← F.map_comp, kr, F.map_zero]; exact .zero ..)
  have hi : Subobject.MapsTo (F.map i) a b :=
    Subobject.MapsTo.comp_pull.mp (by rw [← F.map_comp, h, F.map_id]; exact .id _)
  have hk' := φ.maps hk
  rw [φ.top] at hk'
  apply Subobject.MapsTo.id_iff.mp
  have e : r ≫ i + k = 𝟙 Y := by simp [k]
  rw [← G.map_id, ← e, G.map_add, G.map_comp]
  exact (Subobject.MapsTo.comp (.pull ..) (φ.maps hi)).add (hk'.mono_left le_top)

lemma push_retraction {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X)
    (b : Subobject (F.obj Y)) :
    φ.map (b.push (F.map r)) = (φ.map b).push (G.map r) := by
  have e : G.map i ≫ G.map r = 𝟙 _ := by rw [← G.map_comp, h, G.map_id]
  have : Epi (G.map r) := epi_of_epi_fac e
  apply Subobject.pull_injective (G.map r)
  rw [← φ.pull_retraction h, Subobject.pull_push, Subobject.pull_push,
    φ.sup, ← Subobject.pull_bot, φ.pull_retraction h, φ.bot, Subobject.pull_bot]

lemma pull_section {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 X)
    (b : Subobject (F.obj Y)) :
    φ.map (b.pull (F.map i)) = (φ.map b).pull (G.map i) := by
  have e : G.map i ≫ G.map r = 𝟙 _ := by rw [← G.map_comp, h, G.map_id]
  have : Mono (G.map i) := mono_of_mono_fac e
  apply Subobject.push_injective (G.map i)
  rw [← φ.push_section h, Subobject.push_pull, Subobject.push_pull,
    φ.inf, ← Subobject.push_top, φ.push_section h, φ.top, Subobject.push_top]

variable [HasBinaryBiproducts R]

lemma push (f : X ⟶ Y) (a : Subobject (F.obj X)) :
    φ.map (a.push (F.map f)) = (φ.map a).push (G.map f) := by
  rw [← biprod.lift_snd (𝟙 X) f, F.map_comp, G.map_comp,
    Subobject.push_comp, Subobject.push_comp, φ.push_retraction biprod.inr_snd,
    φ.push_section (biprod.lift_fst ..)]

lemma pull (f : X ⟶ Y) (b : Subobject (F.obj Y)) :
    φ.map (b.pull (F.map f)) = (φ.map b).pull (G.map f) := by
  rw [← biprod.lift_snd (𝟙 X) f, F.map_comp, G.map_comp,
    Subobject.pull_comp, Subobject.pull_comp, φ.pull_section (biprod.lift_fst ..),
    φ.pull_retraction biprod.inr_snd]

lemma image (f : X ⟶ Y) :
    φ.map (imageSubobject (F.map f)) = imageSubobject (G.map f) := by
  rw [← Subobject.push_top, φ.push, φ.top, Subobject.push_top]

lemma kernel (f : X ⟶ Y) :
    φ.map (kernelSubobject (F.map f)) = kernelSubobject (G.map f) := by
  rw [← Subobject.pull_bot, φ.pull, φ.bot, Subobject.pull_bot]

end CutMap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
