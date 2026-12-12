import OAI.CategoryTheory.DG.AsphericCovers
import OAI.CategoryTheory.DG.Displayed

/-!
Small subcategories closed under precartesian lifts give a connectivity criterion for the category
of sections.
-/

namespace OAI.CategoryTheory.DG.Displayed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

/-! ## Lax sections descent criterion -/

universe w
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
variable (W : Displayed.{0, 0, w, 0} I)

abbrev SmallDisplayed (I : Type) [SmallCategory I] := Displayed.{0, 0, 0, 0} I

namespace SmallSubcategory

/-- Reindex the fiber objects. -/
def reindex {pack : I → Type} (p : ∀ i, pack i → W.Obj i) :
    SmallDisplayed I where
  Obj := pack
  Hom f x y := W.Hom f (p _ x) (p _ y)
  id' x := W.id' (p _ x)
  comp' := W.comp'
  id_comp' := W.id_comp'
  comp_id' := W.comp_id'
  assoc' := W.assoc'

def inclusionLift {pack : I → Type} (p : ∀ i, pack i → W.Obj i) :
    W.FunctorLift (reindex W p).fst where
  obj x := p _ x.val
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

open Set Filter

def embed (i) : W.FiberCat i ↪ W.Total where
  toFun x := ⟨i, x.val⟩
  inj' := by
    rintro ⟨x⟩ ⟨y⟩ h
    change Total.mk i x = Total.mk i y at h
    cases h; rfl

abbrev members (S : Set W.Total) (i) := embed W i ⁻¹' S

lemma small_members {S : Set W.Total} (h : Small.{0} S) (i) :
    Small.{0} (members W S i) :=
  small_of_injective (β := S) (f := fun x => ⟨_, x.2⟩)
    (fun _ _ e => Subtype.ext ((embed W i).injective (congrArg Subtype.val e)))

/-- Good saturated subsets of the total category. -/
structure SmallClosed (S : Set W.Total) : Prop where
  small : Small.{0} S
  closed : ∀ {i j} (f : i ⟶ j) (y : W.Obj j), (⟨j, y⟩ : W.Total) ∈ S →
    ∃ (x : W.Obj i) (a : W.Hom f x y), (⟨i, x⟩ : W.Total) ∈ S ∧ W.IsPrecartesian a
  finiteDiagramConnected (i) : FiniteDiagramConnected (clubFilter.sub (members W S i)).FullSubcategory

lemma smallClosed (cart : W.HasPrecartesianLifts) (m : ∀ i, DiagramConnected (W.FiberCat i)) :
    ∀ᶠ S in clubFilter W.Total, SmallClosed W S := by
  have cl : ∀ᶠ S in clubFilter W.Total, ∀ y ∈ S, ∀ i (f : i ⟶ y.base),
      ∃ (x : W.Obj i) (a : W.Hom f x y.val), (⟨i, x⟩ : W.Total) ∈ S ∧ W.IsPrecartesian a := by
    refine clubFilter.each fun y => clubFilter.all fun i => clubFilter.all fun f => ?_
    obtain ⟨x, a, h⟩ := cart f y.val
    exact (clubFilter.mem (⟨i, x⟩ : W.Total)).mono fun _ hx => ⟨x, a, hx, h⟩

  have st : ∀ᶠ S in clubFilter W.Total, ∀ i,
      FiniteDiagramConnected (clubFilter.sub (members W S i)).FullSubcategory :=
    clubFilter.all fun i => (clubFilter.preimage (embed W i) (fun _ h => small_members W h i)).eventually
      (m i).finiteDiagramConnected
  exact ((clubFilter.small _).and (cl.and st)).mono fun _ h =>
    ⟨h.1, fun _ y hy => h.2.1 ⟨_, y⟩ hy _ _, h.2.2⟩

variable {W} {S : Set W.Total} {pack : I → Type} {p : ∀ i, pack i → W.Obj i}

structure Spans (S : Set W.Total) (p : ∀ i, pack i → W.Obj i) : Prop where
  mem {i} (x) : (⟨i, p i x⟩ : W.Total) ∈ S
  contains {i} (x) (h : (⟨i, x⟩ : W.Total) ∈ S) : x ∈ Set.range (p i)

lemma Spans.cart (hs : Spans S p) (h : SmallClosed W S) :
    (reindex W p).HasPrecartesianLifts := by
  intro i j f y
  obtain ⟨x, a, hx, l⟩ := h.closed f _ (hs.mem y)
  obtain ⟨x, rfl⟩ := hs.contains _ hx
  exact ⟨x, a, fun _ => l _⟩

lemma Spans.asph (hs : Spans S p) (h : SmallClosed W S) (i) :
    Aspheric ((reindex W p).FiberCat i) := by
  let ι : ((reindex W p).FiberCat i) ⥤ (clubFilter.sub (members W S i)).FullSubcategory := {
    obj x := ⟨⟨p i x.val⟩, hs.mem _⟩
    map f := ⟨f⟩
    map_id _ := rfl
    map_comp _ _ := rfl
  }
  have : ι.IsEquivalence := {
    faithful := ⟨fun he => congrArg (fun k => k.hom) he⟩
    full := ⟨fun f => ⟨f.hom, rfl⟩⟩
    essSurj := ⟨by
      rintro ⟨⟨x⟩, hx⟩
      obtain ⟨x, rfl⟩ := hs.contains x hx
      exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩
  }
  have m :=
    (ZigzagEquivalence.equivalence ι).finiteDiagramConnected.mpr (h.finiteDiagramConnected i)
  have := m.nonempty
  exact Aspheric.of_finite (fun _ _ _ => m.zigzag)

lemma contract (cart : W.HasPrecartesianLifts) (m : ∀ i, DiagramConnected (W.FiberCat i))
    (stock : ∀ V : SmallDisplayed I, V.HasPrecartesianLifts →
      (∀ i, Aspheric (V.FiberCat i)) → ZigzagEquivalence (W.restrictSection V.fst))
    {L : Type} (d : L → K ⥤ W.FunctorLift (𝟭 I)) :
    ∃ z, ∀ l, Zigzag ((const K).obj z) (d l) := by
  obtain ⟨S, h, inside⟩ :=
    ((smallClosed W cart m).and (clubFilter.all fun l => clubFilter.all fun k =>
    clubFilter.all fun i => clubFilter.mem (⟨i, ((d l).obj k).obj i⟩ : W.Total))).exists
  have := small_members W h.small
  let pack (i) := L × K ⊕ Shrink.{0} (members W S i)
  let p : ∀ i, pack i → W.Obj i := fun _ =>
    Sum.elim (fun a => ((d a.1).obj a.2).obj _)
      (fun s => ((equivShrink _).symm s).val.val)
  have spans : Spans S p := by
    constructor
    · rintro i (⟨l,k⟩|s)
      · exact inside l k i
      · exact ((equivShrink _).symm s).property
    · intro i x hx
      obtain ⟨s, e⟩ := (equivShrink.{0} (members W S i)).symm.surjective ⟨⟨x⟩, hx⟩
      exact ⟨Sum.inr s, congrArg (fun z => z.val.val) e⟩
  obtain ⟨z, e⟩ := (stock _ (spans.cart h) (spans.asph h)).surj (inclusionLift W p)
  refine ⟨z, fun l => ?_⟩

  let test : K ⥤ (reindex W p).FunctorLift (𝟭 I) := {
    obj k := {
      obj _ := Sum.inl (l, k)
      map := ((d l).obj k).map
      map_id := ((d l).obj k).map_id
      map_comp := ((d l).obj k).map_comp
    }
    map f := {
      app := ((d l).map f).app
      natural := ((d l).map f).natural
    }
    map_id k := FunctorLift.hom_ext fun i => congrArg (fun α => α.app i) ((d l).map_id k)
    map_comp f g := FunctorLift.hom_ext fun i => congrArg (fun α => α.app i) ((d l).map_comp f g)
  }
  rw [← FunctorLift.restrictFamily_restrictSection test]
  exact zigzag_obj_of_zigzag (FunctorLift.restrictFamily test) e

end SmallSubcategory

theorem diagramConnected_sections (cart : W.HasPrecartesianLifts)
    (m : ∀ i, DiagramConnected (W.FiberCat i))
    (stock : ∀ V : SmallDisplayed I, V.HasPrecartesianLifts →
      (∀ i, Aspheric (V.FiberCat i)) → ZigzagEquivalence (W.restrictSection V.fst)) :
    DiagramConnected (W.FunctorLift (𝟭 I)) where
  nonempty := by
    obtain ⟨z, _⟩ := SmallSubcategory.contract (K := I) cart m stock Empty.elim
    exact ⟨z⟩
  zigzag x y := by
    obtain ⟨z, h⟩ := SmallSubcategory.contract cart m stock (fun b : Bool => if b then x else y)
    exact (h true).symm.trans (h false)

end

end OAI.CategoryTheory.DG.Displayed
