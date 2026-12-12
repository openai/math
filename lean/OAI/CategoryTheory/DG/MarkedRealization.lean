import OAI.CategoryTheory.DG.MarkedDiagram
import OAI.CategoryTheory.DG.SubsetProbe

/-!
The realization of marked diagrams as split diagrams is fully faithful.
-/

/-! ## Realization as a `SplitDiagram` -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

universe w
open MonoidalCategory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {J : Type u'} [Category.{v'} J] {s : MarkedSlots J} {x y z : J}

namespace MarkedSlots
variable (s)

abbrev proj {a b : Set (s.Cell x)} (h : b ⊆ a) :
    (⟨x, a⟩ : SlotSubset s) ⟶ ⟨x, b⟩ :=
  SlotSubset.proj _ _ h

def subsetIndex (x : J) : SubsetIndex (s.Cell x) ⥤ SlotSubset s where
  obj a := ⟨x, a.val⟩
  map f := s.proj f.sub
  map_id _ := rfl
  map_comp _ _ := (SlotSubset.Hom.ext (SlotSubset.proj_comp_base ..) (SlotSubset.proj_comp_domain ..)).symm

def subsetProbe (x : J) : SubsetProbe (s.Cell x) (SlotSubset s) where
  functor := s.subsetIndex x
  preservesSlots := PreservesSlots.of_slotMap _ (fun _ => Equiv.refl _)
    (fun f i j => (SlotSubset.slotMap_proj_iff ..).trans (SubsetIndex.slotMap_eq f i j).symm)
    (fun _ _ => SlotSubset.projects_proj ..)

variable {a b t : Set (s.Cell x)}

theorem cuts_iff (h : a ⊆ t) (k : b ⊆ t) :
    Cuts (s.proj h) (s.proj k) ↔ DisjointUnion t a b :=
  (s.subsetProbe x).cuts_iff h k

theorem cuts (p : DisjointUnion t a b) :
    Cuts (s.proj p.left_sub) (s.proj p.right_sub) := (s.cuts_iff ..).mpr p

theorem disjointUnion {p : (⟨x, t⟩ : SlotSubset s) ⟶ ⟨x, a⟩} {q : (⟨x, t⟩ : SlotSubset s) ⟶ ⟨x, b⟩}
    (h : Cuts p q) : DisjointUnion t a b := by
  obtain ⟨_, hp⟩ := h.fst
  obtain ⟨_, hq⟩ := h.snd
  exact (s.cuts_iff hp hq).mp h

theorem proj_base_eq {a b : SlotSubset s} {p : a ⟶ b} (h : Projects p) :
    a.base = b.base := by cases h; rfl

theorem blank (x : J) : IsEmpty (Slot (⟨x,∅⟩ : SlotSubset s)) := (SlotSubset.blank_iff _).mpr rfl

end MarkedSlots

namespace MarkedDiagram
variable (A : MarkedDiagram s C)

private def value (u : SlotSubset s) := (A.pointedDiagram u.base).subsetDiagram.obj u.subset

private def unit (u : SlotSubset s) (hu : IsEmpty (Slot u)) : A.value u ≅ 𝟙_ C := by
  obtain ⟨x, t⟩ := u
  obtain rfl : t = ∅ := (SlotSubset.blank_iff _).mp hu
  exact (A.pointedDiagram x).subsetDiagram.unit

private def split {u v w : SlotSubset s} {p : u ⟶ v} {q : u ⟶ w}
    (c : Cuts p q) : A.value u ⟶ A.value v ⊗ A.value w := by
  rcases u with ⟨x, t⟩
  rcases v with ⟨y, a⟩
  rcases w with ⟨z, b⟩
  obtain rfl : x = y := s.proj_base_eq c.fst
  obtain rfl : x = z := s.proj_base_eq c.snd
  exact (A.pointedDiagram x).subsetDiagram.decompose (s.disjointUnion c)

def splitDiagram : SplitDiagram (SlotSubset s) C where
  obj u := (A.pointedDiagram u.base).subsetDiagram.obj u.subset
  unit h := A.unit _ h
  split c := A.split c
  map {u v} {f} hf := A.activeCatMap (X := ⟨u⟩) (Y := ⟨v⟩) ⟨f, hf⟩
  map_id u := A.activeCatMap_id ⟨u⟩
  map_comp hf hg := A.activeCatMap_comp ⟨_, hf⟩ ⟨_, hg⟩
  unit_natural := by
    rintro ⟨x, a⟩ ⟨y, b⟩ f hf h k
    obtain rfl : a = ∅ := (SlotSubset.blank_iff _).mp h
    obtain rfl : b = ∅ := (SlotSubset.blank_iff _).mp k
    exact A.activeCatMap_unit (x := x) (y := y) ⟨f, hf⟩
  natural := by
    rintro ⟨x, a⟩ ⟨y, b⟩ _ _ _ _ h l r _ _ _ _ cx cy hf hl hr el er
    obtain ⟨_, hp⟩ := cx.fst
    obtain ⟨_, hq⟩ := cx.snd
    obtain ⟨_, hp'⟩ := cy.fst
    obtain ⟨_, hq'⟩ := cy.snd
    exact A.activeCatMap_apart (s.disjointUnion cx) (s.disjointUnion cy)
      ⟨h, hf⟩ ⟨l, hl⟩ ⟨r, hr⟩ el er
  flip := by
    rintro ⟨x, t⟩ _ _ _ _ c
    cases c.fst
    cases c.snd
    exact (A.pointedDiagram x).subsetDiagram.decompose_flip (s.disjointUnion c)
  cons := by
    rintro ⟨x, t⟩ _ _ _ c _ he
    obtain ⟨a, _⟩ := c.fst
    obtain rfl : a = ∅ := (SlotSubset.blank_iff _).mp he
    exact (A.pointedDiagram x).subsetDiagram.decompose_emptyLeft t
  coassoc := by
    rintro ⟨x, t⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ d e f g _ _ _
    cases f.fst
    cases f.snd
    cases g.snd
    cases d.fst
    cases d.snd
    exact (A.pointedDiagram x).subsetDiagram.decompose_coassoc (s.disjointUnion f)
      (s.disjointUnion g)
      (s.disjointUnion d) (s.disjointUnion e)

theorem splitDiagram_map (f : MarkedArrow s x y) {a b} (e : f.scope b = a) :
    A.splitDiagram.activeCat.map (f.activeMap e) = (A.send f).map ((A.send_scope ..).trans e) :=
  A.activeCatMap_arr f e

theorem splitDiagram_full (f : x ⟶ y) {a b} (e : s.preimage f b = a) :
    A.splitDiagram.activeCat.map (SlotSubset.exactActive
      (x := s.slotActiveCat x a) (y := s.slotActiveCat y b) f e) =
      (A.map f).supportMap.map ((A.over f _).trans e) := by
  have h := A.splitDiagram_map (MarkedArrow.full s f) ((MarkedArrow.full_scope ..).trans e)
  simp only [A.send_full] at h
  exact h

theorem Strong.splitDiagram_split {A : MarkedDiagram s C} (h : A.Strong)
    {u v w : SlotSubset s} {p : u ⟶ v} {q : u ⟶ w} (c : Cuts p q) :
    IsIso (A.splitDiagram.split c) := by
  obtain ⟨x, t⟩ := u
  cases c.fst
  cases c.snd
  exact h x (s.disjointUnion c)

variable {A} {B : MarkedDiagram s C}

def Hom.splitDiagram (F : A ⟶ B) : A.splitDiagram ⟶ B.splitDiagram where
  app u := (F.subsetDiagram u.base).app u.subset
  natural {u v f} hf := F.activeCatMap_comm (X := ⟨u⟩) (Y := ⟨v⟩) ⟨f, hf⟩
  unit := by
    rintro ⟨x, a⟩ h
    obtain rfl : a = ∅ := (SlotSubset.blank_iff _).mp h
    exact (F.subsetDiagram x).unit
  split := by
    rintro ⟨x, t⟩ _ _ _ _ c
    cases c.fst
    cases c.snd
    exact (F.subsetDiagram x).decompose (s.disjointUnion c)

@[reassoc]
theorem Hom.splitDiagram_singleton (F : A ⟶ B) (x : J) (i) :
    F.splitDiagram.app ⟨x, {i}⟩ ≫ ((B.pointedDiagram x).singletonIso i).hom =
      ((A.pointedDiagram x).singletonIso i).hom ≫ F.singleton x i :=
  ((F.atPointedDiagram x).singletonIso_singletonMap (F.straight x) i).symm

variable (s C) in
/-- Realization functor. -/
def realize : MarkedDiagram s C ⥤ SplitDiagram (SlotSubset s) C where
  obj A := A.splitDiagram
  map F := F.splitDiagram
  map_id A := by
    refine SplitDiagram.Hom.ext ?_
    funext u
    exact congrArg (fun g => g.app u.subset) (Hom.subsetDiagram_id A u.base)
  map_comp F G := by
    refine SplitDiagram.Hom.ext ?_
    funext u
    exact congrArg (fun g => g.app u.subset) (Hom.subsetDiagram_comp F G u.base)

theorem splitDiagram_injective : Function.Injective (fun F : A ⟶ B => F.splitDiagram) := by
  intro F G h
  apply Hom.ext
  intro x
  apply PointedMap.ext
  have k : F.subsetDiagram x = G.subsetDiagram x := by
    apply SubsetDiagram.Hom.ext
    funext t
    exact congrArg (fun f => f.app ⟨x, t⟩) h
  simpa only [Hom.subsetDiagram, SupportMap.ofHom_hom] using congrArg SupportMap.ofHom k

section
variable (f : A.splitDiagram ⟶ B.splitDiagram)

private def inverseAt (x : J) :
    (A.pointedDiagram x).subsetDiagram ⟶ (B.pointedDiagram x).subsetDiagram where
  app t := f.app ⟨x, t⟩
  unit := f.unit (s.blank x)
  split p := by
    rw [← SubsetDiagram.decompose_parts, ← SubsetDiagram.decompose_parts]
    exact f.split (s.cuts p.toDisjointUnion)

private theorem inverseHom_comm (g : MarkedArrow s x y) :
    (A.send g).comp (SupportMap.ofHom (inverseAt f y)) =
      (SupportMap.ofHom (inverseAt f x)).comp (B.send g) := by
  apply SupportMap.ext_act
  intro F a
  rw [SupportMap.comp_act, SupportMap.comp_act, SupportMap.ofHom_act, SupportMap.ofHom_act]
  apply LaxLabels.Input.ext
  intro b
  rw [LaxLabels.Input.push_get,
    ← SupportMap.map_eval (A.send g) (A.send_scope g b),
    ← SupportMap.map_eval (B.send g) (B.send_scope g b), LaxLabels.Input.push_get,
    ← LaxLabels.map_comp, ← LaxLabels.map_comp,
    ← A.splitDiagram_map g rfl, ← B.splitDiagram_map g rfl]
  exact congrArg (fun k => F.map k _) (f.natural (g.activeMap (b := b) rfl).active)

/-- Preimage on morphisms. -/
def inverseHom : A ⟶ B where
  atPointedDiagram x := {
    supportMap := .ofHom (inverseAt f x)
    support_marked := fun _ h => h
    fill_comm := fun m hm => by
      simpa only [send_omitMarked] using! inverseHom_comm f (MarkedArrow.omitMarked s x m hm)
  }
  straight _ := SupportMap.ofHom_preservesSupport _
  natural g := PointedMap.ext (by simpa only [send_full] using! inverseHom_comm f (MarkedArrow.full s g))

theorem splitDiagram_inverseHom : (inverseHom f).splitDiagram = f := by
  apply SplitDiagram.Hom.ext
  funext u
  exact congrArg (fun g => g.app u.subset) (SupportMap.hom_ofHom (inverseAt f u.base))

end

variable (s C) in
def fullyFaithful : (realize C s).FullyFaithful where
  preimage := inverseHom
  map_preimage := splitDiagram_inverseHom
  preimage_map _ := splitDiagram_injective (splitDiagram_inverseHom _)

end MarkedDiagram

namespace SplitDiagram

variable (X : SplitDiagram (SlotSubset s) C)

private abbrev subsetDiagram (x : J) := (s.subsetProbe x).subsetDiagram X

private def sendMarkedArrow (f : MarkedArrow s x y) :
    SupportMap (X.subsetDiagram x) (X.subsetDiagram y) :=
  SupportMap.ofMaps f.scope (fun e => X.activeCat.map (f.activeMap e))
    f.scope_empty f.disjointUnion
    (X.unit_natural _ (s.blank x) (s.blank y))
    (fun {t a b} p => by
      rw [SubsetProbe.apart, SubsetProbe.apart]
      exact X.natural (s.cuts (f.disjointUnion p)) (s.cuts p)
        (f.activeMap rfl).active (f.activeMap rfl).active (f.activeMap rfl).active
        ((f.square_iff ..).mpr ⟨rfl, rfl⟩) ((f.square_iff ..).mpr ⟨rfl, rfl⟩))

private theorem sendMarkedArrow_scope (f : MarkedArrow s x y) (b) :
    (X.sendMarkedArrow f).support b = f.scope b := rfl

private theorem sendMarkedArrow_map (f : MarkedArrow s x y) {a b} (e : f.scope b = a) :
    (X.sendMarkedArrow f).map ((X.sendMarkedArrow_scope ..).trans e) =
      X.activeCat.map (f.activeMap e) := by
  subst a
  exact SupportedMap.atSupport_rfl _

private theorem sendMarkedArrow_local
    {f g : MarkedArrow s x y} (h : f.base = g.base) {b} (e : f.scope b = g.scope b) :
    (X.sendMarkedArrow f).component b = (X.sendMarkedArrow g).component b := by
  rw [← SupportMap.map_eq_iff ((X.sendMarkedArrow_scope ..).trans e) (X.sendMarkedArrow_scope g b)]
  rw [X.sendMarkedArrow_map f e, X.sendMarkedArrow_map g rfl]
  exact congrArg X.activeCat.map (SlotSubset.activeCat_ext h)

private theorem sendMarkedArrow_id (x : J) :
    X.sendMarkedArrow (MarkedArrow.full s (𝟙 x)) = .id _ := by
  let f := MarkedArrow.full s (𝟙 x)
  apply SupportMap.ext
  intro t
  have e : f.scope t = t := (MarkedArrow.full_scope ..).trans (s.preimage_id _)
  rw [← SupportMap.map_eq_iff ((X.sendMarkedArrow_scope ..).trans e) (SupportMap.support_id t)]
  rw [SupportMap.map_id, X.sendMarkedArrow_map f e,
      (SlotSubset.activeCat_ext (g := 𝟙 _) (f := f.activeMap e) rfl), X.activeCat.map_id]
  rfl

private theorem sendMarkedArrow_comp (f : MarkedArrow s x y) (g : MarkedArrow s y z) :
    X.sendMarkedArrow (f.comp g) = (X.sendMarkedArrow f).comp (X.sendMarkedArrow g) := by
  apply SupportMap.ext
  intro c
  have e :
      ((X.sendMarkedArrow f).comp (X.sendMarkedArrow g)).support c = f.scope (g.scope c) := rfl
  rw [← SupportMap.map_eq_iff ((X.sendMarkedArrow_scope ..).trans (f.comp_scope g c)) e]
  rw [SupportMap.map_comp _ _ (X.sendMarkedArrow_scope f (g.scope c)) (X.sendMarkedArrow_scope g c),
      X.sendMarkedArrow_map _ (f.comp_scope g c), X.sendMarkedArrow_map f rfl, X.sendMarkedArrow_map g rfl,
      ← X.activeCat.map_comp]
  exact congrArg X.activeCat.map (SlotSubset.activeCat_ext rfl)

private def markedSupportedMap (x : J) (i : s.Cell x) :=
  (X.sendMarkedArrow (MarkedArrow.omitMarked s x _ Set.Subset.rfl)).component {i}

private theorem empty_marked (x : J) (i) (hi : i ∈ s.mark x) :
    (X.markedSupportedMap x i).support = ∅ :=
  (MarkedArrow.omitMarked_scope _ _ _ _).trans (Set.sdiff_eq_empty.mpr
      (Set.singleton_subset_iff.mpr hi))

def recoverPointedDiagram (x : J) : PointedDiagram (s.mark x) C where
  factor i := X.obj ⟨x, {i}⟩
  subsetDiagram := (s.subsetProbe x).subsetDiagram X
  singletonIso _ := .refl _
  fill m h := X.sendMarkedArrow (MarkedArrow.omitMarked s x m h)
  support_fill _ _ _ := MarkedArrow.omitMarked_scope ..
  fill_empty := X.sendMarkedArrow_id x
  fill_union m hm n hn := by rw [← X.sendMarkedArrow_comp, MarkedArrow.omitMarked_union]
  localize m hm n hn t h := by
    apply X.sendMarkedArrow_local
    · rfl
    · rw [MarkedArrow.omitMarked_scope, MarkedArrow.omitMarked_scope, h]
  point i hi := (X.markedSupportedMap x i).toPoint (X.empty_marked x i hi)
  fill_singleton i hi := by
    rw [SupportedMap.ofPoint_toPoint]
    change (X.markedSupportedMap x i).post (𝟙 _) = _
    apply SupportedMap.ext_eval
    intros
    rw [SupportedMap.post_eval, LaxLabels.map_id]

private def recoverPointedMap (f : x ⟶ y) :
    PointedMap (X.recoverPointedDiagram x) (X.recoverPointedDiagram y) where
  supportMap := X.sendMarkedArrow (MarkedArrow.full s f)
  support_marked n hn := by rw [sendMarkedArrow_scope, MarkedArrow.full_scope]; exact s.preimage_marked _ hn
  fill_comm n hn := by
    have e : ∀ (m) (hm), m = s.preimage f n →
        ((X.recoverPointedDiagram x).fill m hm).comp (X.sendMarkedArrow (MarkedArrow.full s f)) =
        (X.sendMarkedArrow (MarkedArrow.full s f)).comp ((X.recoverPointedDiagram y).fill n hn) := by
      rintro m hm rfl
      change (X.sendMarkedArrow (MarkedArrow.omitMarked s x _ hm)).comp _ =
        (X.sendMarkedArrow _).comp (X.sendMarkedArrow (MarkedArrow.omitMarked s y n hn))
      rw [← sendMarkedArrow_comp, ← sendMarkedArrow_comp, MarkedArrow.exchange]
    exact e _ _ (MarkedArrow.full_scope ..)

def markedDiagram : MarkedDiagram s C where
  pointedDiagram := X.recoverPointedDiagram
  map := X.recoverPointedMap
  over _ _ := MarkedArrow.full_scope ..
  map_id x := PointedMap.ext (X.sendMarkedArrow_id x)
  map_comp f g := PointedMap.ext (by
    change X.sendMarkedArrow (MarkedArrow.full s (f ≫ g)) =
      (X.sendMarkedArrow (MarkedArrow.full s f)).comp (X.sendMarkedArrow (MarkedArrow.full s g))
    rw [← sendMarkedArrow_comp, MarkedArrow.full_comp])

private theorem send_markedDiagram (f : MarkedArrow s x y) :
    X.markedDiagram.send f = X.sendMarkedArrow f := by
  change (X.sendMarkedArrow (MarkedArrow.omitMarked s x f.omitted f.marked)).comp
    (X.sendMarkedArrow (MarkedArrow.full s f.base)) = _
  rw [← sendMarkedArrow_comp, MarkedArrow.factor]

theorem strong_markedDiagram
    (h : ∀ {u v w : SlotSubset s} {p : u ⟶ v} {q : u ⟶ w} (c : Cuts p q),
      IsIso (X.split c)) :
    X.markedDiagram.Strong := by
  intro x t a b p
  change IsIso (((s.subsetProbe x).subsetDiagram X).decompose p)
  rw [SubsetProbe.apart]
  exact h _

end SplitDiagram

theorem SplitDiagram.ext_structure [HasProjections J] {X Y : SplitDiagram J C}
    (obj : X.obj = Y.obj)
    (map : ∀ {x y : J} {f : x ⟶ y} (hf : Active f), HEq (X.map hf) (Y.map hf))
    (unit : ∀ {x : J} (hx), HEq (X.unit (x := x) hx) (Y.unit hx))
    (split : ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q),
       HEq (X.split c) (Y.split c)) : X = Y := by
  cases X
  cases Y
  cases obj
  congr
  · funext x y f hf; exact eq_of_heq (map hf)
  · funext x hx; exact eq_of_heq (unit hx)
  · funext x a b p q c; exact eq_of_heq (split c)

theorem SplitDiagram.splitDiagram_markedDiagram (X : SplitDiagram (SlotSubset s) C) :
    X.markedDiagram.splitDiagram = X := by
  refine ext_structure rfl ?_ ?_ ?_
  · intro x y f hf
    apply heq_of_eq
    let h : (⟨x⟩ : ActiveCat (SlotSubset s)) ⟶ ⟨y⟩ := ⟨f, hf⟩
    change X.markedDiagram.activeCatMap h = X.activeCat.map h
    have e := X.sendMarkedArrow_map _ (MarkedArrow.canonical_scope h)
    rw [MarkedArrow.canonical_activeMap] at e
    unfold MarkedDiagram.activeCatMap
    simpa only [X.send_markedDiagram] using! e
  · rintro ⟨x, t⟩ hx
    obtain rfl : t = ∅ := (SlotSubset.blank_iff _).mp hx
    rfl
  · rintro ⟨x, t⟩ _ _ _ _ c
    cases c.fst
    cases c.snd
    exact heq_of_eq ((s.subsetProbe x).apart X (s.disjointUnion c))

namespace MarkedDiagram

universe v'' u''
variable {K : Type u''} [Category.{v''} K]

/-- Realization commutes with pullback. -/
theorem splitDiagram_pull (A : MarkedDiagram s C) (p : K ⥤ J) :
    (A.pull p).splitDiagram = (s.preservesSlots_send p).pullObj A.splitDiagram := by
  refine SplitDiagram.ext_structure rfl ?_ ?_ ?_
  · intros; rfl
  · rintro ⟨x, t⟩ hx
    obtain rfl : t = ∅ := (SlotSubset.blank_iff _).mp hx
    rfl
  · rintro ⟨x, t⟩ _ _ _ _ c
    cases c.fst
    cases c.snd
    rfl

theorem splitDiagram_app_eqToHom [HasProjections J]
    {X Y : SplitDiagram J C} (e : X = Y) (x) :
    (eqToHom e).app x = eqToHom (congrArg (fun X => X.obj x) e) := by
  cases e; rfl

end MarkedDiagram

namespace PointedMap

variable {I : Type} [Finite I] {α : Set I} {a b : PointedDiagram α C}

theorem exists_inverse (ha : a.Strong) (hb : b.Strong)
    (f : PointedMap a b) (hf : f.PreservesSupport)
    (h : ∀ i, IsIso (f.singletonMap hf i)) :
    ∃ g : PointedMap b a, g.PreservesSupport ∧ f.comp g = id a ∧ g.comp f = id b := by
  have p (i) (hi : i ∈ α) : b.point i hi ≫ inv (f.singletonMap hf i) = a.point i hi := by
    rw [← point_singletonMap f hf i hi, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨lift ha _ p, lift_preservesSupport ha _ p, ?_, ?_⟩
  · apply preservesSupport_ext ha (hf.comp (lift_preservesSupport ha _ p)) preservesSupport_id
    intro i
    rw [singletonMap_comp _ _ hf (lift_preservesSupport ha _ p), singletonMap_lift, singletonMap_id,
        IsIso.hom_inv_id]
  · apply preservesSupport_ext hb ((lift_preservesSupport ha _ p).comp hf) preservesSupport_id
    intro i
    rw [singletonMap_comp _ _ (lift_preservesSupport ha _ p) hf, singletonMap_lift, singletonMap_id,
        IsIso.inv_hom_id]

end PointedMap

namespace MarkedDiagram
variable {A B : MarkedDiagram s C}

variable (s C) in
/-- Evaluation on a letter. -/
def eval (x : J) (i : s.Cell x) : MarkedDiagram s C ⥤ C where
  obj A := (A.pointedDiagram x).factor i
  map f := f.singleton x i
  map_id _ := singleton_id ..
  map_comp _ _ := singleton_comp ..

theorem isIso_iff (hA : A.Strong) (hB : B.Strong) (f : A ⟶ B) :
    IsIso f ↔ ∀ x i, IsIso (f.singleton x i) := by
  constructor
  · intro h x i
    exact inferInstanceAs (IsIso ((eval C s x i).map f))
  intro h
  choose g hg r l using fun x =>
    PointedMap.exists_inverse (hA x) (hB x) (f.atPointedDiagram x) (f.straight x) (h x)
  let G : B ⟶ A := {
    atPointedDiagram := g
    straight := hg
    natural := by
      intro x y t
      calc
        _ = ((g x).comp ((A.map t).comp (f.atPointedDiagram y))).comp (g y) := by
          rw [f.natural, ← PointedMap.assoc (g x), l, PointedMap.id_comp]
        _ = _ := by rw [PointedMap.assoc, PointedMap.assoc, r, PointedMap.comp_id]
  }
  exact ⟨G, Hom.ext r, Hom.ext l⟩

end MarkedDiagram

namespace MarkedSlots
variable (s)

def fullAt (f : x ⟶ y) (j) {a} (h : s.preimage f {j} = a) :
    s.slotActiveCat x a ⟶ s.slotActiveCat y {j} :=
  SlotSubset.exactActive f h

end MarkedSlots

namespace MarkedDiagram
variable (A : MarkedDiagram s C)

theorem op_scope (f : x ⟶ y) (j) :
    ((A.map f).op j).support = s.preimage f {j} := A.over f _

/-- Read the single-letter operation map. -/
theorem splitDiagram_fullAt (f : x ⟶ y) (j) {a} (h : s.preimage f {j} = a) :
    A.splitDiagram.activeCat.map (s.fullAt f j h) ≫ ((A.pointedDiagram y).singletonIso j).hom =
      ((A.map f).op j).atSupport ((A.op_scope f j).trans h) := by
  apply SubsetDiagram.ext_eval
  intro F t
  rw [← SupportedMap.eval_atSupport, MarkedSlots.fullAt, A.splitDiagram_full, LaxLabels.map_comp,
      SupportMap.map_eval, PointedMap.op, SupportMap.substitute_eval]
  rfl

theorem op_splitDiagram (f : x ⟶ y) (j) {a} (h : s.preimage f {j} = a) :
    (A.map f).op j = ⟨a, A.splitDiagram.activeCat.map (s.fullAt f j h) ≫
        ((A.pointedDiagram y).singletonIso j).hom⟩ :=
  SupportedMap.ext ((A.op_scope f j).trans h) (A.splitDiagram_fullAt f j h).symm

end MarkedDiagram

namespace SplitDiagram
variable (X : SplitDiagram (SlotSubset s) C)

theorem markedDiagram_splitDiagram_map {x y : ActiveCat (SlotSubset s)} (f : x ⟶ y) :
    X.markedDiagram.splitDiagram.activeCat.map f = X.activeCat.map f := by
  have h : HEq (X.markedDiagram.splitDiagram.activeCat.map f) (X.activeCat.map f) := by rw [splitDiagram_markedDiagram]
  exact eq_of_heq h

theorem markedDiagram_op (f : x ⟶ y) (j) {a} (h : s.preimage f {j} = a) :
    (X.markedDiagram.map f).op j = ⟨a, X.activeCat.map (s.fullAt f j h)⟩ := by
  rw [X.markedDiagram.op_splitDiagram f j h]
  rw [markedDiagram_splitDiagram_map]
  exact congrArg (SupportedMap.mk _) (Category.comp_id _)

end SplitDiagram

end

end OAI.CategoryTheory.DG
