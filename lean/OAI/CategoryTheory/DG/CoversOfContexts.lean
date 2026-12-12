import OAI.CategoryTheory.DG.ActiveInclusions
import OAI.CategoryTheory.DG.ChainSubdivision
import OAI.CategoryTheory.DG.NullarySlices
import OAI.CategoryTheory.DG.PrismReflector

/-!
Covers lift to marked contexts and their active subcategories. They give initiality on nullary
objects and equivalences after localization.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {u : I ⥤ J}

/-- Pointed deformation to a full subcategory. -/
lemma HomotopyFinal.of_deformation (u : I ⥤ J) [u.Full] [u.Faithful]
    {v : J ⥤ I} (α : 𝟭 J ⟶ v ⋙ u) : HomotopyFinal u := by
  rw [homotopyFinal_iff]
  intro Y
  obtain ⟨β, w⟩ : ∃ β : 𝟭 I ⟶ u ⋙ v, whiskerRight β u = whiskerLeft u α :=
    ((whiskeringRight I I J).obj u).map_surjective _
  refine PreservesHocolim.inv _ v _ (ho (whiskerRight α Y)) ?_ ?_
  · rw [res_ho]
    change HocolimEquiv (u ⋙ v) (Y := u ⋙ Y) (ho (whiskerRight (whiskerLeft u α) Y))
    rw [← w]
    simpa only [id_comp] using! HocolimEquiv.mate (PreservesHocolim.id (u ⋙ Y)) β
  · simpa only [id_comp] using! HocolimEquiv.mate (PreservesHocolim.id Y) α

lemma fiberTest_faithful (u : I ⥤ J) (j : J) : (fiberTest u j).Faithful where
  map_injective e := Fiber.hom_ext (congrArg (fun f => f.left) e)

lemma fiberTest_full (u : I ⥤ J) (j : J) : (fiberTest u j).Full where
  map_surjective {x y} f := by
    have : SameEdge (u.map f.left) (𝟙 j) :=
      ⟨x.2, y.2, by rw [comp_id]; exact CostructuredArrow.w f⟩
    exact ⟨⟨_, this.lift⟩, CostructuredArrow.hom_ext _ _ rfl⟩

/-- Deform the comma into the fiber and towards a point. -/
lemma AsphericCover.of_anchor
    (h : ∀ j, ∃ (A : CostructuredArrow u j ⥤ u.Fiber j) (x : u.Fiber j),
      Nonempty (𝟭 _ ⟶ A ⋙ fiberTest u j) ∧
      Nonempty ((const _).obj x ⟶ A)) :
    AsphericCover u := by
  have hf (j : J) : HomotopyFinal (fiberTest u j) := by
    obtain ⟨A, _, ⟨η⟩, _⟩ := h j
    have := fiberTest_full u j
    have := fiberTest_faithful u j
    exact .of_deformation _ η
  refine ⟨fun _ {j} f => hf j (CostructuredArrow.mk f), fun j => ?_⟩
  obtain ⟨A, x, ⟨η⟩, ⟨α⟩⟩ := h j
  let w := fiberTest u j
  rw [(hf j).aspheric_iff]
  exact Aspheric.zigzag ((Zigzag.of_hom η).trans
    (Zigzag.of_hom ((constComp _ x w).inv ≫ whiskerRight α w)).symm)

lemma HasUniversalLift.covers (h : HasUniversalLift u) : AsphericCover u := by
  apply AsphericCover.of_anchor
  intro j
  obtain ⟨i, rfl, b⟩ := h j
  let j := u.obj i
  let x : u.Fiber j := ⟨i, rfl⟩
  refine ⟨(const _).obj x, x, ?_, ⟨𝟙 _⟩⟩
  choose k hk using fun s : CostructuredArrow u j => (b s.left).2 s.hom
  have e (s) : u.map (k s) ≫ eqToHom x.2 = s.hom :=
    (comp_id _).trans (hk s)
  suffices Nonempty (𝟭 _ ⟶ (const _).obj ((fiberTest u j).obj x)) from
    this.map (fun α => α ≫ (constComp _ x _).inv)
  exact ⟨{
    app s := CostructuredArrow.homMk (k s) (e s)
    naturality := fun s t f => by
      erw [const_obj_map, comp_id]
      apply CostructuredArrow.hom_ext
      change f.left ≫ k t = k s
      apply (b s.left).1
      dsimp only at hk ⊢
      erw [u.map_comp, hk, hk, CostructuredArrow.w] }⟩

lemma UnmarkedSlots.covers_activeCat (J : Type) [SmallCategory J] [HasProjections J] :
    AsphericCover (UnmarkedSlots.activeCat J) :=
  (UnmarkedSlots.universalLift_activeCat J).covers

namespace SimplexChain

def toFiber (j : J) :
    CostructuredArrow (last J) j ⥤ (last J).Fiber j where
  obj s := ⟨snoc s.left s.hom, rfl⟩
  map f := ⟨snocMap f.left (CostructuredArrow.w f),
    SameEdge.lift (.of_eq (last_snocMap ..))⟩
  map_id s := Fiber.hom_ext (snocMap_id (CostructuredArrow.w (𝟙 s)))
  map_comp f g := Fiber.hom_ext (snocMap_comp _ _
    (CostructuredArrow.w f) (CostructuredArrow.w g)).symm

lemma covers_last (J : Type) [SmallCategory J] : AsphericCover (last J) := by
  apply AsphericCover.of_anchor
  intro j
  refine ⟨toFiber j, ⟨single j, rfl⟩, ?_, ?_⟩
  · exact ⟨{
      app s := CostructuredArrow.homMk (start s.left s.hom)
        ((comp_id _).trans (last_start s.hom))
      naturality := fun _ _ f => CostructuredArrow.hom_ext _ _
        (start_snocMap f.left (CostructuredArrow.w f)).symm }⟩
  · exact ⟨{
      app s := ⟨lastVertex s.left s.hom, SameEdge.lift (.of_eq (last_lastVertex _))⟩
      naturality := fun _ _ f => Fiber.hom_ext ((id_comp _).trans
        (lastVertex_snocMap f.left (CostructuredArrow.w f)).symm) }⟩

end SimplexChain

end

end OAI.CategoryTheory.DG

/-! Cover localization gives a `LocalDiagramEquiv` for verticals (and for any marking containing
verticals by pullback). -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

variable {I J : Type} [SmallCategory I] [SmallCategory J] {u : I ⥤ J}
  (C : Type u) [Category.{v} C] [Relative C]

open PrismAction

namespace AsphericCover

variable [ExtendsLeft C] [PointwiseConservative C] [Finality C] [FlatSections C]

lemma localDiagramEquiv_trivialAction (h : AsphericCover u) :
    LocalDiagramEquiv C (verticals u) (trivialAction J).entries u where
  pre _ := inverts_verticals u _
  ff _ _ := h.ff _ _
  ess_surj hX := by
    obtain ⟨Y, f, hf⟩ := h.descend hX
    exact ⟨Y, f, (isLocal_trivialAction Y).inverts, hf⟩

variable [Saturated C]

lemma localDiagramEquiv (h : AsphericCover u)
    {W : MorphismProperty I} {V : MorphismProperty J}
    (v : ∀ {X : I ⥤ C}, Inverts W X → Inverts (verticals u) X)
    (inv : ∀ {Y : J ⥤ C}, Inverts W (u ⋙ Y) ↔ Inverts V Y) :
    LocalDiagramEquiv C W V u :=
  (h.localDiagramEquiv_trivialAction C).narrow v (fun _ => (isLocal_trivialAction _).inverts)
    (fun _ => inv)

/-- Any marking containing identities. -/
lemma localDiagramEquiv_inverseImage (h : AsphericCover u)
    (V : MorphismProperty J) (id : ∀ j, V (𝟙 j)) :
    LocalDiagramEquiv C (V.inverseImage u) V u := by
  refine h.localDiagramEquiv C ?_ (h.inverts_iff V _)
  have hid {i j : J} (e : i = j) : V (eqToHom e) := by cases e; exact id i
  rintro X hX i j f ⟨e, hf⟩
  exact hX f (show V (u.map f) from hf.symm ▸ hid e)

end AsphericCover

variable [HasProjections I] [HasProjections J]

namespace PreservesSlots
open ActiveCat
variable (h : PreservesSlots u)
include h

lemma activeCat_square :
    IsStrictPullback (embed I) h.activeCat u (embed J) where
  w := rfl
  inj e _ := ActiveCat.ext e
  surj x y e := ⟨⟨x⟩, rfl, ActiveCat.ext e⟩
  faithful e _ := ActiveCat.Hom.ext e
  full f g e := by
    have a : Active (u.map f) := e.eq.symm ▸ g.active
    have : Active f := fun s => (h.mem_live_map f s).mp (a _)
    exact ⟨⟨f, this⟩, rfl, ActiveCat.Hom.ext e.eq⟩

lemma nullary_square :
    IsStrictPullback (includeNullary I) h.nullary h.activeCat (includeNullary J) where
  w := rfl
  inj e _ := ObjectProperty.FullSubcategory.ext e
  surj x y e := by
    have p : nullaryPair J (h.activeCat.obj x) := e.symm ▸ y.property
    exact ⟨⟨x, ⟨fun s => (show IsEmpty _ from p).false (h.equivalence _ s)⟩⟩,
      rfl, ObjectProperty.FullSubcategory.ext e⟩
  faithful e _ := ObjectProperty.hom_ext _ e
  full f _ e := ⟨⟨f⟩, rfl, ObjectProperty.hom_ext _ e.eq⟩

lemma covers_activeCat (c : AsphericCover u) : AsphericCover h.activeCat :=
  c.pull h.activeCat_square

lemma covers_nullary (c : AsphericCover h.activeCat) : AsphericCover h.nullary :=
  c.pull h.nullary_square

lemma nullaryInitial_of_covers (c : AsphericCover h.activeCat) : h.NullaryInitial :=
  (h.covers_nullary c).homotopyInitial

open Limits

variable [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [CofCategory C] [Finality C]
  [CofibrantUnit C]

lemma initialLan_of_covers (c : AsphericCover h.activeCat) (hi : AsphericNullary I)
    (hj : AsphericNullary J) :
    h.InitialLan C :=
  (h.nullaryInitial_of_covers c).initialLan hi hj

variable [FlatSections C] [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C] [LeftProper C]

lemma zigzagEquivalence_of_covers (c : AsphericCover h.activeCat) (hi : AsphericNullary I)
    (hj : AsphericNullary J) :
    ZigzagEquivalence (h.restrictFullSubcat (P := ⊤) (Q := SplitDiagram.inverts C
          (verticals h.activeCat))
      (fun Y _ => inverts_verticals h.activeCat Y.activeCat)) :=
  ((SplitPrismAction.constant J).prismExtension C h (h.initialLan_of_covers C c hi
        hj)).zigzagEquivalence
    (c.localDiagramEquiv_trivialAction C) SplitDiagram.weakEqInvariant_inverts
      (fun _ _ => isLocal_trivialAction _) le_rfl _
    (fun _ _ _ => trivial)

end PreservesSlots

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

namespace MarkedSlots
variable {I J : Type} [SmallCategory I] [SmallCategory J] (s : MarkedSlots J) {u : I ⥤ J}
open ActiveCat SlotSubset

lemma send_square (u : I ⥤ J) :
    IsStrictPullback (SlotSubset.forget (s.pull u)) (s.send u) u (SlotSubset.forget s) where
  w := rfl
  surj := by
    rintro i ⟨j, S⟩ e
    obtain rfl : u.obj i = j := e
    exact ⟨⟨i, S⟩, rfl, rfl⟩
  inj := by
    rintro ⟨i, S⟩ ⟨j, T⟩ e h
    obtain rfl : i = j := e
    obtain rfl : S = T := eq_of_heq (SlotSubset.mk.inj h).2
    rfl
  full f g e := by
    obtain ⟨b, U, sub, spent, hMarked⟩ := g
    obtain rfl : u.map f = b := e.eq
    exact ⟨⟨f, U, sub, spent, hMarked⟩, rfl, rfl⟩
  faithful e h := by
    have he := congrArg SlotSubset.Hom.domain h
    exact SlotSubset.Hom.ext e he

lemma covers_send (h : AsphericCover u) : AsphericCover (s.send u) :=
  h.pull (s.send_square u)

lemma covers_send_activeCat (h : AsphericCover u) :
    AsphericCover (s.preservesSlots_send u).activeCat :=
  (s.preservesSlots_send u).covers_activeCat (s.covers_send h)

def nullaryBase : Nullary (SlotSubset s) ⥤ J :=
  includeNullary _ ⋙ ActiveCat.embed _ ⋙ SlotSubset.forget _

lemma empty_nullary (x : Nullary (SlotSubset s)) : x.obj.underlying.subset = ∅ :=
  (SlotSubset.blank_iff _).mp x.property

def nullaryArrow {x y : Nullary (SlotSubset s)} (f : x.obj.underlying.base ⟶
      y.obj.underlying.base) :
    x ⟶ y :=
  ⟨SlotSubset.exactActive f (by rw [s.empty_nullary, s.empty_nullary]; simp [MarkedSlots.preimage])⟩

instance : s.nullaryBase.Full where
  map_surjective f := ⟨s.nullaryArrow f, rfl⟩

instance : s.nullaryBase.Faithful where
  map_injective e := ObjectProperty.hom_ext _ (SlotSubset.activeCat_ext e)

def nullaryBlank : J ⥤ Nullary (SlotSubset s) where
  obj j := ⟨⟨⟨j,∅⟩⟩, (SlotSubset.blank_iff _).mpr rfl⟩
  map f := s.nullaryArrow f
  map_id _ := s.nullaryBase.map_injective rfl
  map_comp _ _ := s.nullaryBase.map_injective rfl

lemma surjective_nullaryBlank : Function.Surjective s.nullaryBlank.obj := by
  rintro ⟨⟨⟨j, S⟩⟩, h⟩
  obtain rfl : S = ∅ := (SlotSubset.blank_iff _).mp h
  exact ⟨j, rfl⟩

lemma base_nullaryBlank : s.nullaryBase ⋙ s.nullaryBlank = 𝟭 _ := by
  refine SameEdge.functor_ext (fun {x y} f => ?_)
  obtain ⟨i, rfl⟩ := s.surjective_nullaryBlank x
  obtain ⟨j, rfl⟩ := s.surjective_nullaryBlank y
  exact .of_eq (s.nullaryBase.map_injective rfl)

def nullaryEquiv : Nullary (SlotSubset s) ≌ J :=
  .mk s.nullaryBase s.nullaryBlank (eqToIso s.base_nullaryBlank.symm) (Iso.refl _)

instance : s.nullaryBlank.IsEquivalence :=
  inferInstanceAs s.nullaryEquiv.inverse.IsEquivalence

instance : s.nullaryBase.IsEquivalence :=
  inferInstanceAs s.nullaryEquiv.functor.IsEquivalence

lemma covers_nullaryBase : AsphericCover s.nullaryBase :=
  .of_full_faithful _ fun j => ⟨s.nullaryBlank.obj j, rfl⟩

open SimplexChain Limits

def MarkedPreimage {x y : J} (T : Set (s.Cell y)) (f : x ⟶ y) : Prop :=
  s.preimage f T ⊆ s.mark x

variable {s}

lemma MarkedPreimage.preimage {x y z : J} {S : Set (s.Cell z)} {f : y ⟶ z}
    (h : s.MarkedPreimage S f) (g : x ⟶ y) : s.MarkedPreimage S (g ≫ f) := by
  rw [MarkedPreimage, s.preimage_comp]
  rintro i ⟨j, e, k⟩
  exact s.marked_preimage e (h k)

lemma markedPreimage_eqToHom {x y z : J} {S : Set (s.Cell z)}
    (e : x = y) (f : y ⟶ z) :
    s.MarkedPreimage S (eqToHom e ≫ f) ↔ s.MarkedPreimage S f := by
  cases e
  rw [eqToHom_refl, id_comp]

section
variable {y : SlotSubset s}

lemma markedPreimage_blank (a : NullaryOver y) :
    s.MarkedPreimage y.subset a.hom.underlying.base := by
  have := SlotSubset.activeCat_markedCompl a.hom
  have h := s.empty_nullary a.left
  erw [h, Set.empty_union] at this
  exact this

def MarkedPreimage.blank {x : J} {f : x ⟶ y.base} (h : s.MarkedPreimage y.subset f) :
    NullaryOver y :=
  CostructuredArrow.mk (Y := s.nullaryBlank.obj x)
    (SlotSubset.active f (Set.empty_subset _) (h.trans Set.subset_union_right))

def MarkedPreimage.blankTerminal {x : J} {f : x ⟶ y.base} (h : s.MarkedPreimage y.subset f) [Mono f]
    (t : ∀ z (g : z ⟶ y.base), s.MarkedPreimage y.subset g → ∃ p : z ⟶ x, p ≫ f = g) :
    IsTerminal h.blank := by
  let q (a : NullaryOver y) := t _ _ (markedPreimage_blank a)
  refine IsTerminal.ofUniqueHom
    (fun a => CostructuredArrow.homMk (s.nullaryArrow (q a).choose)
      (SlotSubset.activeCat_ext (q a).choose_spec)) ?_
  intro a m
  exact CostructuredArrow.hom_ext _ _ (s.nullaryBase.map_injective
    ((cancel_mono f).mp ((congrArg (fun g => g.underlying.base)
      (CostructuredArrow.w m)).trans (q a).choose_spec.symm)))

end

variable (s)

lemma terminal_chains (y : SlotSubset (s.pull (last J))) (a : NullaryOver y) :
    ∃ b : NullaryOver y, Nonempty (IsTerminal b) := by
  let p (i : Index y.base.len) := s.MarkedPreimage y.subset (y.base.tail i)
  have mono {i j} (e : i ≤ j) (h : p j) : p i := by
    have := h.preimage (y.base.edge e)
    rwa [tail, edge_comp] at this
  have iff {x} (f : x ⟶ y.base) :
      (s.pull (last J)).MarkedPreimage y.subset f ↔ p (f.map ⊤) :=
    markedPreimage_eqToHom (f.eq ⊤) _
  obtain ⟨x, f, h, t⟩ := y.base.prefix_exists p mono
    ⟨_, (iff _).mp (markedPreimage_blank a)⟩
  exact ⟨_, ⟨((iff f).mpr h).blankTerminal
    (fun z g k => t z g ((iff g).mp k))⟩⟩

lemma asphericNullary_chains : AsphericNullary (SlotSubset (s.pull (last J))) := by
  intro y
  rcases isEmpty_or_nonempty (NullaryOver y) with h | ⟨⟨a⟩⟩
  · exact .of_empty _
  · obtain ⟨_, ⟨t⟩⟩ := s.terminal_chains _ a
    exact .of_aspheric (.isTerminal t)

lemma mono_slotSubset_activeCat {x y : ActiveCat (SlotSubset s)} (f : x ⟶ y)
    [Mono f.underlying.base] :
    Mono f where
  right_cancellation _ _ e :=
    SlotSubset.activeCat_ext ((cancel_mono f.underlying.base).mp (congrArg (fun g => g.underlying.base) e))

lemma mono_chains {x y : ActiveCat (SlotSubset (s.pull (last J)))} (f : x ⟶ y) : Mono f :=
  (s.pull _).mono_slotSubset_activeCat f

end MarkedSlots

/-!
## Cofibration consequence

Any arrow on the envelope after subdivision acts by cofibration on a cofibrant
(`UnderlyingCofibrant`) `SplitDiagram`.
-/

open Limits MonoidalCategory

variable {J : Type} [SmallCategory J]

lemma MarkedSlots.preconnected_chains (s : MarkedSlots J)
    (x : SlotSubset (s.pull (SimplexChain.last J))) :
    CategoryTheory.IsPreconnected (NullaryOver x) := by
  rcases isEmpty_or_nonempty (NullaryOver x) with h | ⟨⟨a⟩⟩
  · exact isPreconnected_of_zigzag (fun i => isEmptyElim i)
  · obtain ⟨_, ⟨t⟩⟩ := s.terminal_chains _ a
    have := (Aspheric.isTerminal t).connected
    infer_instance

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [HasColimitsOfSize.{0, 0} C]

namespace SplitExtension.Initial
variable [HasProjections J] {x y : J}

lemma inclusion_unique (h : CategoryTheory.IsPreconnected (NullaryOver x))
    (a b : NullaryOver x) : inclusion C a.left a.arrow = inclusion C b.left b.arrow := by
  refine constant_of_preserves_morphisms (fun a => inclusion C a.left a.arrow) ?_ a b
  intro u v f
  rw [← NullaryOver.underlying_arrow f, inclusion_precomp C _ v.left]

lemma cof_map [HasCofFactorization C] [CofibrantUnit C]
    (h : CategoryTheory.IsPreconnected (NullaryOver x))
    {f : x ⟶ y} (hf : Active f) : cof C (map C hf) := by
  intro A B p hp
  constructor
  intro r s w
  let L (a : NullaryOver x) := inclusion C a.left a.arrow ≫ r
  have line (j : 𝟙_ C ⟶ B) :
      ∃ l, l ≫ p = j ∧ ∀ a, L a ≫ p = j → l = L a := by
    by_cases e : ∃ a, L a ≫ p = j
    · obtain ⟨a, ea⟩ := e
      exact ⟨L a, ea, fun b _ => (inclusion_unique C h a b) =≫ r⟩
    · have := CofibrantUnit.cofibrant p hp
      have q : CommSq (initial.to _) (initial.to _) p j := ⟨initial.hom_ext ..⟩
      exact ⟨q.lift, q.fac_right, fun a ea => (e ⟨a, ea⟩).elim⟩
  choose l wl el using line
  let k (d : ActiveCat.Nullary J) (t : underlying d ⟶ y) := l (inclusion C d t ≫ s)
  have rel (d d' : ActiveCat.Nullary J) (g : underlying d ⟶ underlying d') (t : underlying d' ⟶ y) :
      k d' t = k d (g ≫ t) := by unfold k; rw [inclusion_precomp C d d']
  refine ⟨⟨⟨desc C k rel, hom_ext C ?_, hom_ext C ?_⟩⟩⟩ <;> intro d t
  · rw [inclusion_map_assoc, inclusion_desc]
    apply el _ (NullaryOver.mk d t)
    unfold L
    rw [assoc, w.w, inclusion_map_assoc]
    rfl
  · rw [← assoc, inclusion_desc]; apply wl

end SplitExtension.Initial

namespace SplitDiagram.UnderlyingCofibrant
variable {C} [SymmetricCategory C] [HasCofFactorization C] [CofibrantUnit C]

lemma cof_map_of_preconnected [HasProjections J] {X : SplitDiagram J C} (n : X.UnderlyingCofibrant)
    {x y : ActiveCat J} (f : x ⟶ y) [Mono f]
    (h : CategoryTheory.IsPreconnected (NullaryOver x.underlying)) :
    cof C (X.activeCat.map f) := by
  have i : IsInitial (SplitExtension.Initial.diagram C J) := SplitExtension.Initial.isInitial
  exact Insertion.cof_map
    (i := (forget J C).map (i.to X)) (n.from i _) f
    (SplitExtension.Initial.cof_map C h f.active)

lemma cof_map_on_chains {s : MarkedSlots J}
    {X : SplitDiagram (SlotSubset (s.pull (SimplexChain.last J))) C}
    (n : X.UnderlyingCofibrant)
    {x y : SlotSubset (s.pull (SimplexChain.last J))} {f : x ⟶ y} (hf : Active f) :
    cof C (X.map hf) := by
  let g : (⟨x⟩ : ActiveCat _) ⟶ ⟨y⟩ := ⟨f, hf⟩
  have := s.mono_chains g
  exact n.cof_map_of_preconnected g (s.preconnected_chains x)

end SplitDiagram.UnderlyingCofibrant

end

end OAI.CategoryTheory.DG
