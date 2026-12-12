import OAI.CategoryTheory.DG.DerivedSplitExtension
import OAI.CategoryTheory.DG.PrismReflection

/-!
A prism extension lifts reflection to split diagrams and compares restriction with extension.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open SplitDiagram PrismAction

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  [HasProjections J] [HasProjections K]
  (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Relative C]

structure SplitReflector (m : PrismAction (ActiveCat K)) where
  real : m.CompatibleJoin
  R : SplitDiagram K C ⥤ SplitDiagram K C
  η : 𝟭 _ ⟶ R
  prismReflection (Y) : m.PrismReflection (derivedForget (ho (η.app Y)))

/-- An extension package. -/
structure PrismExtension {u : J ⥤ K} (s : PreservesCuts u) (m : PrismAction (ActiveCat K))
    extends SplitReflector C m where
  E : SplitDiagram J C ⥤ SplitDiagram K C
  Q : SplitDiagram J C ⥤ SplitDiagram J C
  replacementMap : Q ⟶ 𝟭 _
  unitLeg : Q ⟶ E ⋙ s.pull C
  counitLeg : s.pull C ⋙ E ⟶ R
  weakEq_replacementMap (X) : WeakEq (replacementMap.app X)
  reflectedLan (X) : m.ReflectedLan s.activeCat (s.underlyingMap (ho (unitLeg.app X)))
  compat (Y) : unitLeg.app ((s.pull C).obj Y) ≫ (s.pull C).map (counitLeg.app Y) =
    replacementMap.app ((s.pull C).obj Y) ≫ (s.pull C).map (η.app Y)

variable {C} {u : J ⥤ K} {s : PreservesCuts u} {m : PrismAction (ActiveCat K)}
  {X X' : SplitDiagram J C} {Y Y' : SplitDiagram K C}

lemma SplitDiagram.weakEq_iff_derivedForget [Saturated C] (f : Y ⟶ Y') :
    WeakEq f ↔ IsIso (derivedForget (ho f)) :=
  ⟨fun h => have := h.isIso; inferInstance,
   fun _ x => by
     apply Saturated.sat
     rw [← derivedEval_ho, ← see_derivedForget (x := ⟨x⟩)]
     infer_instance⟩

instance [Saturated C] : Saturated (SplitDiagram K C) where
  sat f _ := (weakEq_iff_derivedForget f).mpr inferInstance

lemma PreservesCuts.weakEq_iff_underlyingMap [Saturated C] (f : X ⟶ s.pullObj Y) :
    WeakEq f ↔ IsIso (s.underlyingMap (ho f)) := weakEq_iff_derivedForget f

variable [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C]

namespace SplitReflector

variable (r : SplitReflector C m)

lemma isLocal_R (Y) : m.IsLocal (r.R.obj Y).activeCat := (r.prismReflection Y).isLocal r.real

lemma weakEq_eta_iff (Y) : WeakEq (r.η.app Y) ↔ m.IsLocal Y.activeCat := by
  rw [weakEq_iff_derivedForget]
  exact ⟨fun _ => (m.isLocal_iso_iff (derivedForget (ho (r.η.app Y)))).mpr (r.isLocal_R Y),
      (r.prismReflection Y).isIso⟩

lemma weakEq_map_iff (f : Y ⟶ Y') :
    WeakEq (r.R.map f) ↔ m.FiberHocolimIso (derivedForget (ho f)) := by
  rw [FiberHocolimIso.iff_prismReflection r.real (r.prismReflection Y'), ← HoAction.comp, ← ho_comp]
  have e : f ≫ r.η.app Y' = r.η.app Y ≫ r.R.map f := r.η.naturality f
  rw [e, ho_comp, HoAction.comp,
    ((r.prismReflection Y).fiberHocolimIso r.real).prismReflection_pre_iff r.real,
    (r.isLocal_R Y).prismReflection_iff, weakEq_iff_derivedForget]

lemma homotopical_R : Homotopical r.R :=
  fun _ _ f h => (r.weakEq_map_iff f).mpr (by have := h.isIso; exact FiberHocolimIso.iso _)

end SplitReflector

/-! ## Strict theory -/

omit [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C] in
lemma PrismAction.ReflectedLan.preWeakEq {φ : X ⟶ s.pullObj Y}
    (h : m.ReflectedLan s.activeCat (s.underlyingMap (ho φ))) {a : X' ⟶ X} (ha : WeakEq a) :
    m.ReflectedLan s.activeCat (s.underlyingMap (ho (a ≫ φ))) := by
  have := ha.isIso
  rw [ho_comp, PreservesCuts.underlyingMap, HoAction.comp]
  exact h.pre _

lemma PrismAction.ReflectedLan.postWeakEq {φ : X ⟶ s.pullObj Y}
    (h : m.ReflectedLan s.activeCat (s.underlyingMap (ho φ))) (r : m.CompatibleJoin) (b : Y ⟶ Y') :
    m.ReflectedLan s.activeCat (s.underlyingMap (ho (φ ≫ (s.pull C).map b))) ↔ WeakEq b := by
  rw [weakEq_iff_derivedForget, ho_comp, ← s.derivedPull_ho, s.underlyingMap_post, h.post_iff r]

namespace PrismExtension

variable (e : PrismExtension C s m)

omit [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C] in
lemma homotopical_Q : Homotopical e.Q :=
  (homotopical_of_nat e.replacementMap e.weakEq_replacementMap).mpr homotopical_id

lemma isLocal_E (X) : m.IsLocal (e.E.obj X).activeCat := (e.reflectedLan X).isLocal e.real

lemma homotopical_E : Homotopical e.E := by
  intro X X' f hf
  rw [← (e.reflectedLan X).postWeakEq e.real]
  have h : e.unitLeg.app X ≫ (s.pull C).map (e.E.map f) =
      e.Q.map f ≫ e.unitLeg.app X' := (e.unitLeg.naturality f).symm
  rw [h]
  exact (e.reflectedLan X').preWeakEq (e.homotopical_Q hf)

/-- Canonical strict comparison map. -/
def compare (φ : X ⟶ s.pullObj Y) : e.E.obj X ⟶ e.R.obj Y :=
  e.E.map φ ≫ e.counitLeg.app Y

omit [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C] in
@[reassoc]
lemma unitLeg_compare (φ : X ⟶ s.pullObj Y) :
    e.unitLeg.app X ≫ (s.pull C).map (e.compare φ) =
      e.replacementMap.app X ≫ φ ≫ (s.pull C).map (e.η.app Y) := by
  rw [compare, Functor.map_comp]
  erw [← e.unitLeg.naturality_assoc φ]
  erw [e.compat Y, e.replacementMap.naturality_assoc φ]
  rfl

lemma weakEq_compare {φ : X ⟶ s.pullObj Y}
    (h : m.ReflectedLan s.activeCat (s.underlyingMap (ho φ))) : WeakEq (e.compare φ) := by
  rw [← (e.reflectedLan X).postWeakEq e.real, unitLeg_compare]
  apply ReflectedLan.preWeakEq _ (e.weakEq_replacementMap X)
  exact (h.postWeakEq e.real _).mpr ((e.weakEq_eta_iff Y).mpr (h.isLocal e.real))

lemma weakEq_counitLeg_of_id (Y)
    (h : m.ReflectedLan s.activeCat (Y := Y.activeCat) (𝟙 _)) : WeakEq (e.counitLeg.app Y) := by
  have := e.weakEq_compare (φ := 𝟙 (s.pullObj Y))
    (by rw [ho_id, PreservesCuts.underlyingMap, HoAction.id]; exact h)
  rwa [compare, e.E.map_id, id_comp] at this

variable {W : MorphismProperty (ActiveCat J)}

lemma weakEq_counitLeg (d : LocalDiagramEquiv C W m.entries s.activeCat)
    (h : m.IsLocal Y.activeCat) :
    WeakEq (e.counitLeg.app Y) :=
  e.weakEq_counitLeg_of_id Y
    ((reflectedLan_iff_marked e.real _).mpr (d.marked_id h.inverts))

lemma weakEq_unitLeg (d : LocalDiagramEquiv C W m.entries s.activeCat) (h : Inverts W X.activeCat) :
    WeakEq (e.unitLeg.app X) := by
  apply (s.weakEq_iff_underlyingMap _).mpr
  have := (e.weakEq_replacementMap X).isIso
  exact d.isIso
    ((inverts_iso_iff W (derivedForget (ho (e.replacementMap.app X)))).mpr h)
    ((e.reflectedLan X).marked e.real)

end PrismExtension

/-! ## The derived universal property -/

namespace PrismExtension

variable (e : PrismExtension C s m)

omit [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C] in
instance (X) : IsIso (ho (e.replacementMap.app X)) := (e.weakEq_replacementMap X).isIso

def arrow (X) : DerivedHom X (s.pullObj (e.E.obj X)) :=
  inv (ho (e.replacementMap.app X)) ≫ ho (e.unitLeg.app X)

omit [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C] in
lemma reflectedLan_arrow (X) : m.ReflectedLan s.activeCat (s.underlyingMap (e.arrow X)) := by
  rw [arrow, PreservesCuts.underlyingMap, HoAction.comp]
  exact (e.reflectedLan X).pre _

omit [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C] in
@[reassoc]
lemma arrow_counitLeg (Y : SplitDiagram K C) :
    e.arrow (s.pullObj Y) ≫ s.derivedPull (ho (e.counitLeg.app Y)) = s.derivedPull
      (ho (e.η.app Y)) := by
  erw [arrow, assoc, s.derivedPull_ho, ← ho_comp, e.compat Y, ho_comp,
    IsIso.inv_hom_id_assoc, s.derivedPull_ho]

@[reassoc]
lemma arrow_naturality (f : DerivedHom X X') :
    f ≫ e.arrow X' = e.arrow X ≫ s.derivedPull (e.homotopical_E.map f) :=
  HoAction.natural .refl (e.homotopical_E.hoAction.trans s.derivedPull) e.arrow (by
    intro X X' f
    change ho f ≫ _ = _ ≫ s.derivedPull (e.homotopical_E.map (ho f))
    erw [Homotopical.map_ho, s.derivedPull_ho, ← cancel_epi (ho (e.replacementMap.app X)),
      arrow, arrow, assoc, IsIso.hom_inv_id_assoc, ← ho_comp]
    have h : e.replacementMap.app X ≫ f = e.Q.map f ≫ e.replacementMap.app X' :=
      (e.replacementMap.naturality f).symm
    erw [← assoc, ← ho_comp, h, ho_comp, assoc, IsIso.hom_inv_id_assoc, ← ho_comp,
      e.unitLeg.naturality f]
    rfl) f

end PrismExtension

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open PrismAction

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  [HasProjections J] [HasProjections K] {u : J ⥤ K} {s : PreservesCuts u}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Relative C]
  {m : PrismAction (ActiveCat K)} {W : MorphismProperty (ActiveCat J)}

/-- Object property derived from inverting. -/
def SplitDiagram.inverts (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Relative C] (W : MorphismProperty (ActiveCat J)) :
    ObjectProperty (SplitDiagram J C) := fun X => Inverts W X.activeCat

lemma SplitDiagram.weakEqInvariant_inverts [Saturated C] :
    FullSubcat.WeakEqInvariant (SplitDiagram.inverts C W) :=
  fun _ _ {f} h => have := h.isIso; inverts_iso_iff W (derivedForget (ho f))

def PrismAction.localDiagrams (m : PrismAction (ActiveCat K)) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Relative C] :
    ObjectProperty (SplitDiagram K C) := fun Y => m.IsLocal Y.activeCat

lemma PrismAction.weakEqInvariant_localDiagrams [Saturated C] :
    FullSubcat.WeakEqInvariant (m.localDiagrams C) :=
  fun _ _ {f} h => have := h.isIso; m.isLocal_iso_iff (SplitDiagram.derivedForget (ho f))

variable {P : ObjectProperty (SplitDiagram K C)} {Q : ObjectProperty (SplitDiagram J C)}

abbrev PreservesCuts.restrictFullSubcat (s : PreservesCuts u)
    (respects : ∀ Y, P Y → Q (s.pullObj Y)) : FullSubcat P ⥤ FullSubcat Q :=
  FullSubcat.map (s.pull C) (s.homotopical_pull C) respects

namespace PrismExtension

variable [Saturated C] [ExtendsLeft C] [PointwiseConservative C] [Finality C]
  (e : PrismExtension C s m)

lemma zigzagEquivalence_of
    (p : FullSubcat.WeakEqInvariant P) (q : FullSubcat.WeakEqInvariant Q) (localP : P ≤
        m.localDiagrams C)
    (respects : ∀ Y, P Y → Q (s.pullObj Y))
    (up : ∀ X, Q X → P (e.E.obj X))
    (out : ∀ X, Q X → WeakEq (e.unitLeg.app X))
    (land : ∀ Y, P Y → WeakEq (e.counitLeg.app Y)) :
    ZigzagEquivalence (s.restrictFullSubcat respects) := by
  refine ⟨FullSubcat.map e.E e.homotopical_E up, ?_, ?_⟩
  · exact FullSubcat.zigzag_of_cospan p (FullSubcat.forget P ⋙ e.R)
      (whiskerLeft (FullSubcat.forget P) e.counitLeg) (whiskerLeft (FullSubcat.forget P) e.η)
      (fun Y => land Y.val Y.prop)
      (fun Y => (e.weakEq_eta_iff _).mpr (localP Y.val Y.prop))
  · exact FullSubcat.zigzag_of_span q (FullSubcat.forget Q ⋙ e.Q)
      (whiskerLeft (FullSubcat.forget Q) e.unitLeg) (whiskerLeft (FullSubcat.forget Q) e.replacementMap)
      (fun X => out X.val X.prop)
      (fun X => e.weakEq_replacementMap X.val)

include e in

lemma zigzagEquivalence
    (d : LocalDiagramEquiv C W m.entries s.activeCat)
    (q : FullSubcat.WeakEqInvariant Q)
    (localP : P ≤ m.localDiagrams C)
    (localQ : Q ≤ SplitDiagram.inverts C W)
    (respects : ∀ Y, P Y → Q (s.pullObj Y))
    (reflects : ∀ Y, m.IsLocal Y.activeCat → Q (s.pullObj Y) → P Y) :
    ZigzagEquivalence (s.restrictFullSubcat respects) := by
  have p : FullSubcat.WeakEqInvariant P := by
    intro Y Y' f w
    have h := PrismAction.weakEqInvariant_localDiagrams (m := m) w
    have g := q (s.homotopical_pull _ w)
    exact ⟨fun y => reflects Y' (h.mp (localP _ y)) (g.mp (respects _ y)),
           fun y => reflects Y (h.mpr (localP _ y)) (g.mpr (respects _ y))⟩
  have out X (h : Q X) := e.weakEq_unitLeg d (localQ _ h)
  exact e.zigzagEquivalence_of p q localP respects
    (fun X x => reflects _ (e.isLocal_E X)
      ((q (out X x)).mp ((q (e.weakEq_replacementMap X)).mpr x)))
    out (fun Y y => e.weakEq_counitLeg d (localP _ y))

end PrismExtension

end

end OAI.CategoryTheory.DG
