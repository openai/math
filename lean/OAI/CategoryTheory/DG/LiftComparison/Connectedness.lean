import OAI.CategoryTheory.DG.ContractibleSections
import OAI.CategoryTheory.DG.LiftComparison
import OAI.CategoryTheory.DG.LiftComparison.PointedTransport
import OAI.CategoryTheory.DG.LiftDescent
import OAI.CategoryTheory.DG.StrictLifts
import OAI.CategoryTheory.DG.StrictLifts.LiftSpan
import OAI.CategoryTheory.DG.StrictRoofs

/-!
Strong replacement over an aspheric cover yields connectedness for diagrams of strict lifts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

namespace LiftComparison.StrongReplacement
open DiagramLifting Filter MonoidalCategory

universe u

variable {C : Type u} [Category.{0} C] [Relative C]
  {X Y Z V : C}

structure ModelFamily (C : Type u) where
  Index : Type
  model : Index → C

variable {B : ModelFamily C}

def smallFamily (S : Set C) (h : Small.{0} S) : ModelFamily C where
  Index := Shrink.{0} S
  model i := ((equivShrink _).symm i).val

omit [Category C] [Relative C] in
lemma smallFamily_range (S : Set C) (h : Small.{0} S) :
    Set.range (smallFamily S h).model = S := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact ((equivShrink _).symm i).2
  · intro hx
    exact ⟨equivShrink S ⟨x, hx⟩, congrArg Subtype.val ((equivShrink _).symm_apply_apply _)⟩

structure ModelMap (B : ModelFamily C) (Y : C) where
  i : B.Index
  a : Y ⟶ B.model i
  weakEq : WeakEq a

def candidates (B : ModelFamily C) (Y : C) : Candidates (𝟭 C) Y where
  Index := ModelMap B Y
  val s := B.model s.i
  compare s := s.a

lemma all_factorization {a : X ⟶ Y} {d : X ⟶ Z} {b : Y ⟶ V} {r : Z ⟶ V}
    (p : IsPushout a d b r) (w : WeakEq b) (h : V ∈ Set.range B.model) :
    Aspheric (Factorization (candidates B Y) a d) := by
  obtain ⟨i, rfl⟩ := h
  let start : Factorization (candidates B Y) a d := ⟨⟨i, b, w⟩, r, p.w⟩
  refine Aspheric.isInitial (i := start) (IsInitial.ofUniqueHom ?_ ?_)
  · exact fun t => ⟨⟨p.desc t.index.a t.lift t.comm, p.inl_desc ..⟩, p.inr_desc ..⟩
  · exact fun t f => Factorization.ext (p.hom_ext (f.indexMap.comm.trans (p.inl_desc ..).symm)
      (f.comm.trans (p.inr_desc ..).symm))

variable [MonoidalCategory C]

lemma liftedPoint {p : Prop} (x : p → (𝟙_ C ⟶ Y)) (h : Y ∈ Set.range B.model) :
    Aspheric (LiftedPoint (candidates B Y) x) := by
  obtain ⟨i, rfl⟩ := h
  let start : LiftedPoint (candidates B _) x :=
    ⟨⟨i, 𝟙 _, WeakEq.id _⟩, x, fun _ => (comp_id _).trans (id_comp _).symm⟩
  refine Aspheric.isInitial (i := start) (IsInitial.ofUniqueHom ?_ ?_)
  · exact fun t => ⟨⟨t.index.a, id_comp _⟩, fun _ => (t.comm _).trans (id_comp _)⟩
  · exact fun t f => LiftedPoint.ext ((id_comp _).symm.trans f.indexMap.comm)

variable [SymmetricCategory C]
  {J : Type} [SmallCategory J] {s : MarkedSlots J} {x y : J}
  {A D : MarkedDiagram s C}

def modelLift (B : ModelFamily C) (A : MarkedDiagram s C) : DiagramLifting (𝟭 C) A :=
  ⟨fun _ _ => candidates B _⟩

variable [RelativeTensor C]

lemma letterwise (a : A.splitDiagram.Segal) (b : D.splitDiagram.Segal)
    (f : A ⟶ D) (e : ∀ z i, WeakEq (f.singleton z i)) (x : J)
    (t : Set (s.Cell x)) : WeakEq (f.splitDiagram.app ⟨x, t⟩) := by
  have ht := t.toFinite
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    refine (WeakEq.iso (D.splitDiagram.unit (s.blank x)).hom).left.mp ?_
    rw [f.splitDiagram.unit]
    exact WeakEq.iso _
  | @insert i t hi _ ih =>
    have p : DisjointUnion (insert i t) {i} t :=
      ⟨Set.disjoint_singleton_left.mpr hi, Set.singleton_union⟩

    refine (b (s.cuts p)).left.mp ?_
    rw [f.splitDiagram.split]
    refine (a _).comp (WeakEq.tensor ?_ ih)
    refine (WeakEq.iso ((D.pointedDiagram x).singletonIso i).hom).left.mp ?_
    rw [f.splitDiagram_singleton]
    exact (WeakEq.iso _).comp (e _ _)

omit [RelativeTensor C] in
lemma solution_strong (B : ModelFamily C) (A : MarkedDiagram s C) :
    ((modelLift B A).liftedDiagram.post (𝟭 C)).Strong :=
  MarkedDiagram.strong_post _ _ (modelLift B A).liftedDiagram_strong

lemma show_weakEq (B : ModelFamily C) (g : A.splitDiagram.Segal) :
    ∀ t, WeakEq ((modelLift B A).displayMap.splitDiagram.app t) := by
  let P := modelLift B A
  have a : (A.pull P.projection).splitDiagram.Segal := by
    rw [A.splitDiagram_pull]
    exact g.pull _
  rintro ⟨x, t⟩
  refine letterwise a ?_ P.displayMap ?_ x t
  · intro _ _ _ _ _ c
    have := (solution_strong B A).splitDiagram_split c
    exact WeakEq.iso _
  · intro z i
    rw [displayMap_singletonMap]
    exact (z.val i).index.weakEq

lemma den (g : A.splitDiagram.Segal) (u : (modelLift B A).LiftFamily x) (t) :
    WeakEq ((modelLift B A).comparisonMap u t) :=
  show_weakEq B g ⟨⟨x, u⟩, t⟩

variable [HasCofFactorization C] [LeftProper C] [HasPushouts C]

def Admissible (P : SplitDiagram (SlotSubset s) C) : Prop :=
  ∀ ⦃x y : SlotSubset s⦄ ⦃f : x ⟶ y⦄ (h : Active f), cof C (P.map h)

lemma has_modelFamily (g : A.splitDiagram.Segal) (a : Admissible A.splitDiagram) :
    ∃ B : ModelFamily C, AsphericCover (modelLift B A).projection := by
  have bills := clubFilter.all fun (x : J) => clubFilter.all fun (y : J) =>
    clubFilter.all fun (f : x ⟶ y) => clubFilter.all fun j =>
    clubFilter.tuple fun h => clubFilter.all fun d : _ ⟶
      (IndexedTensor.choose h).diagram.obj (s.preimage f {j}) => clubFilter.mem (pushout (input A f j) d)
  have cells :=
    clubFilter.all fun (x : J) => clubFilter.all fun i => clubFilter.mem
      ((A.pointedDiagram x).factor i)
  obtain ⟨S, small, bs, cs⟩ := ((clubFilter.small C).and (bills.and cells)).exists
  let B := smallFamily S small
  have e : Set.range B.model = S := smallFamily_range S small
  let P := modelLift B A
  refine ⟨B, P.covers (P.asphericLifts ?_) (fun x i => liftedPoint _ (e.symm ▸ cs x i))⟩
  intro x y u f j
  have ai : cof C (input A f j) := by
    erw [input, ← A.splitDiagram_fullAt f j rfl]
    exact (cof C).comp_mem _ _ (a _) ((cof C).of_isIso _)

  have p := IsPushout.of_hasPushout (input A f j) (P.comparisonMap u.val _)
  refine all_factorization p (LeftProper.cobase p ai (den g u.val _)) ?_
  rw [e]
  refine bs x y f j (P.value u.val) (fun i => ?_) _
  rw [← e]
  exact ⟨(u.val i).index.i, rfl⟩

theorem existsStrongCover {X : SplitDiagram (SlotSubset s) C} (g : X.Segal) (a : Admissible X) :
    ∃ (L : Type) (_ : SmallCategory L) (f : L ⥤ J)
      (Y : SplitDiagram (SlotSubset (s.pull f)) C) (k : (s.preservesSlots_send f).pullObj X ⟶ Y),
      AsphericCover f ∧ (∀ t, WeakEq (k.app t)) ∧ Y.Strong := by
  obtain ⟨A, rfl⟩ : ∃ A : MarkedDiagram s C, A.splitDiagram = X := ⟨_, X.splitDiagram_markedDiagram⟩
  obtain ⟨B, c⟩ := has_modelFamily g a
  let P := modelLift B A
  refine ⟨_, _, P.projection, ?_⟩
  rw [← A.splitDiagram_pull]
  exact ⟨_, P.displayMap.splitDiagram, c, show_weakEq B g,
    fun _ _ _ _ _ => (solution_strong B A).splitDiagram_split⟩

end LiftComparison.StrongReplacement

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

open ProductIndex _root_.CategoryTheory.Prod
namespace LiftComparison.ProductIndex
variable {J K : Type} [SmallCategory J] [SmallCategory K]

section
variable [HasProjections J] {j : J} {k : K}

open NullaryOver

def fstObj (a : NullaryOver (j, k)) : NullaryOver j :=
  mk ⟨⟨a.src.1⟩, a.left.property⟩ a.arrow.1

def pair (k : K) (a : NullaryOver j) : NullaryOver (j, k) :=
  mk ⟨⟨a.src, k⟩, a.left.property⟩ (a.arrow ×ₘ 𝟙 k)

def first : NullaryOver (j,k) ⥤ NullaryOver j where
  obj := fstObj
  map f := link (underlying f).1 (congrArg (fun u => u.1) (underlying_arrow f))
  map_id _ := NullaryOver.ext rfl
  map_comp _ _ := NullaryOver.ext rfl

def rearrange (a : NullaryOver (j, k)) (b : NullaryOver j) :
    (first.obj a ⟶ b) ≃ (a ⟶ pair k b) where
  toFun g := link (underlying g ×ₘ a.arrow.2) (Prod.hom_ext (underlying_arrow g) (comp_id _))
  invFun f := first.map f
  left_inv _ := NullaryOver.ext rfl
  right_inv f := NullaryOver.ext (Prod.hom_ext rfl
    ((congrArg (fun h => h.2) (underlying_arrow f)).symm.trans (comp_id _)))

lemma first_initial : HomotopyInitial (first (j := j) (k := k)) :=
  HomotopyInitial.of_adjunction (Adjunction.adjunctionOfEquivRight rearrange
    (fun _ _ _ f _ => NullaryOver.ext (Prod.hom_ext rfl
      (congrArg (fun h => h.2) (underlying_arrow f)).symm)))

theorem asphericNullary (sj : AsphericNullary J) (K : Type) [SmallCategory K] :
    AsphericNullary (J × K) :=
  fun _ => (sj _).of_homotopyInitial first_initial

end

variable (s : MarkedSlots J) (K : Type) [SmallCategory K]

def enter : SlotSubset (s.pull (fst J K)) ⥤ SlotSubset s × K :=
  (s.send (fst J K)).prod' (SlotSubset.forget _ ⋙ snd J K)

def exit : SlotSubset s × K ⥤ SlotSubset (s.pull (fst J K)) where
  obj x := ⟨(x.1.base, x.2), x.1.subset⟩
  map f := ⟨f.1.base ×ₘ f.2, f.1.domain, f.1.sub, f.1.domain_subset, f.1.markedCompl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def equiv : SlotSubset (s.pull (fst J K)) ≌ SlotSubset s × K where
  functor := enter s K
  inverse := exit s K
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance : (enter s K).IsEquivalence :=
  inferInstanceAs (equiv s K).functor.IsEquivalence

lemma surj : Function.Surjective (enter s K).obj :=
  fun x => ⟨(exit s K).obj x, rfl⟩

lemma preservesSlots : PreservesSlots (enter s K) := by
  refine PreservesSlots.of_slotMap _ (fun _ => Equiv.refl _) (fun f i j => ?_) ?_
  · change slotMap f i = some j ↔ slotMap ((s.send _).map f) i = some j
    rw [SlotSubset.slotMap_iff, SlotSubset.slotMap_iff]
    rfl
  · rintro x _ _ ⟨T, h⟩
    exact pair_projects x.base.2 (SlotSubset.projects_proj _ _ _)

end LiftComparison.ProductIndex

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace LiftComparison
open DiagramLifting DKPresentation
variable {P : SmallModelFamily} {X Y : MarkedDG}

open SmallModelFamily Filter

structure IndexedModel (P : SmallModelFamily) (X : MarkedDG) where
  slot : P.Slot
  j : X.dgCat ⟶ P.model slot
  dk : DKEquivalence (strict j)

namespace IndexedModel

@[ext]
structure Hom (s t : IndexedModel P X) where
  u : P.model s.slot ⟶ P.model t.slot
  eq : s.j ≫ u = t.j

instance : SmallCategory (IndexedModel P X) where
  Hom := IndexedModel.Hom
  id s := ⟨𝟙 _, comp_id _⟩
  comp f g := ⟨f.u ≫ g.u, by rw [← assoc, f.eq, g.eq]⟩
  id_comp f := Hom.ext (id_comp f.u)
  comp_id f := Hom.ext (comp_id f.u)
  assoc f g h := Hom.ext (Category.assoc f.u g.u h.u)

def includeIndexedModel : IndexedModel P X ⥤ P.WeakTarget X where
  obj s := ⟨_, .inl s.j, s.dk⟩
  map f := ⟨f.u, 1, comparison_one.mpr ((strict_comp _ _).symm.trans (congrArg MarkedDG.strict f.eq))⟩
  map_id _ := rfl
  map_comp f g := WeakTarget.Hom.ext rfl fun _ => by
    change 1 = (strict g.u).arrowUnit 1 * 1
    rw [map_one, one_mul]

variable {L : P.WeakTarget X} {s t : StructuredArrow L includeIndexedModel}

lemma over (f : s.right ⟶ t.right) :
    s.hom ≫ includeIndexedModel.map f = t.hom ↔
      s.hom.map ≫ f.u = t.hom.map ∧
      ∀ x, (strict f.u).arrowUnit ((s.hom.tag x)⁻¹) = (t.hom.tag x)⁻¹ := by
  simp only [_root_.map_inv, inv_inj]
  exact ⟨fun e => ⟨congrArg (fun k => k.map) e,
    fun x => (mul_one _).symm.trans (congrArg (fun k => k.tag x) e)⟩,
    fun e => WeakTarget.Hom.ext e.1 (fun x => (mul_one _).trans (e.2 x))⟩

def split (L : P.WeakTarget X) :
    StructuredArrow L includeIndexedModel ⥤ P.StrictRoof L.targetLeg where
  obj s := ⟨_, s.right.j, s.hom.map, s.hom.dk, s.hom.tag⁻¹, s.hom.via.symm⟩
  map f :=
    let h := (over f.right).mp (StructuredArrow.w f)
    ⟨f.right.u, f.right.eq, h.1, h.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def attach (a : P.StrictRoof L.targetLeg) : StructuredArrow L includeIndexedModel where
  left := ⟨⟨⟩⟩
  right := ⟨_, a.sourceLeg, a.via.symm.dk (L.dk.comp a.dk)⟩
  hom := ⟨a.targetLeg, a.comparison⁻¹, a.via.symm⟩

lemma recovers (a : P.StrictRoof L.targetLeg) :
    (split L).obj (attach a) = a := by
  cases a
  exact (StrictRoof.mk.injEq ..).mpr ⟨rfl, .rfl, .rfl, heq_of_eq (inv_inv _)⟩

instance : (split L).IsEquivalence where
  faithful := ⟨fun e => StructuredArrow.hom_ext _ _ (Hom.ext (congrArg (fun k => k.map) e))⟩
  full := ⟨fun f => ⟨StructuredArrow.homMk ⟨f.map, f.source_comm⟩ ((over _).mpr ⟨f.target_comm, f.component_comm⟩), rfl⟩⟩
  essSurj := ⟨fun a => ⟨attach a, ⟨eqToIso (recovers _)⟩⟩⟩

open _root_.CategoryTheory.Limits

lemma initial (h : X.dgCat ∈ P.range) : HasInitial (IndexedModel P X) := by
  obtain ⟨i, e⟩ := h
  let k : X.dgCat ≅ P.model i := eqToIso e.symm
  let s : IndexedModel P X := ⟨i, k.hom, dk_of_iso (Q.map k.hom)⟩
  exact IsInitial.hasInitial (X := s) <| IsInitial.ofUniqueHom
    (fun t => ⟨k.inv ≫ t.j, k.hom_inv_id_assoc t.j⟩) fun t f =>
      Hom.ext ((cancel_epi k.hom).mp (f.eq.trans (k.hom_inv_id_assoc t.j).symm))

end IndexedModel

variable [LocallySmall.{0} MarkedDG] [RoofContractibility]

lemma aspheric_candidates (h : CoherentEnd (𝟙 X)) :
    ∀ᶠ P : SmallModelFamily in modelFilter, Aspheric (P.WeakTarget X) := by
  have each' (D : DG.DGCat) :
      ∀ᶠ P : SmallModelFamily in modelFilter, ∀ j : X ⟶ D.marked, DKEquivalence j → Aspheric (P.StrictRoof j) := by
    refine modelFilter.all fun j => ?_
    by_cases d : DKEquivalence j
    · exact (aspheric_strictRoof (show CoherentEnd j from (id_comp j) ▸ d.qff.coherentEnd_post.mpr
            h)).mono
        fun _ g _ => g
    exact .of_forall fun _ k => (d k).elim
  refine ((modelFilter.mem X.dgCat).and (modelFilter.each each')).mono fun P ⟨m, k⟩ => ?_
  have := IndexedModel.initial m
  refine (HomotopyFinal.aspheric_iff (u := IndexedModel.includeIndexedModel) ?_).mp
    (Aspheric.initial _)
  exact fun L => (aspheric_iff_of_equivalence (IndexedModel.split L).asEquivalence).mpr
    (k L.model (P.mem_range L.slot) L.targetLeg L.dk)

lemma aspheric_liftFactorization {V : DKPresentation} {k : V.marked ⟶ Y} (h : CoherentEnd k)
    (t : CoherentEnd (𝟙 Y)) :
    ∀ᶠ P : SmallModelFamily in modelFilter, Aspheric (LiftFactorization P k) := by
  obtain ⟨f, i⟩ := LiftFactorization.exists_identityPresentation V
  have d := f.dk.mpr ((Q_dk _).mp (dk_of_iso _))
  exact (aspheric_labelledRoof (d.coherentEnd_pre.mpr h) t).mono fun P =>
    (aspheric_iff_of_equivalence (LiftFactorization.reduce P k f)).mpr

lemma aspheric_factorization {a : X ⟶ Y} (h : CoherentEnd a) (t : CoherentEnd (𝟙 Y))
    (V : DKPresentation) :
    ∀ᶠ P : SmallModelFamily in modelFilter, ∀ d : X ⟶ markedFunctor.obj V, IsIso d →
      Aspheric (Factorization (candidates P Y) a d) := by
  refine modelFilter.all fun d => ?_
  by_cases i : IsIso d
  · let k : V.marked ⟶ Y := CategoryTheory.inv d ≫ a
    have g : CoherentEnd k := (dk_of_iso _).coherentEnd_pre.mpr h
    exact (aspheric_liftFactorization g t).mono fun P u _ =>
      (aspheric_iff_of_equivalence (LiftFactorization.factorizationEquiv P k a d (by simp [k]))).mpr u
  exact .of_forall fun _ j => (i j).elim

variable {J : Type} [SmallCategory J] {s : MarkedSlots J} {A : MarkedDiagram s MarkedDG}
  {x y : J}

variable (m : A.LiftCriterion)
include m

omit [LocallySmall.{0} MarkedDG] [RoofContractibility] in
lemma coherentEnd_id (i) : CoherentEnd (𝟙 ((A.pointedDiagram x).factor i)) := by
  have h := m.coherentEnd (𝟙 x) i
  rw [A.map_id, PointedMap.op_id] at h
  exact (dk_of_iso ((A.pointedDiagram x).singletonIso i).hom).coherentEnd_pre.mp (by rw [comp_id]; exact h)

lemma asphericSlot (i : s.Cell x) (good : i ∈ s.mark x → A.CoherentPoints x) :
    ∀ᶠ P : SmallModelFamily in modelFilter, Aspheric ((modelLift P A).LiftedSlot x i) := by
  have t := coherentEnd_id m i
  by_cases hi : i ∈ s.mark x
  · exact (aspheric_factorization (good hi i hi) t (𝟙_ DKPresentation)).mono fun P g =>
      (aspheric_iff_of_equivalence (LiftedPoint.marked (candidates P _) _ hi)).mpr (g _ inferInstance)
  exact (aspheric_candidates t).mono fun P =>
    (aspheric_iff_of_equivalence
      ((LiftedPoint.unmarked _ _ hi).trans (candidateFunctor P _).asEquivalence)).mpr

private abbrev modelFamily (T : s.Cell x → DG.DGCat) :=
  ∀ i, {g : (A.pointedDiagram x).factor i ⟶ (T i).marked // DKEquivalence g}

private def presentationsOfFamily (T : s.Cell x → DG.DGCat) (gs : modelFamily (A := A) T)
    (i : s.Cell x) :
    DKPresentation :=
  ⟨_, T i, (gs i).1, (gs i).2⟩

lemma aspheric_componentFactor (f : x ⟶ y) (j : s.Cell y) :
    ∀ᶠ P : SmallModelFamily in modelFilter, ∀ u, Aspheric
      ((modelLift P A).ComponentFactor u f j) := by
  have h : CoherentEnd (input A f j) := (dk_of_iso _).coherentEnd_pre.mpr (m.coherentEnd f j)
  have a := modelFilter.tuple fun T => modelFilter.all fun gs : modelFamily (A := A) T =>
    aspheric_factorization h (coherentEnd_id m j)
      ((IndexedTensor.choose (presentationsOfFamily T gs)).diagram.obj (s.preimage f {j}))
  refine a.mono fun P b u => ?_
  let vals := (modelLift P A).value u.val
  exact b (fun i => (vals i).strict) (fun i => candidates_inModelFamily (u.val i).index)
    (fun i => ⟨(vals i).inclusion, (vals i).dk⟩)
    _ (iso_den m.strong u.val _)

theorem modelProjection_descent :
    ∀ᶠ P : SmallModelFamily in modelFilter,
      AsphericLifts (modelLift P A).projection ∧
      ∀ {X : J ⥤ SmallSSet} {η : (modelLift P A).displayed.ConeOver X},
        IsLan (modelLift P A).projection η → ContractibleSections X := by
  have cs₀ {x : J} (i : s.Cell x) :
      ∀ᶠ P : SmallModelFamily in modelFilter, (i ∈ s.mark x → A.CoherentPoints x) →
        Aspheric ((modelLift P A).LiftedSlot x i) := by
    by_cases d : i ∈ s.mark x → A.CoherentPoints x
    · exact (asphericSlot m i d).mono fun _ g _ => g
    exact .of_forall fun _ e => (d e).elim
  have cs := modelFilter.all fun (x : J) => modelFilter.all fun (i : s.Cell x) => cs₀ i
  have bs :=
    modelFilter.all fun (x : J) => modelFilter.all fun (y : J) => modelFilter.all fun (f : x ⟶ y) =>
    modelFilter.all fun j => aspheric_componentFactor m f j
  refine (cs.and bs).mono fun P ⟨c, b⟩ => ?_
  have k := (modelLift P A).asphericLifts (fun x y u f j => b x y f j u)
  refine ⟨k, fun {_ _} lan => m.limit ⟨?_, fun x d => terminal_we lan k
        (fun i => c x i (fun _ => d))⟩⟩
  intro I _ x y f
  rintro ⟨e, w⟩
  exact product_we lan k (fun x i h => c x i (fun g => (h g).elim)) f e fun i j =>
    LiftComparison.slotTransport P (e ⟨i, j⟩).property j.property (w i j).1 (w i j).2

end LiftComparison

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace LiftComparison
open DiagramLifting DKPresentation
variable {J S T E : Type} [SmallCategory J] [SmallCategory S] [SmallCategory T]
  [SmallCategory E] {s : MarkedSlots J} {A : MarkedDiagram s MarkedDG}
variable {p : T ⥤ J} {b : E ⥤ J}

open SmallModelFamily Filter

lemma match_inModelFamily {P : SmallModelFamily} {V : DKPresentation} (v : inModelFamily P V)
    {X : MarkedDG} (k : X ⟶ V.marked) (i : IsIso k) :
    ∃ (t : (candidates P X).Index) (j : V ≅ (candidates P X).val t), k ≫ markedFunctor.map j.hom =
      𝟙 _ := by
  obtain ⟨t, f, e, h⟩ := forward v (CategoryTheory.inv k) (dk_of_iso _)
  have := iso_of_iso f h (by rw [e]; infer_instance)
  exact ⟨t, asIso f, (congrArg (k ≫ ·) e).trans (IsIso.hom_inv_id _)⟩

lemma liftComparison (a : A.Strong) {B : MarkedDiagram (s.pull p) DKPresentation} (g : B.Strong)
    (m : A.pull p ⟶ B.post markedFunctor) (h : IsIso m) :
    ∀ᶠ P : SmallModelFamily in modelFilter, Nonempty ((modelLift P A).DiagramLift m) := by
  have ii :=
    (MarkedDiagram.isIso_iff (show (A.pull p).Strong from fun _ => a _)
        (B.strong_post markedFunctor g) m).mp h
  refine (modelFilter.all fun x => modelFilter.all fun i => modelFilter.mem
      ((B.pointedDiagram x).factor i).strict).mono
    (fun P v => ?_)
  choose t j e using fun x i => match_inModelFamily (P := P) (v x i) _ (ii x i)
  exact ⟨⟨g, t, j, e⟩⟩

def modelPresentation (P : SmallModelFamily) (a : A.Strong) :
    Presentations A (modelLift P A).projection :=
  toPresentation _ (isIso_modelLift_displayMap P a)

lemma commonRefinement_modelPresentation (a : A.Strong) {y : Presentations A b}
    (i : AdmitsStrongLift y) :
    ∀ᶠ P : SmallModelFamily in modelFilter, CommonRefinement y (modelPresentation P a) := by
  obtain ⟨S, _, f, z, c, t, h⟩ := i
  obtain ⟨B, m, k, g, rfl⟩ := toPresentation_exists z a h
  refine (liftComparison a g m k).mono fun P ⟨pass⟩ => CommonRefinement.of c pass.lift ?_
  exact ⟨rfl, t.trans (.of_hom (liftComparison_toPresentation (isIso_modelLift_displayMap P a) k pass).some)⟩

open _root_.CategoryTheory.Limits
variable [LocallySmall.{0} MarkedDG] [RoofContractibility]
  [SimplicialHomotopy.CoverConnectednessLaw]

theorem connected_of_descent (m : A.LiftCriterion) (r : EffectiveDescent A b) :
    CategoryTheory.IsConnected (Presentations A b) := by
  have conn : ∀ᶠ P : SmallModelFamily in modelFilter,
      CategoryTheory.IsConnected (CoverPullback (modelLift P A).projection b) := by
    refine (modelProjection_descent m).mono fun P ⟨c, k⟩ => ?_
    obtain ⟨X, _, lan, _⟩ :=
      ExtendsLeft.local_lan (modelLift P A).projection ((const _).obj (⊤_ SmallSSet))
    exact SimplicialHomotopy.CoverConnectednessLaw.connected c lan (r.unique X (k lan))
  have : Nonempty (Presentations A b) := by
    obtain ⟨P, _⟩ := conn.exists
    exact has_presentations r.descent (modelPresentation P m.strong)
  apply zigzag_isConnected
  intro y z
  obtain ⟨P, _, i, j⟩ :=
    (conn.and ((commonRefinement_modelPresentation m.strong (r.admitsStrongLift y)).and
    (commonRefinement_modelPresentation m.strong (r.admitsStrongLift z)))).exists
  exact i.zigzag r.descent j

end LiftComparison

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace LiftComparison
open DiagramLifting DKPresentation
open scoped _root_.OAI.CategoryTheory.DG.LiftComparison.ProductIndex
open scoped OAI.CategoryTheory.DG.ProductIndex

private lemma fuse {I J K L : Type} [SmallCategory I] [SmallCategory J]
    [SmallCategory K] [SmallCategory L] [HasProjections I] [HasProjections J] [HasProjections K]
      [HasProjections L]
    {f : I ⥤ J} {g : J ⥤ K} {h : K ⥤ L}
    (a : PreservesSlots f) (b : PreservesSlots g) (c : PreservesSlots h)
      (P : SplitDiagram L MarkedDG) :
    a.pullObj (b.pullObj (c.pullObj P)) = (a.comp (b.comp c)).pullObj P := rfl

variable {J S T E : Type} [SmallCategory J] [SmallCategory S] [SmallCategory T]
  [SmallCategory E] {s : MarkedSlots J} {A : MarkedDiagram s MarkedDG}

open _root_.CategoryTheory.Limits SimplexChain

attribute [local instance] DGCat.relativeDK

section
variable [HasLimitsOfSize.{0, 0} DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
  [HasCofFactorization DG.DGCat] [CofibrantUnit DG.DGCat] [CofCategory DG.DGCat]
    [MatchingAcyclicity DG.DGCat]
  [LeftProper DG.DGCat] [RelativeTensor DG.DGCat]

omit [HasLimitsOfSize.{0, 0} DG.DGCat] [CofibrantUnit DG.DGCat] [CofCategory DG.DGCat]
  [MatchingAcyclicity DG.DGCat] in
private lemma admitsStrongLift_strongReplacement {b : T ⥤ J}
    (a : A.Strong) (x : Presentations A b)
    (h : StrongReplacement.Admissible x.base) :
    AdmitsStrongLift x := by
  obtain ⟨S, _, f, Y, k, c, w, i⟩ :=
    StrongReplacement.existsStrongCover (x.segal (strong_pullDiagram a)) h
  obtain ⟨y, e, z⟩ := DiagramPresentation.forward ((along f).obj x) k w
  exact ⟨S, _, f, y, c, z, by rw [e]; exact i⟩

variable {p : E ⥤ J}

lemma admitsStrongLift_interval (a : A.Strong) (x : Presentations A (last E ⋙ p)) :
    AdmitsStrongLift x := by
  obtain ⟨y, e, z⟩ := DiagramPresentation.backward x (SplitDiagram.augmentation.app x.base)
    (SplitDiagram.weakEq_augmentation x.base)
  refine admitsStrongLift_of z (admitsStrongLift_strongReplacement a y ?_)
  rw [e]
  exact fun _ _ _ => SplitDiagram.UnderlyingCofibrant.cof_map_on_chains (s := s.pull p)
    (SplitDiagram.underlyingCofibrant_replacement _)

variable [Finality DG.DGCat] [FlatSections DG.DGCat]

lemma effectiveDescent_interval (a : A.Strong)
    (u : ∀ X, ContractibleSections X → ContractibleSections (p ⋙ X)) :
    EffectiveDescent A (last E ⋙ p) where
  descent := by
    intro S _ g c
    let t := s.pull (last E ⋙ p)
    have k := (covers_last S).comp c
    exact DiagramPresentation.zigzagEquivalence _ (StrictLifts.zigzagEquivalence_of_covers
        (t.preservesSlots_send (last S ⋙ g))
      (t.covers_send_activeCat k) (t.pull g).asphericNullary_chains (s.pull p).asphericNullary_chains _)
  admitsStrongLift := admitsStrongLift_interval a
  unique X x := ((covers_last E).unique_iff _).mpr (u X x)

local notation "Connected" => CategoryTheory.IsConnected

omit [HasLimitsOfSize.{0,0} DG.DGCat] [HasColimitsOfSize.{0,0} DG.DGCat]
  [HasCofFactorization DG.DGCat] [CofibrantUnit DG.DGCat] [CofCategory DG.DGCat] [MatchingAcyclicity DG.DGCat]
  [LeftProper DG.DGCat] [RelativeTensor DG.DGCat] [Finality DG.DGCat] [FlatSections DG.DGCat] in
private lemma connected {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} (w : ZigzagEquivalence F) (d : Connected D) : Connected C := by
  have : Nonempty C := ⟨(w.surj (Classical.arbitrary D)).choose⟩
  exact zigzag_isConnected (fun _ _ => w.obj_iff.mp (isPreconnected_zigzag ..))

variable [LocallySmall.{0} MarkedDG] [RoofContractibility]
  [SimplicialHomotopy.CoverConnectednessLaw]

lemma connected_interval (m : A.LiftCriterion) (u : ∀ X, ContractibleSections X →
      ContractibleSections (p ⋙ X)) :
    Connected (StrictLifts (pullDiagram A (last E ⋙ p))) :=
  connected (ZigzagEquivalence.equivalence (DiagramPresentation.includeStrictLifts _))
    (connected_of_descent m (effectiveDescent_interval m.strong u))

open _root_.OAI.CategoryTheory.DG.LiftComparison.ProductIndex _root_.CategoryTheory.Prod

theorem connectedFamilies (m : A.LiftCriterion) (g : AsphericNullary (SlotSubset (s.pull p)))
    (u : ∀ X, ContractibleSections X → ContractibleSections (p ⋙ X)) :
    DiagramConnected (StrictLifts (pullDiagram A p)) := by
  refine .mk' fun K _ => connected (ZigzagEquivalence.equiv
    (StrictLifts.equiv K (pullDiagram A p)).some.symm) ?_

  let π := fst E K
  let t := s.pull p
  let d := last (E × K)
  let f := (t.pull π).send d ⋙ ProductIndex.enter t K
  have h : PreservesSlots f :=
    ((t.pull π).preservesSlots_send d).comp (ProductIndex.preservesSlots t K)
  have c := h.covers_activeCat (((t.pull π).covers_send (covers_last _)).comp
    (AsphericCover.of_full_faithful _ (ProductIndex.surj _ _)))
  refine connected (StrictLifts.zigzagEquivalence_of_covers h c (t.pull π).asphericNullary_chains
    (ProductIndex.asphericNullary g K) _) ?_
  have e : h.pullObj (StrictLifts.constant K (pullDiagram A p)) =
      pullDiagram A (d ⋙ π ⋙ p) := by
    exact fuse h ProductIndex.preservesSlots_fst (s.preservesSlots_send p) A.splitDiagram
  rw [e]
  exact connected_interval m (p := π ⋙ p) (fun X x => (u X x).fst K)

theorem connectedInterval : MarkedLiftContractibility :=
  fun J _ s _ m => connectedFamilies m s.asphericNullary_chains
    (fun X => ((covers_last J).unique_iff X).mpr)

end

lemma coherentUnary_pull {J K : Type} [SmallCategory J] [SmallCategory K] [HasProjections J]
    [HasProjections K]
    {P : SplitDiagram J MarkedDG} {f : K ⥤ J} (g : P.CoherentUnary) (t : PreservesSlots f) :
    (t.pullObj P).CoherentUnary := by
  rintro x y a h ⟨i, _, r⟩
  refine g (t.active h) ⟨t.equivalence y i, trivial, fun j _ => ?_⟩
  obtain ⟨k, rfl⟩ := (t.equivalence y).surjective j
  rw [r k trivial]

lemma plain {X : SplitDiagram (SlotSubset s) MarkedDG} (i : X.Strong) (g : X.CoherentUnary)
    (h : ∀ x, s.mark x = ∅) :
    X.markedDiagram.LiftCriterion where
  strong := X.strong_markedDiagram (fun c => i c)
  limit c := ContractibleSections.of_terminal fun x => c.tip x fun j hj => by
    rw [h] at hj
    exact hj.elim
  coherentEnd f j := by
    rw [X.markedDiagram_op f j rfl]
    exact g (s.fullAt f j rfl).active
      ⟨⟨j, rfl⟩, trivial, fun k _ => Subtype.ext k.2⟩

open UnmarkedSlots

variable [HasLimitsOfSize.{0, 0} DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
  [HasCofFactorization DG.DGCat] [CofibrantUnit DG.DGCat] [CofCategory DG.DGCat]
    [MatchingAcyclicity DG.DGCat]
  [LeftProper DG.DGCat] [RelativeTensor DG.DGCat]
  [Finality DG.DGCat] [FlatSections DG.DGCat]
  [LocallySmall.{0} MarkedDG] [RoofContractibility] [SimplicialHomotopy.CoverConnectednessLaw]

theorem diagramConnected : StrictLiftContractibility := by
  intro J _ _ sj P i g
  let s := markedSlots J
  let l := s.preservesSlots_send (last J)
  let d := preservesSlots_evaluate J
  let X : SplitDiagram (SlotSubset s) MarkedDG := d.pullObj P
  have w := StrictLifts.zigzagEquivalence_of_covers (l.comp d)
    ((s.covers_send_activeCat (covers_last _)).comp (covers_activeCat J))
    s.asphericNullary_chains sj P
  have m : X.markedDiagram.LiftCriterion :=
    plain (i.pull d.toPreservesCuts) (coherentUnary_pull g d) (fun _ => rfl)
  have k := connectedInterval _ m
  rw [X.splitDiagram_markedDiagram] at k
  exact w.diagramConnected_of k

end LiftComparison

end

end OAI.CategoryTheory.DG
