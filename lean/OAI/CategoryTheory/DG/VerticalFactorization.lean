import OAI.CategoryTheory.DG.BarTotalization
import OAI.CategoryTheory.DG.LimitsOverBase
import OAI.CategoryTheory.DG.TensorAction

/-!
Maps of representations admit functorial factorizations with vertical trivial fibrations as the
right class.
-/

/-! Vertical lifting properties in `TotalRep`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TotalRepOver
open _root_.CategoryTheory Category Functor Limits
open RepLift
open DGModule hiding assoc
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

universe v u
variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat} {J : Type} [SmallCategory J]

open MorphismProperty

def verticalTrivialFibration (Q : D ⥤ DG.DGCat) : MorphismProperty (TotalRepOver Q) :=
  fun _ _ p => IsIso p.base ∧ trivialFib _ p.hom

lemma verticalTrivialFibration_iff {X Y : TotalRepOver Q} (p : X ⟶ Y) :
    verticalTrivialFibration Q p ↔ IsIso p.base ∧ trivialFib _ p.hom :=
  .rfl

lemma verticalTrivialFibration_fiber {d : D} {M N : DGModule (Q.obj d)} (p : M ⟶ N)
    (h : trivialFib _ p) :
    verticalTrivialFibration Q ((TotalRepOver.fiber Q d).map p) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 d)), ?_⟩
  change trivialFib _ ((total Q).map ((TotalRepOver.fiber Q d).map p)).hom
  rw [total_fiber_map]
  exact h

lemma cocartesian_llp {X Y : TotalRepOver Q} {i : X ⟶ Y} (h : Cocartesian (π Q) i) :
    (verticalTrivialFibration Q).llp i := by
  rintro A B p ⟨hp, _⟩
  constructor
  intro u v s
  let sq : CommSq u.base i.base p.base v.base := ⟨congrArg Hom.base s.w⟩
  obtain ⟨l, bl, e⟩ := (h u sq.lift sq.fac_left).exists
  exact ⟨⟨⟨l, e, h.ext
    (show (π Q).map l ≫ p.base = _ by erw [bl, sq.fac_right]; rfl)
    (by rw [← _root_.CategoryTheory.Category.assoc,e,s.w])⟩⟩⟩

lemma cartesian_lifting {X Y A B : TotalRepOver Q} {i : X ⟶ Y} {p : A ⟶ B}
    (hp : Cartesian (π Q) p) (h : HasLiftingProperty i.base p.base) :
    HasLiftingProperty i p := by
  constructor
  intro u v s
  let sq : CommSq u.base i.base p.base v.base := ⟨congrArg Hom.base s.w⟩
  obtain ⟨l, bl, e⟩ := (hp v sq.lift sq.fac_right).exists
  exact ⟨⟨⟨l, hp.ext
    (show i.base ≫ (π Q).map l = _ by erw [bl, sq.fac_left]; rfl)
    (by rw [_root_.CategoryTheory.Category.assoc,e,s.w]),e⟩⟩⟩

lemma lifting_via_verticalTrivialFibration {X Y A B : TotalRepOver Q} {i : X ⟶ Y}
    (hi : (verticalTrivialFibration Q).llp i) {p : A ⟶ B} (hp : trivialFib _ p.hom)
    (h : HasLiftingProperty i.base p.base) :
    HasLiftingProperty i p := by
  rw [← pull_factor p]
  have := hi _ (verticalTrivialFibration_fiber _ hp)
  have := cartesian_lifting (Q := Q) (i := i) (cartesian_pullArrow p.base B.rep) h
  infer_instance

lemma fiber_lift {c d : D} {M N : DGModule (Q.obj c)} {A B : DGModule (Q.obj d)}
    {i : M ⟶ N} (hi : cof _ i) {p : A ⟶ B} (hp : trivialFib _ p) :
    HasLiftingProperty ((TotalRepOver.fiber Q _).map i) ((TotalRepOver.fiber Q _).map p) := by
  constructor
  rintro ⟨k, u⟩ ⟨k', v⟩ s
  have b := congrArg Hom.base s.w
  change k ≫ 𝟙 _ = 𝟙 _ ≫ k' at b
  erw [comp_id, id_comp] at b
  subst k'
  have w := congrArg (total Q).map s.w
  rw [map_comp, map_comp, total_fiber_map, total_fiber_map] at w
  let q := (pull (Q.map k)).map p
  let sq : CommSq u i q v := ⟨eq_of_heq (Hom.mk.inj w).2⟩
  have := hi q (fun a => hp ((Q.map k).obj a))
  refine ⟨⟨⟨⟨k, sq.lift⟩, hom_ext_of_total (id_comp _) ?_, hom_ext_of_total (comp_id _) ?_⟩⟩⟩
  · rw [map_comp, total_fiber_map]
    exact TotalRepOver.Hom.ext rfl (heq_of_eq sq.fac_left)
  · rw [map_comp, total_fiber_map]
    exact TotalRepOver.Hom.ext rfl (heq_of_eq sq.fac_right)

lemma fiber_llp {c : D} {M N : DGModule (Q.obj c)} {i : M ⟶ N} (hi : cof _ i) :
    (verticalTrivialFibration Q).llp ((TotalRepOver.fiber Q _).map i) := by
  rintro A B p ⟨b, hp⟩
  rw [← pull_factor p]
  have := fiber_lift hi hp
  have := (cartesian_pullArrow (Q := Q) p.base B.rep).isIso b
  infer_instance

end TotalRepOver
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TotalRepOver
open _root_.CategoryTheory Category Functor Limits
open RepLift
open DGModule hiding assoc
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

universe v u
variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat} {J : Type} [SmallCategory J]

universe v' u'

variable {I : Type u'} [Category.{v'} I]

/-- Modules functorial over a base diagram. -/
structure RepDiagram (T : I ⥤ DG.DGCat) where
  obj : ∀ i, DGModule (T.obj i)
  map {i j} : (i ⟶ j) → ((TotalRep.fiber _).obj (obj i) ⟶ (TotalRep.fiber _).obj (obj j))
  base {i j} (f : i ⟶ j) : (map f).base = T.map f
  id (i) : map (𝟙 i) = 𝟙 _
  comp {i j k} (f : i ⟶ j) (g : j ⟶ k) : map (f ≫ g) = map f ≫ map g

namespace RepDiagram
open TotalRep

variable {T : I ⥤ DG.DGCat}

structure Hom (X Y : RepDiagram T) where
  app (i) : X.obj i ⟶ Y.obj i
  natural {i j} (f : i ⟶ j) :
    (TotalRep.fiber _).map (app i) ≫ Y.map f = X.map f ≫ (TotalRep.fiber _).map (app j)

variable {X Y Z S : RepDiagram T}

def Hom.thenDo (u : RepDiagram.Hom X Y) (v : RepDiagram.Hom Y Z) : RepDiagram.Hom X Z where
  app i := u.app i ≫ v.app i
  natural f := by rw [map_comp,map_comp,_root_.CategoryTheory.Category.assoc,v.natural,← _root_.CategoryTheory.Category.assoc,u.natural,_root_.CategoryTheory.Category.assoc]

variable (u : RepDiagram.Hom X Y) (v : RepDiagram.Hom X Z)

local instance (A : DG.DGCat) : PreservesColimitsOfShape WalkingSpan (TotalRep.fiber A) :=
  inferInstanceAs (PreservesColimitsOfShape WalkingSpan (TotalRepOver.fiber (𝟭 DG.DGCat) A))

lemma exists_pointwise_pushout :
    ∃ (W : RepDiagram T) (a : RepDiagram.Hom Y W) (b : RepDiagram.Hom Z W),
      ∀ i, IsPushout (u.app i) (v.app i) (a.app i) (b.app i) := by
  let p i := pushout (u.app i) (v.app i)
  let a i := (TotalRep.fiber _).map (pushout.inl (u.app i) (v.app i))
  let b i := (TotalRep.fiber _).map (pushout.inr (u.app i) (v.app i))
  have h i : IsPushout ((TotalRep.fiber _).map (u.app i))
      ((TotalRep.fiber _).map (v.app i)) (a i) (b i) :=
    (IsPushout.of_hasPushout ..).map _
  choose m ha hb using fun {i j} (f : i ⟶ j) =>
    (h i).exists_desc (Y.map f ≫ a j) (Z.map f ≫ b j)
      (by rw [← _root_.CategoryTheory.Category.assoc, u.natural, _root_.CategoryTheory.Category.assoc, (h j).w, ← _root_.CategoryTheory.Category.assoc, ← v.natural, _root_.CategoryTheory.Category.assoc])
  let W : RepDiagram T := {
    obj := p
    map := m
    base := fun f => (id_comp _).symm.trans <| (congrArg Hom.base (ha f)).trans <|
      (comp_id _).trans (Y.base f)
    id := fun i => (h i).hom_ext (by rw [ha, Y.id, id_comp, comp_id]) (by rw [hb, Z.id, id_comp, comp_id])
    comp := fun f g => (h _).hom_ext
      (by rw [ha, Y.comp, ← _root_.CategoryTheory.Category.assoc (a _) _ _, ha, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc, ha])
      (by rw [hb, Z.comp, ← _root_.CategoryTheory.Category.assoc (b _) _ _, hb, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc, hb])
  }

  exact ⟨W, ⟨fun _ => pushout.inl _ _, ha⟩, ⟨fun _ => pushout.inr _ _, hb⟩,
    fun _ => IsPushout.of_hasPushout ..⟩

variable {u v} {W : RepDiagram T} {a : RepDiagram.Hom Y W} {b : RepDiagram.Hom Z W}

lemma descend (h : ∀ i, IsPushout (u.app i) (v.app i) (a.app i) (b.app i))
    (c : RepDiagram.Hom Y S) (d : RepDiagram.Hom Z S)
    (e : ∀ i, u.app i ≫ c.app i = v.app i ≫ d.app i) :
    ∃ k : RepDiagram.Hom W S, (∀ i, a.app i ≫ k.app i = c.app i) ∧
      (∀ i, b.app i ≫ k.app i = d.app i) := by
  choose k hc hd using fun i => (h i).exists_desc _ _ (e i)
  refine ⟨⟨k, fun {i j} f => ?_⟩, hc, hd⟩
  apply ((h i).map (TotalRep.fiber _)).hom_ext
  · rw [← _root_.CategoryTheory.Category.assoc, ← map_comp, hc, c.natural,
        ← _root_.CategoryTheory.Category.assoc, a.natural, _root_.CategoryTheory.Category.assoc,
        ← map_comp, hc]
  · rw [← _root_.CategoryTheory.Category.assoc, ← map_comp, hd, d.natural,
        ← _root_.CategoryTheory.Category.assoc, b.natural, _root_.CategoryTheory.Category.assoc,
        ← map_comp, hd]

end RepDiagram
end TotalRepOver
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TotalRepOver
open _root_.CategoryTheory Category Functor Limits
open RepLift
open DGModule hiding assoc
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

universe v u
variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat} {J : Type} [SmallCategory J]

namespace RepDiagram
open TotalRep MorphismProperty
universe v' u'
variable {I : Type u'} [Category.{v'} I] {T : I ⥤ DG.DGCat}

section
variable {C : Type u} [Category.{v} C] [HasCofFactorization C] [Relative C] [HasBinaryCoproducts C]

structure Cylinder {X Z : C} (i j : X ⟶ Z) (p : Z ⟶ X) : Prop where
  left : i ≫ p = 𝟙 _
  right : j ≫ p = 𝟙 _
  weakEq : WeakEq j
  cof : cof C j
  both : DG.cof C (coprod.desc i j)

variable {E : Type u'} [Category.{v'} E] [HasCofFactorization E] [Relative E]
  [HasBinaryCoproducts E]

variable {X Y Z H : C} {i j : X ⟶ Z} {p : Z ⟶ X}

lemma Cylinder.map (t : Cylinder i j p) (F : C ⥤ E)
    [PreservesColimitsOfShape (Discrete WalkingPair) F]
    (h : PreservesTrivialCof F) : Cylinder (F.map i) (F.map j) (F.map p) where
  left := by rw [← map_comp,t.left,F.map_id]
  right := by rw [← map_comp,t.right,F.map_id]
  weakEq := (h.trivial _ ⟨t.cof, t.weakEq⟩).2
  cof := h.1.map t.cof
  both := by
    have e : coprod.desc (F.map i) (F.map j) =
        coprodComparison F X X ≫ F.map (coprod.desc i j) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, coprodComparison_inl_assoc, ← map_comp, coprod.inl_desc]
      · rw [coprod.inr_desc, coprodComparison_inr_assoc, ← map_comp, coprod.inr_desc]
    rw [e]
    exact (DG.cof E).comp_mem _ _ (llp_of_isIso _ _) (h.1.map t.both)

lemma Cylinder.transport [HasInitial C] (t : Cylinder i j p)
    {f : X ⟶ Y} (hf : Cofibrant Y) {a : Y ⟶ H} {b : Z ⟶ H}
    (s : IsPushout f j a b) :
    DG.cof C (i ≫ b) := by
  intro A B q hq
  have := hf _ hq
  have := t.both _ hq
  constructor
  intro u v sq
  let s₁ : CommSq (initial.to A) (initial.to Y) q (a ≫ v) := ⟨initial.hom_ext ..⟩

  let s₂ : CommSq (coprod.desc u (f ≫ s₁.lift)) (coprod.desc i j) q (b ≫ v) :=
    ⟨by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, sq.w,
            _root_.CategoryTheory.Category.assoc]
      · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, _root_.CategoryTheory.Category.assoc,
            s₁.fac_right,
          ← _root_.CategoryTheory.Category.assoc, s.w, _root_.CategoryTheory.Category.assoc]⟩
  obtain ⟨k, ak, bk⟩ := s.exists_desc s₁.lift s₂.lift
    (by rw [← coprod.inr_desc_assoc i j, s₂.fac_left, coprod.inr_desc])
  exact ⟨⟨⟨k, by rw [_root_.CategoryTheory.Category.assoc,bk,← coprod.inl_desc_assoc i j,s₂.fac_left,coprod.inl_desc],
    s.hom_ext (by rw [← _root_.CategoryTheory.Category.assoc,ak,s₁.fac_right]) (by rw [← _root_.CategoryTheory.Category.assoc,bk,s₂.fac_right])⟩⟩⟩

end

lemma cylinder_chain (X : Cochain) : ∃ (Z : Cochain) (i j : X ⟶ Z) (p : Z ⟶ X), Cylinder i j p := by
  obtain ⟨Z, k, p, e, hk, hp⟩ := factorizationData (cof Cochain) (trivialFib Cochain)
    (coprod.desc (𝟙 X) (𝟙 X))
  have h : (coprod.inr ≫ k) ≫ p = 𝟙 _ := by rw [_root_.CategoryTheory.Category.assoc,e,coprod.inr_desc]
  refine ⟨Z, coprod.inl ≫ k,coprod.inr ≫ k,p,by rw [_root_.CategoryTheory.Category.assoc,e,coprod.inl_desc],h,
    (trivialFib_weakEq hp).left.mp (h.symm ▸ WeakEq.id _), ?_, ?_⟩
  · rw [Chains.cof_iff]
    have : Mono ((coprod.inr ≫ k) ≫ p) := by rw [h]; infer_instance
    exact mono_of_mono _ p

  · have : coprod.desc (coprod.inl ≫ k) (coprod.inr ≫ k) = k :=
      coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
    rw [this]
    exact hk

def Factors {M N : RepDiagram T} (f : RepDiagram.Hom M N) : Prop :=
  ∃ (W : RepDiagram T) (l : RepDiagram.Hom M W) (r : RepDiagram.Hom W N),
    ∀ k, l.app k ≫ r.app k = f.app k ∧ cof _ (l.app k) ∧ trivialFib _ (r.app k)

lemma factors_of_cylinder {M N X Y Z : RepDiagram T} (f : RepDiagram.Hom M N)
    (x : RepDiagram.Hom X M) (y : RepDiagram.Hom Y N) (g : RepDiagram.Hom X Y)
    (e : ∀ k, g.app k ≫ y.app k = x.app k ≫ f.app k)
    (wx : ∀ k, WeakEq (x.app k))
    (wy : ∀ k, WeakEq (y.app k))
    (ey : ∀ k, Epi (y.app k))
    (fy : ∀ k, Cofibrant (Y.obj k))
    (i j : RepDiagram.Hom X Z) (p : RepDiagram.Hom Z X)
    (t : ∀ k, Cylinder (i.app k) (j.app k) (p.app k)) :
    Factors f := by
  obtain ⟨H, a, b, h⟩ := exists_pointwise_pushout g j
  obtain ⟨m, ha, hb⟩ := descend h y (p.thenDo (x.thenDo f)) (by
    intro k
    change _ = _ ≫ p.app k ≫ x.app k ≫ f.app k
    rw [e, ← _root_.CategoryTheory.Category.assoc (j.app k), (t k).right, id_comp])
  obtain ⟨W, l, n, s⟩ := exists_pointwise_pushout x (i.thenDo b)
  obtain ⟨r, hl, hn⟩ := descend s f m (by
    intro k
    change _ = (i.app k ≫ b.app k) ≫ _
    rw [_root_.CategoryTheory.Category.assoc, hb]
    change _ = _ ≫ p.app k ≫ x.app k ≫ f.app k
    rw [← _root_.CategoryTheory.Category.assoc (i.app k), (t k).left, id_comp])

  refine ⟨W, l, r, fun k => ?_⟩
  have c : cof _ ((i.thenDo b).app k) := (t k).transport (fy k) (h k)
  refine ⟨hl k, IsStableUnderCobaseChange.of_isPushout (s k) c, ?_⟩
  have wn := LeftProper.cobase (s k).flip c (wx k)
  have := CofCategory.push (C := DGModule (T.obj k))
  have wa : WeakEq (a.app k) :=
    (IsStableUnderCobaseChange.of_isPushout
      (P := cof _ ⊓ equivs _) (h k) ⟨(t k).cof, (t k).weakEq⟩).2
  have u : (a.app k ≫ n.app k) ≫ r.app k = y.app k := by rw [_root_.CategoryTheory.Category.assoc,hn,ha]
  have w := (wa.comp wn).right.mp (by rw [u]; exact wy k)
  have : Epi (r.app k) :=
    have _ : Epi ((a.app k ≫ n.app k) ≫ r.app k) := by rw [u]; exact ey k
    epi_of_epi (a.app k ≫ n.app k) _
  exact (DGModule.trivialFib_iff _).mpr (fun a => ⟨(DGModule.epi_iff _).mp this a, w a⟩)

end RepDiagram
end TotalRepOver
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BarResolution

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains
open Category SimplicialTotal

namespace TotalLift

open SimplicialObject.Augmented

attribute [local irreducible] realize constAug

lemma epi_extra {X : SimplicialObject.Augmented Cochain} (d : X.ExtraDegeneracy) :
    Epi X.hom := by

  refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ (fun i => ?_)
  let f : Opposite.op ({ len := 0 } : SimplexCategory) ⟶ i := Quiver.Hom.op (Classical.arbitrary _)
  have : Epi ((d.s' ≫ X.left.map f) ≫ X.hom.app i) := by
    erw [assoc, X.hom.naturality, ← assoc, d.s'_comp_ε]
    exact inferInstanceAs (Epi (𝟙 _))
  exact epi_of_epi (d.s' ≫ X.left.map f) _

variable (t : OplaxLift)

lemma epi_leg (X a) : Epi (leg t.counit X a) := by
  rw [base_leg]
  exact epi_extra ((OplaxLift.freeExtension.extra t).map (OplaxLift.evaluation X a))

lemma epi_augmentation (X) : Epi ((augmentation t.counit).module X) := by
  rw [DGModule.epi_iff]
  intro a
  have := epi_leg t X a
  exact (Chains.epi_iff _).mp
    (inferInstanceAs (Epi (realize.map (leg t.counit X a) ≫ constAug.app _)))

end TotalLift

lemma epi_resolution (X) : Epi (resolution.augmentation.module X) :=
  TotalLift.epi_augmentation identityOplaxLift X

end BarResolution
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TotalRepOver
open _root_.CategoryTheory Category Functor Limits
open RepLift
open DGModule hiding assoc
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

universe v u
variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat} {J : Type} [SmallCategory J]

namespace RepDiagram
open TotalRep MorphismProperty
universe v' u'
variable {I : Type u'} [Category.{v'} I] {T : I ⥤ DG.DGCat}

open MonoidalCategory

variable (X : RepDiagram T)

def tensorChain (C : Cochain) : RepDiagram T where
  obj i := (tensored.obj (X.obj i)).obj C
  map f := (TotalRep.tensorChain C).map (X.map f)
  base f := X.base f
  id i := by rw [X.id,(TotalRep.tensorChain C).map_id]; rfl
  comp f g := by rw [X.comp,map_comp]

def mapChain {C D : Cochain} (h : C ⟶ D) : RepDiagram.Hom (X.tensorChain C) (X.tensorChain D) where
  app i := (tensored.obj (X.obj i)).map h
  natural f := (TensorChain.mapChain_natural h (X.map f)).symm

def unitMap : RepDiagram.Hom (X.tensorChain (𝟙_ Cochain)) X where
  app _ := (tensorRightUnit _).hom
  natural f := (TensorChain.unitMap_natural (X.map f)).symm

instance (i) : IsIso (X.unitMap.app i) := (tensorRightUnit _).isIso_hom

variable (d : BarResolution.Resolution)

abbrev totalObj (i) := (TotalRep.fiber _).obj (X.obj i)

def resolve : RepDiagram T where
  obj i := d.oplaxLift.M (X.totalObj i)
  map f := d.R.map (X.map f)
  base f := X.base f
  id i := by rw [X.id,d.R.map_id]; rfl
  comp f g := by rw [X.comp,map_comp]

def aug : RepDiagram.Hom (X.resolve d) X where
  app i := d.augmentation.module (X.totalObj i)
  natural f := (d.aug.naturality (X.map f)).symm

variable {X} {Y : RepDiagram T} (k : RepDiagram.Hom X Y)

def resolveMap : RepDiagram.Hom (X.resolve d) (Y.resolve d) where
  app i := (d.R.map ((TotalRep.fiber _).map (k.app i))).hom
  natural f := by
    change d.R.map ((TotalRep.fiber _).map (k.app _)) ≫ d.R.map _ =
      d.R.map _ ≫ d.R.map ((TotalRep.fiber _).map (k.app _))
    rw [← d.R.map_comp, ← d.R.map_comp, k.natural]

lemma natural (i) :
    (resolveMap d k).app i ≫ (Y.aug d).app i =
      (X.aug d).app i ≫ k.app i := by
  have e := d.aug.naturality ((TotalRep.fiber _).map (k.app i))
  exact TotalRepOver.fiber_injective (Q := 𝟭 DG.DGCat) e

lemma factors_of_epi (epi : ∀ p, Epi (d.augmentation.module p)) : Factors k := by
  let R := X.resolve d
  obtain ⟨Z, a, b, p, t⟩ := cylinder_chain (𝟙_ Cochain)
  refine factors_of_cylinder k (R.unitMap.thenDo (X.aug d)) (Y.aug d)
    (R.unitMap.thenDo (resolveMap d k)) ?_
    (fun i => (WeakEq.iso _).comp (d.weakEq_module _))
    (fun _ => d.weakEq_module _) (fun _ => epi _)
    (fun i => (free_iff _).mpr (d.hp (Y.totalObj i)))
    (R.mapChain a) (R.mapChain b) (R.mapChain p)
    (fun i => t.map _ (preservesTrivialCof_tensored (d.hp (X.totalObj i))))
  intro i
  change (R.unitMap.app i ≫ _) ≫ _ = (R.unitMap.app i ≫ _) ≫ _
  rw [_root_.CategoryTheory.Category.assoc, natural, _root_.CategoryTheory.Category.assoc]

lemma factors : Factors k :=
  factors_of_epi BarResolution.resolution k BarResolution.epi_resolution

end RepDiagram
end TotalRepOver
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TotalRepOver
open _root_.CategoryTheory Category Functor Limits
open RepLift
open DGModule hiding assoc
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

universe v u
variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat} {J : Type} [SmallCategory J]

open MorphismProperty

universe v' u'

lemma verticalTrivialFibration_factor {I : Type u'} [Category.{v'} I] {A B : I ⥤ TotalRepOver Q}
    (g : A ⟶ B) :
    ∃ (Z : I ⥤ TotalRepOver Q) (a : A ⟶ Z) (b : Z ⟶ B),
      a ≫ b = g ∧ (∀ i, (verticalTrivialFibration Q).llp (a.app i)) ∧
        (∀ i, verticalTrivialFibration Q (b.app i)) := by
  let r := B ⋙ π Q
  let G i := TotalRepOver.fiber Q (r.obj i)
  let M (i) := (push (Q.map (g.app i).base)).obj (A.obj i).rep
  let p (i) : A.obj i ⟶ (G i).obj (M i) := pushArrow Q _ _
  have h (i) : Cocartesian (π Q) (p i) := cocartesian_pushArrow _ _
  choose m bm hm using fun {i j} (f : i ⟶ j) =>
    (h i (A.map f ≫ p j) (r.map f) (congrArg Hom.base (g.naturality f).symm)).exists
  have on {i j} (f : i ⟶ j) : (m f).base = (B.map f).base := bm f
  have mi i : m (𝟙 i) = 𝟙 _ :=
    (h i).ext ((bm _).trans (r.map_id _)) (by rw [hm, A.map_id, id_comp, comp_id])
  have mc {i j k} (f : i ⟶ j) (l : j ⟶ k) : m (f ≫ l) = m f ≫ m l :=
    (h i).ext (by rw [map_comp,bm,bm,bm,r.map_comp]) (by rw [hm,A.map_comp,
      ← _root_.CategoryTheory.Category.assoc (p _), hm, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc, hm])

  let X : RepDiagram (r ⋙ Q) :=
    ⟨M, fun f => (total Q).map (m f), fun f => congrArg Q.map (bm f),
      fun i => by rw [mi,(total Q).map_id]; rfl, fun _ _ => by rw [mc,map_comp]⟩
  let Y : RepDiagram (r ⋙ Q) :=
    ⟨fun i => (B.obj i).rep, fun f => (total Q).map (B.map f), fun _ => rfl,
      fun _ => by rw [B.map_id,(total Q).map_id]; rfl, fun _ _ => by rw [map_comp,map_comp]⟩
  let d (i) := pushed (g.app i)
  have dp (i) : p i ≫ (G i).map (d i) = g.app i := push_factor _
  let k : RepDiagram.Hom X Y := ⟨d, fun {i j} f => by
    have e : (G i).map (d i) ≫ B.map f = m f ≫ (G j).map (d j) :=
      (h i).ext ((id_comp _).trans (((comp_id _).trans (on f))).symm) (by
        rw [← _root_.CategoryTheory.Category.assoc, dp, ← _root_.CategoryTheory.Category.assoc, hm, _root_.CategoryTheory.Category.assoc, dp, g.naturality])
    have t := congrArg (total Q).map e
    erw [map_comp, (total Q).map_comp (m f), total_fiber_map, total_fiber_map] at t
    exact t⟩
  obtain ⟨W, u, v, s⟩ := RepDiagram.factors k
  let Z : I ⥤ TotalRepOver Q := {
    obj := fun i => (G i).obj (W.obj i)
    map := fun f => lift (r.map f) (W.map f) (W.base f).symm
    map_id := fun i => hom_ext_of_total (r.map_id _) (by rw [total_lift, (total Q).map_id]; exact W.id i)
    map_comp := fun f l => hom_ext_of_total (r.map_comp f l) (by
      rw [(total Q).map_comp, total_lift, total_lift, total_lift]; exact W.comp f l)
  }
  have tz {i j} (f : i ⟶ j) : (total Q).map (Z.map f) = W.map f :=
    total_lift (X := Z.obj i) (Y := Z.obj j) (r.map f) (W.map f) (W.base f).symm
  let a : A ⟶ Z := {
    app := fun i => p i ≫ (G i).map (u.app i)
    naturality := fun i j f => by
      rw [← _root_.CategoryTheory.Category.assoc, ← hm, _root_.CategoryTheory.Category.assoc,
          _root_.CategoryTheory.Category.assoc]
      refine congrArg _ (hom_ext_of_total (((comp_id _).trans (on f)).trans (id_comp _).symm) ?_)
      erw [map_comp, map_comp, tz, total_fiber_map, total_fiber_map]
      exact (u.natural f).symm
  }
  let b : Z ⟶ B := {
    app := fun i => (G i).map (v.app i)
    naturality := fun i j f =>
      hom_ext_of_total ((comp_id _).trans (id_comp _).symm) (by
        erw [map_comp, map_comp, tz, total_fiber_map, total_fiber_map]
        exact (v.natural f).symm)
  }
  exact ⟨Z, a, b, NatTrans.ext (funext fun i => by
    change (p i ≫ _) ≫ _ = _
    erw [_root_.CategoryTheory.Category.assoc, ← map_comp, (s i).1]
    exact dp i), fun i =>
      (verticalTrivialFibration Q).llp.comp_mem _ _ (cocartesian_llp (h i)) (fiber_llp (s i).2.1),
    fun i => verticalTrivialFibration_fiber _ (s i).2.2⟩

instance :
    HasFunctorialFactorization (verticalTrivialFibration Q).llp (verticalTrivialFibration Q) := by
  obtain ⟨Z, a, b, e, h, j⟩ := verticalTrivialFibration_factor (Q := Q) Arrow.leftToRight
  exact ⟨⟨⟨Z, a, b, e, h, j⟩⟩⟩

end TotalRepOver
end

end OAI.CategoryTheory.DG
