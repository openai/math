import OAI.CategoryTheory.DG.FiberwiseKanExtension
import OAI.CategoryTheory.DG.LocalDiagramEquivalence

/-!
Homotopy colimits over a prism action define a reflection onto diagrams local for the insertion
maps.
-/

/-! ## Finality of extending a prism -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open _root_.CategoryTheory.Prod

variable {I J : Type} [SmallCategory I] [SmallCategory J]

/-- Cylinder in the source has an interval parameter. -/
structure PrismCylinder (F : I ⥤ Topology.Prismᵒᵖ) where
  span : I ⥤ I
  inflate : F ⟶ span ⋙ F
  start : span ⟶ 𝟭 I
  finish : span ⟶ 𝟭 I
  retractStart (i) : inflate.app i ≫ F.map (start.app i) = 𝟙 _
  time (i) : (F.obj (span.obj i)).unop ⟶ Topology.Prism.interval
  natural {i j} (f : i ⟶ j) : (F.map (span.map f)).unop ≫ time i = time j
  zero (i) (x : (F.obj i).unop) :
    time i ((F.map (start.app i)).unop x) = 0
  one (i) (x : (F.obj i).unop) :
    time i ((F.map (finish.app i)).unop x) = 1

namespace PrismCylinder

variable {F : I ⥤ Topology.Prismᵒᵖ} (s : PrismCylinder F)

private def shrinkHom {p : Topology.Prismᵒᵖ} (a : StructuredArrow p F) :
    p ⟶ F.obj (s.span.obj a.right) :=
  (Topology.Prism.interpolationMap (a.hom ≫ s.inflate.app a.right).unop
    (Topology.Prism.const _ (Topology.Prism.point p.unop)) (s.time a.right)).op

private lemma shrinkHom_nat {p : Topology.Prismᵒᵖ} {a b : StructuredArrow p F} (f : a ⟶ b) :
    s.shrinkHom a ≫ F.map (s.span.map f.right) = s.shrinkHom b := by
  have e : (a.hom ≫ s.inflate.app a.right) ≫ F.map (s.span.map f.right) =
      b.hom ≫ s.inflate.app b.right := by
    rw [← StructuredArrow.w f, assoc, assoc, s.inflate.naturality]; rfl
  refine Quiver.Hom.unop_inj (Topology.Prism.ext fun x => ?_)
  change Topology.Prism.interpolation (((a.hom ≫ s.inflate.app a.right) ≫
      F.map (s.span.map f.right)).unop x) (Topology.Prism.point p.unop)
      (((F.map (s.span.map f.right)).unop ≫ s.time a.right) x) = _
  rw [e, s.natural]
  rfl

private def shrink (p : Topology.Prismᵒᵖ) : StructuredArrow p F ⥤ StructuredArrow p F where
  obj a := StructuredArrow.mk (s.shrinkHom a)
  map f := StructuredArrow.homMk _ (s.shrinkHom_nat f)
  map_id _ := StructuredArrow.hom_ext _ _ (s.span.map_id _)
  map_comp _ _ := StructuredArrow.hom_ext _ _ (s.span.map_comp _ _)

lemma homotopyFinal (s : PrismCylinder F) (h : Aspheric I) : HomotopyFinal F := by
  intro p
  let u := StructuredArrow.proj p F
  let v : I ⥤ StructuredArrow p F := {
    obj i := StructuredArrow.mk (Topology.Prism.const (F.obj i).unop (Topology.Prism.point p.unop)).op
    map f := StructuredArrow.homMk f rfl }
  let a : s.shrink p ⟶ 𝟭 _ := {
    app x := StructuredArrow.homMk (s.start.app x.right)
      (Quiver.Hom.unop_inj (Topology.Prism.ext fun z => by
        change Topology.Prism.interpolation (((x.hom ≫ s.inflate.app x.right) ≫
          F.map (s.start.app x.right)).unop z) (Topology.Prism.point p.unop)
          (s.time x.right ((F.map (s.start.app x.right)).unop z)) = _
        rw [s.zero, Topology.Prism.interpolation_zero, assoc, s.retractStart, comp_id]
        rfl))
    naturality _ _ f := StructuredArrow.hom_ext _ _ (s.start.naturality f.right) }

  let b : s.shrink p ⟶ u ⋙ v := {
    app x := StructuredArrow.homMk (s.finish.app x.right)
      (Quiver.Hom.unop_inj (Topology.Prism.ext fun z => by
        change Topology.Prism.interpolation _ (Topology.Prism.point p.unop)
          (s.time x.right ((F.map (s.finish.app x.right)).unop z)) = _
        rw [s.one, Topology.Prism.interpolation_one]
        rfl))
    naturality _ _ f := StructuredArrow.hom_ext _ _ (s.finish.naturality f.right) }
  exact h.retract u v ((Zigzag.of_hom b).symm.trans (.of_hom a))

end PrismCylinder

namespace PrismAction

def initialUnit : Limits.IsInitial (Opposite.op Topology.Prism.unit) :=
  Limits.IsInitial.ofUniqueHom
    (fun p => (Topology.Prism.const p.unop (Topology.Prism.point Topology.Prism.unit)).op)
    (fun _ _ => Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..))

lemma asphericPrism : Aspheric Topology.Prismᵒᵖ := .isInitial initialUnit

private abbrev cylinder := sectL Topology.Prismᵒᵖ (Opposite.op Topology.Prism.interval) ⋙ join

private def grow : 𝟭 _ ⟶ cylinder where
  app p := inL p _
  naturality _ _ _ := rfl

private def endAt (t : Topology.Prism.interval) : cylinder ⟶ 𝟭 _ where
  app p := (Topology.Prism.onLeft p.unop t).op
  naturality _ _ _ := rfl

lemma homotopyFinal_join_left (p : Topology.Prismᵒᵖ) : HomotopyFinal (sectR p _ ⋙ join) := by
  exact PrismCylinder.homotopyFinal {
    span := cylinder
    inflate := whiskerRight grow (sectR p _ ⋙ join)
    start := endAt 0
    finish := endAt 1
    retractStart _ := rfl
    time q := Topology.Prism.snd _ _ ≫ Topology.Prism.snd _ _
    natural _ := rfl
    zero _ _ := rfl
    one _ _ := rfl
  } asphericPrism

lemma homotopyFinal_join : HomotopyFinal join := by
  let e := 𝟙 (𝟭 Topology.Prismᵒᵖ)
  exact PrismCylinder.homotopyFinal {
    span := (𝟭 _).prod cylinder
    inflate := whiskerRight (e.prod grow) join
    start := e.prod (endAt 0)
    finish := e.prod (endAt 1)
    retractStart _ := rfl
    time z := Topology.Prism.snd _ _ ≫ Topology.Prism.snd _ _
    natural _ := rfl
    zero _ _ := rfl
    one _ _ := rfl
  } (asphericPrism.prod asphericPrism)

def joinAdj : join ⊣ diag Topology.Prismᵒᵖ :=
  Adjunction.mkOfHomEquiv {
    homEquiv z _ := {
      toFun f := (inL z.1 z.2 ≫ f) ×ₘ (inR z.1 z.2 ≫ f)
      invFun g := (Topology.Prism.liftProd g.1.unop g.2.unop).op
      left_inv _ := rfl
      right_inv _ := rfl }
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right _ _ := rfl }

lemma homotopyFinal_diag : HomotopyFinal (diag Topology.Prismᵒᵖ) :=
  HomotopyFinal.of_adjunction joinAdj

def fstAdj (I : Type) [SmallCategory I] :
    sectL I (Opposite.op Topology.Prism.unit) ⊣ fst I Topology.Prismᵒᵖ :=
  Adjunction.mkOfHomEquiv {
    homEquiv _ z := {
      toFun f := f.1
      invFun g := g ×ₘ initialUnit.to z.2
      left_inv _ := Prod.hom_ext rfl (initialUnit.hom_ext _ _)
      right_inv _ := rfl }
    homEquiv_naturality_left_symm _ _ := Prod.hom_ext rfl (initialUnit.hom_ext _ _)
    homEquiv_naturality_right _ _ := rfl }

lemma homotopyFinal_fst (I : Type) [SmallCategory I] : HomotopyFinal (fst I Topology.Prismᵒᵖ) :=
  HomotopyFinal.of_adjunction (fstAdj I)

end PrismAction

end

end OAI.CategoryTheory.DG

/-! ## Weights for `DiskEmbedding` -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open _root_.CategoryTheory.Prod

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {C : Type u} [Category.{v} C] [Relative C]
  {m : PrismAction J}

lemma PrismAction.isLocal_iff_inverts {X : J ⥤ C} : m.IsLocal X ↔ Inverts m.entries X := by
  constructor
  · intro h i j f hf
    cases hf
    exact h _ _
  · exact fun h j p => h _ (.ray j p)

lemma PrismAction.IsLocal.inverts {X : J ⥤ C} (h : m.IsLocal X) : Inverts m.entries X :=
  isLocal_iff_inverts.mp h

lemma Inverts.here {X : J ⥤ C} (h : Inverts m.entries X) :
    m.IsLocal X :=
  PrismAction.isLocal_iff_inverts.mpr h

lemma PrismAction.isLocal_iso_iff [Saturated C] {X Y : J ⥤ C} (m : PrismAction J)
    (f : DerivedHom X Y) [IsIso f] :
    m.IsLocal X ↔ m.IsLocal Y := by
  rw [isLocal_iff_inverts, inverts_iso_iff _ f, ← isLocal_iff_inverts]

/-- Test the restriction on `SmallSSet`-valued diagrams. -/
abbrev PrismAction.LocalSpaceEquiv (m : PrismAction J) (W : MorphismProperty I) (u : I ⥤ J) :=
  LocalDiagramEquiv SmallSSet W m.entries u

lemma PrismAction.localSpaceEquiv_trivialAction (W : MorphismProperty I) (u : I ⥤ J) :
    (trivialAction J).LocalSpaceEquiv W u ↔ LocalDiagramEquiv SmallSSet W ⊥ u :=
  ⟨fun h => h.retarget _ (fun _ => iff_of_true (isLocal_trivialAction _).inverts (inverts_bot _)),
   fun h => h.retarget _ (fun _ => iff_of_true (inverts_bot _) (isLocal_trivialAction _).inverts)⟩

abbrev PrismAction.weight (m : PrismAction J) (x y : J) : Topology.Prismᵒᵖ ⥤ Type :=
  m.rays y ⋙ coyoneda.obj (.op x)

/-- Applying a functor, on outgoing arrows. -/
def PrismAction.seeArrows (u : I ⥤ J) (i : I) :
    coyoneda.obj (.op i) ⟶ u ⋙ coyoneda.obj (.op (u.obj i)) where
  app _ := ↾(u.map)
  naturality _ _ f := by
    ext g
    exact u.map_comp g f

abbrev PrismAction.compareWeight (m : PrismAction I) (u : I ⥤ J) (x y : I) :
    m.weight x y ⟶ m.rays y ⋙ u ⋙ coyoneda.obj (.op (u.obj x)) :=
  whiskerLeft (m.rays y) (seeArrows u x)

/-- Full faithfulness on weights. -/
def PrismAction.WeightFF (m : PrismAction I) (u : I ⥤ J) : Prop :=
  ∀ x y, Resolves (m.compareWeight u x y)

variable {A B : Type} [SmallCategory A] [SmallCategory B] (m)

/-- Extend a test diagram prismatically. -/
abbrev PrismAction.alongAction (l : A ⥤ J) : A × Topology.Prismᵒᵖ ⥤ J :=
  l.prod (𝟭 _) ⋙ m.action

abbrev PrismAction.pullWeight (x : J) (l : A ⥤ J) : A × Topology.Prismᵒᵖ ⥤ Type :=
  m.alongAction l ⋙ coyoneda.obj (.op x)

abbrev PrismAction.widen {l : A ⥤ J} {r : B ⥤ J} (k : A ⥤ B) (α : l ⟶ k ⋙ r) :
    m.alongAction l ⟶ k.prod (𝟭 _) ⋙ m.alongAction r :=
  whiskerRight (α.prod (𝟙 _)) m.action

abbrev PrismAction.weightMap {l : A ⥤ J} {r : B ⥤ J} (x : J)
    (k : A ⥤ B) (α : l ⟶ k ⋙ r) :
    m.pullWeight x l ⟶ k.prod (𝟭 _) ⋙ m.pullWeight x r :=
  whiskerRight (m.widen k α) (coyoneda.obj (.op x))

/-- Discrete weight test from x. -/
def PrismAction.WeightTest {l : A ⥤ J} {r : B ⥤ J} (x : J)
    (k : A ⥤ B) (α : l ⟶ k ⋙ r) : Prop :=
  DiscreteHocolimEquiv _ (m.weightMap x k α)

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

lemma Resolves.whisker_transport {u v : I ⥤ J} (e : u ≅ v)
    {H L : J ⥤ Type} {α : H ⟶ L} (h : Resolves (whiskerLeft v α)) :
    Resolves (whiskerLeft u α) := by
  rw [← (Resolves.iso (isoWhiskerRight e L).hom).before_iff]
  convert (Resolves.iso (isoWhiskerRight e H).hom).trans h using 1
  exact NatTrans.ext (funext fun i => (α.naturality (e.hom.app i)).symm)

namespace PrismAction
variable {m : PrismAction I} {n : PrismAction J} {u : I ⥤ J} {v : J ⥤ K}

open _root_.CategoryTheory.Prod

lemma Commutes.on_rays (c : m.Commutes n u) (y : I) :
    Nonempty (m.rays y ⋙ u ≅ n.rays (u.obj y)) := by
  obtain ⟨e, _⟩ := c
  refine ⟨NatIso.ofComponents (fun p => e.app (y, p)) ?_⟩
  intro p q f
  have h := e.hom.naturality (𝟙 y ×ₘ f)
  change _ = _ ≫ n.action.map (u.map (𝟙 y) ×ₘ f) at h
  rw [u.map_id] at h
  exact h

lemma WeightFF.seq (hu : m.WeightFF u) (c : m.Commutes n u) (hv : n.WeightFF v) :
    m.WeightFF (u ⋙ v) := by
  intro x y
  obtain ⟨e⟩ := c.on_rays y
  have h : Resolves (whiskerLeft (m.rays y ⋙ u) (seeArrows v (u.obj x))) :=
    .whisker_transport e (hv _ _)
  exact (hu x y).trans h

end PrismAction

end

end OAI.CategoryTheory.DG

/-!
## `PrismReflection` universal and pointwise properties

A general localization calculated by prisms.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open _root_.CategoryTheory.Prod

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {C : Type u} [Category.{v} C] [Relative C]
  {X Y Z : J ⥤ C}

lemma IsLan.fst_res [Finality C] [PointwiseConservative C] [ExtendsLeft C]
    {T : J × K ⥤ C} {f : DerivedHom T (fst J K ⋙ Y)} (hf : IsLan (fst J K) f)
    (u : I ⥤ J) :
    IsLan (fst I K) (Y := u ⋙ Y) (res (u.prod (𝟭 K)) f) := by
  have s := (IsStrictPullback.prod_left u K).flip
  erw [← (squareMap_same s.w f).eq]
  exact hf.base_change (AsphericLifts.fst J K) s

abbrev HocolimIso (f : DerivedHom X Y) := HocolimEquiv (𝟭 J) (Y := Y) f

namespace HocolimIso

lemma iso (f : DerivedHom X Y) [IsIso f] : HocolimIso f := HocolimEquiv.id_of_iso f

lemma left {g : DerivedHom Y Z} (hg : HocolimIso g) (f : DerivedHom X Y) :
    HocolimIso (f ≫ g) ↔ HocolimIso f := by
  simpa only [res_id] using! HocolimEquiv.before_iff hg (𝟭 J) f

lemma right {f : DerivedHom X Y} (hf : HocolimIso f) (g : DerivedHom Y Z) :
    HocolimIso (f ≫ g) ↔ HocolimIso g := by
  simpa only [res_id] using! HocolimEquiv.then_iff hf (𝟭 J) (Z := Z) g

lemma comp {f : DerivedHom X Y} {g : DerivedHom Y Z} (hf : HocolimIso f) (hg : HocolimIso g) :
    HocolimIso (f ≫ g) :=
  (hf.right g).mpr hg

lemma prefix_match {f : DerivedHom X Y} (hf : HocolimIso f) (u : J ⥤ I)
    {R : I ⥤ C} (g : DerivedHom Y (u ⋙ R)) :
    HocolimEquiv u (f ≫ g) ↔ HocolimEquiv u g := by
  simpa only [res_id] using! HocolimEquiv.then_iff hf u g

lemma test (f : DerivedHom X Y) {z : C} {p : DerivedHom Y ((const J).obj z)} (hp : IsHocolim p) :
    HocolimIso f ↔ IsHocolim (f ≫ p) := by
  simpa only [HocolimEquiv.pull, res_id] using! HocolimEquiv.test (𝟭 J) f hp

lemma of_preservesHocolim {u v : I ⥤ J} (hu : PreservesHocolim u X) (hv : PreservesHocolim v X)
    (α : u ⟶ v) :
    HocolimIso (ho (whiskerRight α X)) := by
  apply (hv.prefix_iff (𝟭 I) _).mp
  simpa only [id_comp] using! HocolimEquiv.mate hu α

end HocolimIso

def sectRMap (K : Type) [SmallCategory K] {j j' : J} (g : j ⟶ j') :
    sectR j K ⟶ sectR j' K where
  app k := g ×ₘ 𝟙 k
  naturality _ _ a := Prod.hom_ext ((id_comp g).trans (comp_id _).symm)
    ((comp_id a).trans (id_comp _).symm)

lemma IsLan.fst_weakEq_iff [Saturated C] [PointwiseConservative C] [ExtendsLeft C]
    {T : J × K ⥤ C} {f : DerivedHom T (fst J K ⋙ Y)} (hf : IsLan (fst J K) f)
    {j j' : J} (g : j ⟶ j') :
    WeakEq (Y.map g) ↔ HocolimIso (ho (whiskerRight (sectRMap K g) T)) := by
  have h := (lan_fst_iff _).mp hf
  have eq : whiskerRight (sectRMap K g) (fst J K ⋙ Y) ≫ (constComp K j' Y).hom =
      (constComp K j Y).hom ≫ (const K).map (Y.map g) := by
    ext k
    exact (comp_id (Y.map g)).trans (id_comp _).symm
  erw [Saturated.weakEq_iff, HocolimIso.test _ (h j'), ← res_natural_assoc, ← ho_comp, eq, ho_comp,
    ← hoConst_ho, ← assoc]
  exact ((h j).post_iff _).symm

lemma markedLan_pre_iff {V : MorphismProperty J} {u : I ⥤ J} {A B : I ⥤ C}
    (e : DerivedHom A B) (p : ∀ {T : J ⥤ C}, Inverts V T →
      Function.Bijective (fun a : DerivedHom B (u ⋙ T) => e ≫ a))
    (f : DerivedHom B (u ⋙ Y)) :
    MarkedLan V u (e ≫ f) ↔ MarkedLan V u f := by
  constructor
  · intro h
    refine ⟨h.inverts, ?_, ?_⟩
    · intro Z hz g
      obtain ⟨a, ha⟩ := h.exists_desc hz (e ≫ g)
      exact ⟨a, (p hz).1 ((assoc _ _ _).symm.trans ha)⟩
    · intro Z hz a b t
      exact h.ext hz (by rw [assoc, t, assoc])
  · intro h
    refine ⟨h.inverts, ?_, ?_⟩
    · intro Z hz g
      obtain ⟨g', rfl⟩ := (p hz).2 g
      obtain ⟨a, rfl⟩ := h.exists_desc hz g'
      exact ⟨a, assoc _ _ _⟩
    · intro Z hz a b t
      exact h.ext hz ((p hz).1 (by simpa using t))

namespace PrismAction

local notation "π" => fst J Topology.Prismᵒᵖ

/-- Equivalence upon localization, detected on rays. -/
def FiberHocolimIso (m : PrismAction J) (e : DerivedHom X Y) : Prop :=
  ∀ j, HocolimIso (res (m.rays j) e)

variable {m : PrismAction J} {e : DerivedHom X Y}

lemma FiberHocolimIso.right (he : m.FiberHocolimIso e) (f : DerivedHom Y Z) :
    m.FiberHocolimIso (e ≫ f) ↔ m.FiberHocolimIso f :=
  forall_congr' fun j => by rw [HoAction.comp, (he j).right]

lemma FiberHocolimIso.left {f : DerivedHom Y Z} (hf : m.FiberHocolimIso f) (e : DerivedHom X Y) :
    m.FiberHocolimIso (e ≫ f) ↔ m.FiberHocolimIso e :=
  forall_congr' fun j => by rw [HoAction.comp, (hf j).left]

lemma FiberHocolimIso.comp (he : m.FiberHocolimIso e) {f : DerivedHom Y Z}
    (hf : m.FiberHocolimIso f) :
    m.FiberHocolimIso (e ≫ f) :=
  (he.right f).mpr hf

lemma FiberHocolimIso.iso (e : DerivedHom X Y) [IsIso e] : m.FiberHocolimIso e :=
  fun _ => HocolimIso.iso _

/-- Canonical extension leg to a `IsLocal` diagram. -/
def liftedMap (e : DerivedHom X Y) (hy : m.IsLocal Y) : DerivedHom (m.action ⋙ X) (π ⋙ Y) :=
  have := hy.weakEq_insertion.isIso
  res m.action e ≫ inv (ho (whiskerRight m.insertion Y))

lemma liftedMap_insertion (e : DerivedHom X Y) (hy : m.IsLocal Y) :
    ho (whiskerRight m.insertion X) ≫ liftedMap e hy = res π e := by
  have := hy.weakEq_insertion.isIso
  unfold liftedMap
  rw [← res_natural_assoc, IsIso.hom_inv_id, comp_id]

variable [ExtendsLeft C] [PointwiseConservative C] [Finality C]

lemma liftedMap_iff (e : DerivedHom X Y) (hy : m.IsLocal Y) :
    IsLan π (liftedMap e hy) ↔ m.FiberHocolimIso e := by
  have := hy.weakEq_insertion.isIso
  unfold liftedMap
  rw [lan_fst_iff]

  refine forall_congr' fun j => ?_
  have : IsIso (ho (constComp Topology.Prismᵒᵖ j Y).hom) := (WeakEq.iso _).isIso
  rw [HoAction.comp, ← res_comp, assoc, ← HocolimIso.test _ (asphericPrism.cocone _)]

lemma FiberHocolimIso.prismReflection (he : m.FiberHocolimIso e) (hy : m.IsLocal Y) :
    m.PrismReflection e :=
  ⟨_, (liftedMap_iff e hy).mpr he, liftedMap_insertion e hy⟩

lemma FiberHocolimIso.isIso (he : m.FiberHocolimIso e) (hx : m.IsLocal X) (hy : m.IsLocal Y) :
    IsIso e :=
  (he.prismReflection hy).isIso hx

lemma FiberHocolimIso.ext (he : m.FiberHocolimIso e) (hy : m.IsLocal Y) (hz : m.IsLocal Z)
    {a b : DerivedHom Y Z} (h : e ≫ a = e ≫ b) : a = b := by
  have := hy.weakEq_insertion.isIso
  have := hz.weakEq_insertion.isIso
  apply ((liftedMap_iff e hy).mpr he).ext
  unfold liftedMap
  rw [← cancel_mono (ho (whiskerRight m.insertion Z))]
  simp only [assoc, res_natural, IsIso.inv_hom_id_assoc, ← HoAction.comp, h]

omit [ExtendsLeft C] [PointwiseConservative C] in
private lemma CompatibleJoin.entry_total (r : m.CompatibleJoin) (X : J ⥤ C) (j : J) :
    HocolimIso (res ((m.rays j).prod (𝟭 _)) (ho (whiskerRight m.insertion X))) := by
  obtain ⟨i, h⟩ := r j
  let α : fst Topology.Prismᵒᵖ Topology.Prismᵒᵖ ⟶ join := {
    app z := inL z.1 z.2
    naturality _ _ _ := rfl }
  have eq : whiskerLeft ((m.rays j).prod (𝟭 _)) (whiskerRight m.insertion X) ≫
      whiskerRight i.hom X = whiskerRight α (m.rays j ⋙ X) := by
    ext z
    change X.map (m.ray _ _) ≫ X.map _ = _
    erw [← X.map_comp, (h z.1 z.2).1]
    rfl
  have : IsIso (ho (whiskerRight i.hom X)) := (WeakEq.iso _).isIso
  erw [res_ho, ← (HocolimIso.iso (ho (whiskerRight i.hom X))).left, ← ho_comp, eq]
  exact HocolimIso.of_preservesHocolim ((homotopyFinal_fst _).preservesHocolim _)
    (homotopyFinal_join.preservesHocolim _) α

lemma PrismReflection.fiberHocolimIso (he : m.PrismReflection e) (r : m.CompatibleJoin) :
    m.FiberHocolimIso e := by
  obtain ⟨f, hf, h⟩ := he
  intro j
  have t := ((homotopyFinal_fst _).preservesHocolim (m.rays j ⋙ X)).paste_iff (Z := m.rays j ⋙ Y)
    (𝟭 _) (res (m.rays j) e)
  apply t.mp

  erw [← res_comp, res_comp ((m.rays j).prod (𝟭 _)) π, ← h, HoAction.comp]
  exact ((r.entry_total X j).prefix_match (fst _ _) (R := m.rays j ⋙ Y) _).mpr
    (hf.fst_res _).hocolimEquiv

variable [Saturated C]

lemma PrismReflection.isLocal (he : m.PrismReflection e) (r : m.CompatibleJoin) : m.IsLocal Y := by
  obtain ⟨f, hf, -⟩ := he
  intro j p
  apply (hf.fst_weakEq_iff _).mpr
  obtain ⟨i, h⟩ := r j
  let α : 𝟭 _ ⟶ sectR p _ ⋙ join := {
    app q := inR p q
    naturality _ _ _ := rfl }
  let d : m.rays ((m.rays j).obj p) ≅ sectR p _ ⋙ join ⋙ m.rays j :=
    NatIso.ofComponents (fun q => i.app (p, q)) (by
      intro q q' g
      have e := i.hom.naturality (𝟙 p ×ₘ g)
      change m.action.map ((m.rays j).map (𝟙 p) ×ₘ g) ≫ _ = _ at e
      rw [(m.rays j).map_id] at e
      exact e)
  have eq : whiskerRight (sectRMap _ (m.ray j p)) (m.action ⋙ X) ≫
      whiskerRight d.hom X = whiskerRight α (m.rays j ⋙ X) := by
    ext q
    change X.map _ ≫ X.map (i.hom.app (p, q)) = _
    erw [← X.map_comp, (h p q).2]
    rfl
  have : IsIso (ho (whiskerRight d.hom X)) := (WeakEq.iso _).isIso
  erw [← (HocolimIso.iso (ho (whiskerRight d.hom X))).left, ← ho_comp, eq]
  exact HocolimIso.of_preservesHocolim (.id _) ((homotopyFinal_join_left p).preservesHocolim _) α

lemma prismReflection_iff (r : m.CompatibleJoin) (e : DerivedHom X Y) :
    m.PrismReflection e ↔ m.IsLocal Y ∧ m.FiberHocolimIso e :=
  ⟨fun h => ⟨h.isLocal r, h.fiberHocolimIso r⟩, fun h => h.2.prismReflection h.1⟩

lemma PrismReflection.ext (he : m.PrismReflection e) (r : m.CompatibleJoin) (hz : m.IsLocal Z)
    {a b : DerivedHom Y Z} (h : e ≫ a = e ≫ b) : a = b :=
  (he.fiberHocolimIso r).ext (he.isLocal r) hz h

lemma PrismReflection.marked (he : m.PrismReflection e) (r : m.CompatibleJoin) :
    MarkedLan m.entries (𝟭 J) (Y := Y) e where
  inverts := (he.isLocal r).inverts
  exists_desc hz g := by simpa only [res_id] using! he.exists_desc hz.here g
  ext hz _ _ h := he.ext r hz.here (by simpa only [res_id] using! h)

lemma prismReflection_iff_marked (r : m.CompatibleJoin) (e : DerivedHom X Y) :
    m.PrismReflection e ↔ MarkedLan m.entries (𝟭 J) (Y := Y) e := by
  refine ⟨fun h => h.marked r, fun h => ?_⟩
  obtain ⟨Z, g, hg⟩ := m.prismReflection_exists X
  let k := hg.marked r
  have := k.isIso_desc h
  rw [← k.fac h.inverts e, res_id]
  exact hg.post _

variable {A : I ⥤ C} {u : I ⥤ J}

lemma reflectedLan_iff_marked (r : m.CompatibleJoin) (f : DerivedHom A (u ⋙ Y)) :
    m.ReflectedLan u f ↔ MarkedLan m.entries u f := by
  obtain ⟨Z, g, hg⟩ := lan_exists u A
  rw [reflectedLan_iff hg, prismReflection_iff_marked r, ← hg.trans_marked_iff, hg.fac]
  rfl

namespace ReflectedLan

variable {f : DerivedHom A (u ⋙ Y)} (hf : m.ReflectedLan u f) (r : m.CompatibleJoin)
include hf r

lemma marked : MarkedLan m.entries u f := (reflectedLan_iff_marked r _).mp hf

lemma isLocal : m.IsLocal Y := (hf.marked r).inverts.here

lemma hocolimEquiv : HocolimEquiv u f := (hf.marked r).hocolimEquiv

lemma post_iff (a : DerivedHom Y Z) :
    m.ReflectedLan u (f ≫ res u a) ↔ IsIso a := by
  rw [reflectedLan_iff_marked r, (hf.marked r).post_iff]

end ReflectedLan

namespace FiberHocolimIso

variable (he : m.FiberHocolimIso e) (r : m.CompatibleJoin)
include he r

lemma bijective (hz : m.IsLocal Z) : Function.Bijective (fun a : DerivedHom Y Z => e ≫ a) := by
  obtain ⟨Y', g, hg⟩ := m.prismReflection_exists Y
  let k := (he.comp (hg.fiberHocolimIso r)).prismReflection (hg.isLocal r)
  constructor
  · intro a b h
    obtain ⟨_, rfl⟩ := hg.exists_desc hz a
    obtain ⟨_, rfl⟩ := hg.exists_desc hz b
    exact congrArg _ (k.ext r hz (by simpa using h))
  · intro f
    obtain ⟨a, ha⟩ := k.exists_desc hz f
    exact ⟨g ≫ a, (assoc _ _ _).symm.trans ha⟩

lemma totalIso : HocolimIso e := by
  intro z
  unfold HocolimEquiv.pull
  simp only [res_id]
  exact he.bijective r (m.isLocal_const z)

lemma prismReflection_pre_iff (f : DerivedHom Y Z) :
    m.PrismReflection (e ≫ f) ↔ m.PrismReflection f := by
  rw [prismReflection_iff r, prismReflection_iff r, he.right]

omit he in
lemma iff_prismReflection {f : DerivedHom Y Z} (hf : m.PrismReflection f) (e : DerivedHom X Y) :
    m.FiberHocolimIso e ↔ m.PrismReflection (e ≫ f) := by
  rw [prismReflection_iff r, (hf.fiberHocolimIso r).left, and_iff_right (hf.isLocal r)]

lemma reflectedLan_pre_iff {v : J ⥤ K} {n : PrismAction K} (s : n.CompatibleJoin)
    (p : ∀ {T : K ⥤ C}, n.IsLocal T → m.IsLocal (v ⋙ T))
    {Z : K ⥤ C} (g : DerivedHom Y (v ⋙ Z)) :
    n.ReflectedLan v (e ≫ g) ↔ n.ReflectedLan v g := by
  rw [reflectedLan_iff_marked s, reflectedLan_iff_marked s]
  exact markedLan_pre_iff e (fun h => he.bijective r (p h.here)) g

end FiberHocolimIso

lemma fiberHocolimIso_iff (r : m.CompatibleJoin) (e : DerivedHom X Y) :
    m.FiberHocolimIso e ↔ ∀ {T : J ⥤ C}, m.IsLocal T →
      Function.Bijective (fun a : DerivedHom Y T => e ≫ a) := by
  refine ⟨fun he => he.bijective r, fun h => ?_⟩
  obtain ⟨Z, f, hf⟩ := m.prismReflection_exists Y
  rw [FiberHocolimIso.iff_prismReflection r hf, prismReflection_iff_marked r]
  exact (markedLan_pre_iff e (u := 𝟭 J) (fun t => h t.here) f).mpr (hf.marked r)

end PrismAction

end

end OAI.CategoryTheory.DG

/-! ## Functoriality of `ReflectedLan` -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open _root_.CategoryTheory.Prod

local notation "pull" => res

variable {I J K L : Type} [SmallCategory I] [SmallCategory J]
  [SmallCategory K] [SmallCategory L]
  {C : Type u} [Category.{v} C] [Relative C]
  {X : I ⥤ C} {Y Z : J ⥤ C} {m : PrismAction I} {n : PrismAction J} {u : I ⥤ J}

section whisker

universe w z

variable {D : Type z} [Category.{w} D] [Relative D] {F : C ⥤ D} {d : Homotopical F}
  [ExtendsLeft C] [ExtendsLeft D] [PointwiseConservative D]

lemma PrismAction.PrismReflection.whisker {e : DerivedHom Y Z} (he : n.PrismReflection e)
    (hd : d.KeepsColimits) :
    n.PrismReflection (d.post e) := by
  obtain ⟨f, hf, h⟩ := he
  refine ⟨_, hd.lan hf, ?_⟩
  erw [d.res_post, ← h, HoAction.comp, d.post_ho]
  rfl

omit [ExtendsLeft D] [PointwiseConservative D] in
lemma PrismAction.FiberHocolimIso.whisker {e : DerivedHom Y Z} (he : n.FiberHocolimIso e)
    (hd : d.KeepsColimits) :
    n.FiberHocolimIso (d.post e) := by
  intro j
  rw [d.res_post]
  exact hd.hocolimEquiv (he j)

lemma PrismAction.ReflectedLan.whisker {f : DerivedHom X (u ⋙ Y)} (hf : n.ReflectedLan u f)
    (hd : d.KeepsColimits) :
    n.ReflectedLan u (Y := Y ⋙ F) (d.post f) := by
  obtain ⟨_, _, _, hg, he, rfl⟩ := hf
  erw [HoAction.comp, ← d.res_post]
  exact (he.whisker hd).reflectedLan (hd.lan hg)

end whisker

variable [PointwiseConservative C] [ExtendsLeft C] [Finality C]

lemma PrismAction.PrismReflection.res {e : DerivedHom Y Z} (he : n.PrismReflection e)
    (c : m.Commutes n u) :
    m.PrismReflection (pull u e) := by
  obtain ⟨f, hf, h⟩ := he
  obtain ⟨i, t⟩ := c
  have : IsIso (ho (whiskerRight i.hom Y)) := (WeakEq.iso _).isIso
  refine ⟨_, (hf.fst_res u).pre (ho (whiskerRight i.hom Y)), ?_⟩

  have t' : whiskerRight m.insertion (u ⋙ Y) ≫ whiskerRight i.hom Y =
      whiskerLeft (u.prod (𝟭 _)) (whiskerRight n.insertion Y) := by
    ext z
    change Y.map _ ≫ Y.map _ = _
    erw [← Y.map_comp, t z.1 z.2]
    rfl
  erw [← assoc, ← ho_comp, t', ← res_ho, ← HoAction.comp, h, ← res_comp, ← res_comp]
  rfl

lemma PrismAction.ReflectedLan.res_of_lan {f : DerivedHom X (u ⋙ Y)} (hf : n.ReflectedLan u f)
    {s : K ⥤ I} {t : L ⥤ J} {v : K ⥤ L} {o : PrismAction L}
    (α : s ⋙ u ⟶ v ⋙ t) (c : o.Commutes n t)
    (h : ∀ {Z : J ⥤ C} {g : DerivedHom X (u ⋙ Z)}, IsLan u g →
      IsLan v (Y := t ⋙ Z) (pull s g ≫ ho (whiskerRight α Z))) :
    o.ReflectedLan v (Y := t ⋙ Y) (pull s f ≫ ho (whiskerRight α Y)) := by
  obtain ⟨_, _, _, hg, he, rfl⟩ := hf
  erw [HoAction.comp, ← res_comp, assoc, res_natural, ← assoc, res_comp]
  exact (he.res c).reflectedLan (h hg)

variable [Saturated C]

lemma PrismAction.PrismReflection.of_split {e : DerivedHom Y Z} (he : n.PrismReflection e)
    (s : n.CompatibleJoin) (a : DerivedHom Z Y)
    (h : e ≫ a = 𝟙 _) : n.IsLocal Y := by
  have : IsIso e := ⟨a, h, he.ext s (he.isLocal s) (by rw [← assoc, h, id_comp, comp_id])⟩
  exact (n.isLocal_iso_iff e).mpr (he.isLocal s)

lemma PrismAction.IsLocal.ran (hx : m.IsLocal X) (c : m.Commutes n u) (s : n.CompatibleJoin)
    {f : DerivedHom (u ⋙ Y) X} (hf : IsRan u f) : n.IsLocal Y := by
  obtain ⟨Z, e, he⟩ := n.prismReflection_exists Y
  obtain ⟨g, t⟩ := (he.res c).exists_desc hx f
  refine he.of_split s (hf.lift g) (hf.ext ?_)
  rw [HoAction.comp, assoc, hf.fac, t, HoAction.id, id_comp]

omit [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C] in
lemma LocalDiagramEquiv.ran_iso
    {V : MorphismProperty J} {W : MorphismProperty I} (h : LocalDiagramEquiv C W V u)
    (hx : Inverts W X) (hy : Inverts V Y)
    {f : DerivedHom (u ⋙ Y) X} (hf : IsRan u f) : IsIso f := by
  obtain ⟨Z, e, hz, hi⟩ := h.ess_surj hx
  let a := hf.lift (inv e)
  obtain ⟨b, hb⟩ := (h.ff hy hz).2 (f ≫ e)
  dsimp only at hb
  have ha : res u a ≫ f = inv e := hf.fac _
  have hba : b ≫ a = 𝟙 _ := hf.ext (by
    erw [HoAction.comp, assoc, ha, hb, assoc, IsIso.hom_inv_id, HoAction.id, comp_id, id_comp])
  exact ⟨e ≫ res u a, by erw [← assoc, ← hb, ← HoAction.comp, hba, HoAction.id],
    by rw [assoc, ha, IsIso.hom_inv_id]⟩

lemma PrismAction.localDiagramEquiv_iff_ran [ExtendsRight C]
    (c : m.Commutes n u) (s : n.CompatibleJoin) (W : MorphismProperty I)
    (pre : ∀ {Y : J ⥤ C}, n.IsLocal Y → Inverts W (u ⋙ Y))
    (enters : ∀ {X : I ⥤ C}, Inverts W X → m.IsLocal X)
    (detects : ∀ {Y Z : J ⥤ C}, n.IsLocal Y → n.IsLocal Z →
      ∀ f : DerivedHom Y Z, IsIso (res u f) → IsIso f) :
    LocalDiagramEquiv C W n.entries u ↔
      ∀ {X : I ⥤ C}, Inverts W X → ∀ {Y : J ⥤ C} {f : DerivedHom (u ⋙ Y) X},
        IsRan u f → IsIso f := by
  constructor
  · intro h X hx Y f hf
    exact h.ran_iso hx ((enters hx).ran c s hf).inverts hf
  · intro ran
    apply LocalDiagramEquiv.of_ran (fun h => pre h.here)
      (fun hy hz => detects hy.here hz.here)
    intro X hx
    obtain ⟨_, _, hf⟩ := ran_exists u X
    exact ⟨_, _, hf, ((enters hx).ran c s hf).inverts, ran hx hf⟩

end

end OAI.CategoryTheory.DG

/-!
## Values of a `ReflectedLan` extension

A `ReflectedLan` extension along u at j computes a derived colimit, of the source pulled to
the comma category from u to the rays of j. Also a criterion (objectwise comma formula plus
`IsLocal` ⇒ `ReflectedLan`). And a criterion for arrow inversion, for extensions from these
categories.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {C : Type u} [Category.{v} C] [Relative C]
  {X : I ⥤ C} {Y : J ⥤ C}

open Comma

variable (u : I ⥤ J) (r : K ⥤ J)

private def includeComma (k : K) :
    CostructuredArrow u (r.obj k) ⥤
      CostructuredArrow (snd u r) k where
  obj z := CostructuredArrow.mk (Y := (⟨z.left, k, z.hom⟩ : Comma u r)) (𝟙 k)
  map f := CostructuredArrow.homMk
    { left := f.left
      right := 𝟙 k
      w := by simp }
    (comp_id _)
  map_id z := by ext <;> rfl
  map_comp f g := by
    ext
    · rfl
    · exact (comp_id _).symm

private lemma isRightAdjoint_includeComma (k : K) : (includeComma u r k).IsRightAdjoint := by
  apply rightAdjointOfUnit
  intro z
  refine ⟨CostructuredArrow.mk (z.left.hom ≫ r.map z.hom),
    CostructuredArrow.homMk
      { left := 𝟙 _
        right := z.hom
        w := by erw [u.map_id, id_comp]; rfl }
      (comp_id _),
    fun b => ⟨?_, ?_⟩⟩
  · intro f g e
    replace e := congrArg (fun h => h.left.left) e
    exact CostructuredArrow.hom_ext _ _ ((cancel_epi (𝟙 _)).mp e)
  · intro g
    have w : g.left.right = z.hom :=
      (comp_id _).symm.trans (CostructuredArrow.w g)
    refine ⟨CostructuredArrow.homMk g.left.left ?_,
      CostructuredArrow.hom_ext _ _ (CommaMorphism.ext ?_ ?_)⟩
    · exact g.left.w.trans (by rw [w]; rfl)
    · exact id_comp _
    · exact (comp_id _).trans w.symm

/-- Base change of an extension map along the comma square. -/
def commaBaseChange (f : DerivedHom X (u ⋙ Y)) :
    DerivedHom (fst u r ⋙ X) (snd u r ⋙ r ⋙ Y) :=
  res (fst u r) f ≫ ho (whiskerRight (natTrans u r) Y)

lemma commaBaseChange_post {Z : J ⥤ C} (f : DerivedHom X (u ⋙ Y)) (g : DerivedHom Y Z) :
    commaBaseChange u r (f ≫ res u g) = commaBaseChange u r f ≫ res (snd u r) (res r g) := by
  erw [commaBaseChange, HoAction.comp, assoc, ← res_comp,
    res_natural (natTrans u r) g, commaBaseChange, ← res_comp, assoc]

lemma IsLan.commaBaseChange {u : I ⥤ J} [ExtendsLeft C] [PointwiseConservative C]
    {f : DerivedHom X (u ⋙ Y)} (hf : IsLan u f) (r : K ⥤ J) :
    IsLan (snd u r) (commaBaseChange u r f) := by
  rw [isLan_iff]
  intro k
  have := isRightAdjoint_includeComma u r k
  apply ((PreservesHocolim.of_adjunction (Adjunction.ofIsRightAdjoint (includeComma u r k))
        _).cocone_iff _).mp
  suffices res (includeComma u r k) (leftAt (snd u r) (DG.commaBaseChange u r f) k) =
      leftAt u f (r.obj k) by
    erw [this]; exact hf.pointwise _
  erw [DG.leftAt, DG.leftAt, DG.commaBaseChange, HoAction.comp, HoAction.comp, HoAction.comp,
    assoc]
  simp only [res_ho]
  erw [← ho_comp,
    ← res_comp, ← res_comp]
  congr 2
  ext z
  change Y.map _ ≫ Y.map (r.map (𝟙 k)) = Y.map _
  rw [r.map_id, Y.map_id]
  exact comp_id _

namespace PrismAction

/-- Insertion into rays at j. -/
def startRay (m : PrismAction J) (Y : J ⥤ C) (j : J) :
    (const Topology.Prismᵒᵖ).obj (Y.obj j) ⟶ m.rays j ⋙ Y where
  app p := Y.map (m.ray j p)
  naturality _ _ g := by
    change 𝟙 _ ≫ _ = _ ≫ Y.map _
    rw [id_comp, ← Y.map_comp, ray_map]

variable {m : PrismAction J}

def inverseUnit (hy : m.IsLocal Y) (j : J) :
    DerivedHom (m.rays j ⋙ Y) ((const Topology.Prismᵒᵖ).obj (Y.obj j)) :=
  ((show WeakEq (m.startRay Y j) from fun p => hy j p).isoHo).inv

lemma starts (hy : m.IsLocal Y) (j : J) :
    inverseUnit hy j ≫ ho (m.startRay Y j) = 𝟙 _ :=
  ((show WeakEq (m.startRay Y j) from fun p => hy j p).isoHo).inv_hom_id

lemma ends (hy : m.IsLocal Y) (j : J) :
    ho (m.startRay Y j) ≫ inverseUnit hy j = 𝟙 _ :=
  ((show WeakEq (m.startRay Y j) from fun p => hy j p).isoHo).hom_inv_id

lemma IsLocal.inverseUnit_cocone [Finality C] (hy : m.IsLocal Y) (j : J) :
    IsHocolim (inverseUnit hy j) := by
  have : IsIso (inverseUnit hy j) := ⟨_, starts hy j, ends hy j⟩
  exact asphericPrism.cocone _

abbrev ActionComma (u : I ⥤ J) (m : PrismAction J) (j : J) := Comma u (m.rays j)

def actionCommaCocone (f : DerivedHom X (u ⋙ Y)) (hy : m.IsLocal Y) (j : J) :
    DerivedHom (fst u (m.rays j) ⋙ X) ((const (ActionComma u m j)).obj (Y.obj j)) :=
  commaBaseChange u _ f ≫ res (snd u _) (inverseUnit hy j)

variable {u}

variable [PointwiseConservative C] [ExtendsLeft C] [Saturated C] [Finality C]

lemma actionComma_iff (real : m.CompatibleJoin) (hy : m.IsLocal Y) (f : DerivedHom X (u ⋙ Y)) :
    m.ReflectedLan u f ↔ ∀ j, IsHocolim (actionCommaCocone u f hy j) := by
  obtain ⟨Z, g, h⟩ := lan_exists u X
  rw [reflectedLan_iff h, prismReflection_iff real, and_iff_right hy]
  refine forall_congr' fun j => ?_
  conv_rhs =>
    rw [← h.fac f, actionCommaCocone, commaBaseChange_post]
  rw [assoc, ← HoAction.comp, (h.commaBaseChange _).hocolimEquiv.cocone_iff,
    ← HocolimIso.test _ (hy.inverseUnit_cocone j)]

end PrismAction

end

end OAI.CategoryTheory.DG
