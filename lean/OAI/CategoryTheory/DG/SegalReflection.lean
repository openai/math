import OAI.CategoryTheory.DG.NullarySlices
import OAI.CategoryTheory.DG.PrismReflection
import OAI.CategoryTheory.DG.SegalExtension
import OAI.CategoryTheory.DG.SplitPrismAction

/-!
Fiberwise Kan extension and reflection along interval actions preserve the Segal condition under
descent hypotheses.
-/

/-! ## Segal after reflection -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

universe v u
variable {J K : Type} [SmallCategory J] [SmallCategory K]
variable {C : Type u} [Category.{v} C] [Relative C]

namespace HocolimIso

variable {X X' Y Y' : J ⥤ C}

lemma by_weakEq {f : X ⟶ Y} (w : WeakEq f) : HocolimIso (ho f) :=
  have := w.isIso
  .iso _

lemma square (f : DerivedHom X X') (g : DerivedHom Y Y') (a : DerivedHom X Y) (b : DerivedHom X' Y')
    (ha : HocolimIso a) (hb : HocolimIso b) (e : f ≫ b = a ≫ g) :
    HocolimIso f ↔ HocolimIso g := by
  rw [← hb.left f, e, ha.right]

variable [Finality C]

lemma hoConst_iff (h : Aspheric J) {x y : C} (f : DerivedHom x y) :
    HocolimIso (hoConst J f) ↔ IsIso f := by
  rw [test _ (h.isCocone y), comp_id]
  simpa only [id_comp] using (h.isCocone x).post_iff f

lemma tensor [MonoidalCategory C] [BraidedCategory C] [RelativeTensor C] [ContinuousTensor C]
    [PointwiseConservative C] [ExtendsLeft C]
    {f : DerivedHom X X'} {g : DerivedHom Y Y'} (hf : HocolimIso f) (hg : HocolimIso g)
    (h : HomotopyFinal (diag J)) : HocolimIso (DerivedHom.tensor f g) := by
  obtain ⟨_, p, hp⟩ := ExtendsLeft.cone X'
  obtain ⟨_, q, hq⟩ := ExtendsLeft.cone Y'
  rw [test _ (hp.tensor hq (h.preservesHocolim _)), ← tensorCocone_pre]
  exact ((test f hp).mp hf).tensor ((test g hq).mp hg) (h.preservesHocolim _)

end HocolimIso

variable [HasProjections J] [HasProjections K] [MonoidalCategory C] [SymmetricCategory C]
open SplitDiagram _root_.CategoryTheory.Prod ProductIndex

namespace SplitPrismAction

variable (o : SplitPrismAction J) (X Y : SplitDiagram J C)
variable {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)

abbrev orbit (j : J) := o.activeCat.rays ⟨j⟩ ⋙ X.activeCat

abbrev sendCuts (s : Topology.Prismᵒᵖ) := o.preservesCuts.cuts (pair_cuts s c)

private lemma orbit_naturality {s t : Topology.Prismᵒᵖ} (f : s ⟶ t) (p : x ⟶ a) :
    (o.rays x).map f ≫ o.action.map (p ×ₘ 𝟙 t) =
      o.action.map (p ×ₘ 𝟙 s) ≫ (o.rays a).map f := by
  change o.action.map (𝟙 _ ×ₘ _) ≫ _ = _ ≫ o.action.map (𝟙 _ ×ₘ _)
  rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
  ext <;> simp

def orbitSplit : o.orbit X x ⟶ o.orbit X a ⊗ o.orbit X b where
  app s := X.split (o.sendCuts c s)
  naturality s t f :=
    X.natural (o.sendCuts c s) (o.sendCuts c t)
      ((o.activeCat.rays ⟨x⟩).map f).active ((o.activeCat.rays ⟨a⟩).map f).active
      ((o.activeCat.rays ⟨b⟩).map f).active (o.orbit_naturality f _) (o.orbit_naturality f _)

def orbitUnit (j : J) : (const _).obj (X.obj j) ⟶ o.orbit X j where
  app s := X.activeCat.map (o.activeCat.ray ⟨j⟩ s)
  naturality _ _ f := by erw [id_comp, ← X.activeCat.map_comp, PrismAction.ray_map]

def tensorUnit (a b : J) : (const _).obj (X.obj a ⊗ X.obj b) ⟶ o.orbit X a ⊗ o.orbit X b :=
  (tensorConstIso _ _ _).inv ≫ (o.orbitUnit X a ⊗ₘ o.orbitUnit X b)

omit [Relative C] in
lemma orbitUnit_orbitSplit :
    o.orbitUnit X x ≫ o.orbitSplit X c = (const _).map (X.split c) ≫ o.tensorUnit X a b := by
  ext s
  change _ = X.split c ≫ 𝟙 _ ≫ _
  rw [id_comp]
  exact X.natural c (o.sendCuts c s) (o.active _) (o.active _) (o.active _)
    (o.ray_nat p (𝟙 s)).symm (o.ray_nat q (𝟙 s)).symm

def TotalSegal : Prop :=
  ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q),
    HocolimIso (ho (o.orbitSplit X c))

lemma totalSegal_segal (w : X.Segal) : o.TotalSegal X :=
  fun _ => .by_weakEq fun _ => w _

private abbrev derivedOrbit (j : J) :
    HoAction (fun X : SplitDiagram J C => o.orbit X j) :=
  derivedForget.trans (res (o.activeCat.rays ⟨j⟩))

variable [RelativeTensor C]

private def tensorOrbit (a b : J) :
    HoAction (fun X : SplitDiagram J C => o.orbit X a ⊗ o.orbit X b) where
  map f := DerivedHom.tensor (o.derivedOrbit a f) (o.derivedOrbit b f)
  id _ := by rw [HoAction.id,HoAction.id,DerivedHom.tensor_id]
  comp _ _ := by rw [HoAction.comp,HoAction.comp,DerivedHom.tensor_comp]

variable {X Y}

private lemma derivedOrbit_orbitSplit (f : DerivedHom X Y) :
    o.derivedOrbit x f ≫ ho (o.orbitSplit Y c) = ho (o.orbitSplit X c) ≫ o.tensorOrbit a b f :=
  HoAction.natural (o.derivedOrbit x) (o.tensorOrbit a b) (fun Z => ho (o.orbitSplit Z c))
    (fun g => by
      change res _ (derivedForget (ho g)) ≫ _ = _ ≫ DerivedHom.tensor (res _ (derivedForget (ho g)))
        (res _ (derivedForget (ho g)))
      rw [derivedForget_ho, res_ho, res_ho, res_ho, DerivedHom.tensor_ho, ← ho_comp, ← ho_comp]
      congr 1
      ext s
      exact g.split (o.sendCuts c s)) f

variable [Finality C] [Saturated C]

lemma totalSegal_iff (h : o.activeCat.IsLocal X.activeCat) :
    o.TotalSegal X ↔ X.Segal := by
  refine ⟨?_, o.totalSegal_segal _⟩
  intro w x a b p q c
  rw [Saturated.weakEq_iff, ← HocolimIso.hoConst_iff PrismAction.asphericPrism, hoConst_ho]
  have t (j : J) : WeakEq (o.orbitUnit X j) := fun _ => h _ _
  have s : WeakEq (o.tensorUnit X a b) :=
    (WeakEq.iso _).comp ((t a).tensor (t b))
  exact (HocolimIso.square _ _ _ _ (.by_weakEq (t x)) (.by_weakEq s)
    (by rw [← ho_comp, ← ho_comp, o.orbitUnit_orbitSplit])).mpr (w c)

variable [ExtendsLeft C] [PointwiseConservative C] [ContinuousTensor C]

omit [Saturated C] in
lemma totalSegal_iff_of_rayMatch {f : DerivedHom X Y}
    (h : o.activeCat.FiberHocolimIso (derivedForget f)) : o.TotalSegal X ↔ o.TotalSegal Y :=
  forall_congr' fun _ => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun c =>
      HocolimIso.square _ _ _ _ (h _)
        (HocolimIso.tensor (h ⟨a⟩) (h ⟨b⟩) PrismAction.homotopyFinal_diag)
        (o.derivedOrbit_orbitSplit c f).symm

lemma segal_prismReflection_iff {f : DerivedHom X Y} (h : o.activeCat.PrismReflection
      (derivedForget f)) :
    Y.Segal ↔ o.TotalSegal X :=
  ((o.totalSegal_iff_of_rayMatch (h.fiberHocolimIso o.real_activeCat)).trans
    (o.totalSegal_iff (h.isLocal o.real_activeCat))).symm

lemma segal_prismReflection {f : DerivedHom X Y} (h : o.activeCat.PrismReflection (derivedForget f))
    (w : X.Segal) : Y.Segal :=
  (o.segal_prismReflection_iff h).mpr (o.totalSegal_segal _ w)

end SplitPrismAction

namespace PreservesCuts

variable {u : J ⥤ K} (s : PreservesCuts u)
variable {X : SplitDiagram J C} {Y Z : SplitDiagram K C}

lemma desc_prismReflection_iff (o : PrismAction (ActiveCat K))
    {f : DerivedHom X (s.pullObj Y)} (h : s.DerivedUniversal f) (l : IsLan s.activeCat
        (s.underlyingMap f))
    (g : DerivedHom X (s.pullObj Z)) :
    o.PrismReflection (derivedForget (h.desc g)) ↔ o.ReflectedLan s.activeCat
      (s.underlyingMap g) := by
  rw [← PrismAction.reflectedLan_comp_iff l, ← s.underlyingMap_post, h.fac]

variable [RelativeTensor C] [ContinuousTensor C]
  [Finality C] [PointwiseConservative C] [ExtendsLeft C] [Saturated C]

lemma reflectedLan_segal_of (o : SplitPrismAction K)
    (good : ∃ (Y : SplitDiagram K C) (f : DerivedHom X (s.pullObj Y)),
      s.DerivedUniversal f ∧ IsLan s.activeCat (s.underlyingMap f) ∧ Y.Segal)
    {g : DerivedHom X (s.pullObj Z)} (m : o.activeCat.ReflectedLan s.activeCat
        (s.underlyingMap g)) :
    Z.Segal := by
  obtain ⟨Y, f, h, l, w⟩ := good
  exact o.segal_prismReflection ((s.desc_prismReflection_iff _ h l _).mpr m) w

end PreservesCuts

end

end OAI.CategoryTheory.DG

/-! ## Segal transfer for `TotalContext` Kan extension -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] [Relative C]
  {I : Type} [SmallCategory I]

section

variable {B D : I → Type} [∀ i, SmallCategory (B i)] [∀ i, SmallCategory (D i)]
  [∀ i, HasProjections (B i)] [∀ i, HasProjections (D i)]
  {s : IndexedCat B} {t : IndexedCat D} [s.StrictTransport] [t.StrictTransport]

open Grothendieck

lemma Grothendieck.segal_fibers (X : SplitDiagram (Grothendieck s) C) :
    X.Segal ↔ ∀ i, ((strictOnSlots_fiberInclusion s i).preservesSlots.pullObj X).Segal := by
  refine ⟨fun h i => h.pull _, ?_⟩
  rintro h _ _ _ _ _ ⟨⟨p, hp⟩, ⟨q, hq⟩, e⟩
  rw [live_fiberInclusion, live_fiberInclusion] at e
  exact h _ ⟨hp, hq, e⟩

namespace IndexedCat.Change

variable (c : s.Change t (𝟭 I)) (i : I)
  (k : PreservesCuts c.totalMap) (h : PreservesCuts (c.fiberMap i))

local notation "B₀" => PreservesSlots.toPreservesCuts (StrictOnSlots.preservesSlots (strictOnSlots_fiberInclusion s i))
local notation "D₀" => PreservesSlots.toPreservesCuts (StrictOnSlots.preservesSlots (strictOnSlots_fiberInclusion t i))

def fiberSquare : fiberInclusion s i ⋙ c.totalMap ⟶ c.fiberMap i ⋙ fiberInclusion t i where
  app _ := 𝟙 _
  naturality _ _ f := by rw [comp_id, id_comp]; exact c.map_fiber f

/-- Square over `ActiveCat`, identity components. -/
def fiberComparison : (B₀).activeCat ⋙ k.activeCat ⟶ h.activeCat ⋙ (D₀).activeCat :=
  ((B₀).comp k).activeCatNat (h.comp D₀) (c.fiberSquare i) (fun _ => Active.id _)

variable {X : SplitDiagram (Grothendieck s) C} {Y : SplitDiagram (Grothendieck t) C}

def fiberDiagramMap (f : DerivedHom X (k.pullObj Y)) :
    DerivedHom ((B₀).pullObj X) (h.pullObj ((D₀).pullObj Y)) :=
  (B₀).derivedPull f ≫ ho ((((B₀).comp k).pullNat C (h.comp D₀) (c.fiberSquare i)
    (fun _ => Active.id _)).app Y)

lemma underlyingMap_fiberDiagramMap (f : DerivedHom X (k.pullObj Y)) :
    h.underlyingMap (c.fiberDiagramMap i k h f) =
      res (B₀).activeCat (k.underlyingMap f) ≫ ho (Functor.whiskerRight
          (c.fiberComparison i k h) Y.activeCat) := by
  rw [PreservesCuts.underlyingMap, fiberDiagramMap, HoAction.comp, PreservesCuts.derivedForget_derivedPull, SplitDiagram.derivedForget_ho]; rfl

def fiberComparisonComma (y : ActiveCat (D i)) :
    CostructuredArrow h.activeCat y ⥤ CostructuredArrow k.activeCat ((D₀).activeCat.obj y) :=
  CostructuredArrow.map₂ (c.fiberComparison i k h) (𝟙 _)

lemma fiberComparisonComma_hom {y : ActiveCat (D i)} (x : CostructuredArrow h.activeCat y) :
    ((c.fiberComparisonComma i k h y).obj x).hom = (D₀).activeCat.map x.hom := by
  change 𝟙 _ ≫ (D₀).activeCat.map x.hom ≫ 𝟙 _ = _
  rw [id_comp, comp_id]

private lemma inj (s : IndexedCat B) [s.StrictTransport] {i : I} {x y : ActiveCat (B i)}
    {f g : x ⟶ y}
    (e : (strictOnSlots_fiberInclusion s i).preservesSlots.activeCat.map f =
        (strictOnSlots_fiberInclusion s i).preservesSlots.activeCat.map g) :
    f = g :=
  ActiveCat.Hom.ext (fiberInclusion_inj (s := s) (congrArg ActiveCat.Hom.underlying e))

private lemma surj (s : IndexedCat B) [s.StrictTransport] {i : I} (x y : ActiveCat (B i))
    (f : (strictOnSlots_fiberInclusion s i).preservesSlots.activeCat.obj x ⟶
        (strictOnSlots_fiberInclusion s i).preservesSlots.activeCat.obj y)
    (e : f.underlying.base = 𝟙 i) :
    ∃ g, (strictOnSlots_fiberInclusion s i).preservesSlots.activeCat.map g = f := by
  obtain ⟨g, eg⟩ := fiberInclusion_surj f.underlying e
  refine ⟨⟨g, fun k => ?_⟩, ActiveCat.Hom.ext eg⟩
  rw [← mem_live, ← live_fiberInclusion s g, eg]
  exact f.active k

open Limits in

private lemma adj {K : Type} [SmallCategory K]
    (v : K ⥤ I) (k : ∀ i, ∃ (x : K) (f : i ⟶ v.obj x),
      ∀ (y : K) (g : i ⟶ v.obj y), ∃! a, f ≫ v.map a = g) :
    v.IsRightAdjoint := by
  rw [isRightAdjoint_iff_hasInitial_structuredArrow]
  intro i
  obtain ⟨x, f, h⟩ := k i
  apply IsInitial.hasInitial (X := StructuredArrow.mk f)
  refine IsInitial.ofUniqueHom (fun c => StructuredArrow.homMk
    (h _ c.hom).exists.choose (h _ c.hom).exists.choose_spec) ?_
  exact fun c a => StructuredArrow.hom_ext _ _ ((h _ c.hom).unique
    (StructuredArrow.w a) (h _ c.hom).exists.choose_spec)

lemma fiberComparisonComma_adj (y : ActiveCat (D i)) :
    (c.fiberComparisonComma i k h y).IsRightAdjoint := by
  refine adj _ (fun a => ?_)
  let f := a.hom.underlying.base
  let x : ActiveCat (B i) := ⟨(s.act f).obj a.left.underlying.fiber⟩
  let e : a.left ⟶ (B₀).activeCat.obj x := activeCatLift s f _
  have cot : Cocart (activeCatOut t) (k.activeCat.map e) :=
    (activeCatCocart_iff _ _).mpr ((cocart_iff _).mp (cocart_move c e.underlying (lift_cocart _ _ _)))
  obtain ⟨l, w, b⟩ := cot.exists_lift a.hom (𝟙 i) (comp_id f)
  obtain ⟨l, rfl⟩ := surj t (h.activeCat.obj x) y l b
  refine ⟨.mk l, CostructuredArrow.homMk e ?_, ?_⟩
  · rw [fiberComparisonComma_hom]; exact w
  intro z g
  have gw := CostructuredArrow.w g
  rw [fiberComparisonComma_hom] at gw
  have gb : g.left.underlying.base = f :=
    (comp_id _).symm.trans (congrArg ((activeCatOut t).map) gw)
  have cos : Cocart (activeCatOut s) e := activeCatLift_mem _ _
  obtain ⟨m, em, mb⟩ := cos.exists_lift g.left (𝟙 i) ((comp_id _).trans gb.symm)
  obtain ⟨m, rfl⟩ := surj s x z.left m mb
  have mm : k.activeCat.map ((B₀).activeCat.map m) = (D₀).activeCat.map (h.activeCat.map m) :=
    ActiveCat.Hom.ext (c.map_fiber _)
  have mw : h.activeCat.map m ≫ z.hom = l := by
    refine inj t (cot.ext ?_ rfl)
    rw [Functor.map_comp, ← mm, ← assoc, ← k.activeCat.map_comp, em, gw, w]
  refine ⟨CostructuredArrow.homMk m mw, CostructuredArrow.hom_ext _ _ em, ?_⟩
  intro p ep
  exact CostructuredArrow.hom_ext _ _ (inj s (cos.ext
    ((congrArg CommaMorphism.left ep).trans em.symm) rfl))

variable [ExtendsLeft C] [PointwiseConservative C]

omit [MonoidalCategory C] [SymmetricCategory C] in
lemma isLan_fiberComparison {U : ActiveCat (Grothendieck s) ⥤ C}
    {V : ActiveCat (Grothendieck t) ⥤ C}
    {f : DerivedHom U (k.activeCat ⋙ V)} (hf : IsLan k.activeCat f) :
    IsLan h.activeCat (Y := (D₀).activeCat ⋙ V)
      (res (B₀).activeCat f ≫ ho (Functor.whiskerRight (c.fiberComparison i k h) V)) := by
  apply (hf.square_iff _ _ _ _).mpr
  intro y
  have := c.fiberComparisonComma_adj i k h y
  exact PreservesHocolim.of_adjunction
    (Adjunction.ofIsRightAdjoint (c.fiberComparisonComma i k h y)) _

lemma isLan_fiberDiagramMap {f : DerivedHom X (k.pullObj Y)}
    (hf : IsLan k.activeCat (k.underlyingMap f)) :
    IsLan h.activeCat (h.underlyingMap (c.fiberDiagramMap i k h f)) := by
  rw [underlyingMap_fiberDiagramMap]
  exact c.isLan_fiberComparison i k h hf

end IndexedCat.Change

end

namespace IndexedSubstitution.Map

variable {A B : I → Type} [∀ i, SubstitutionSystem.{0} (A i)] [∀ i, SubstitutionSystem.{0} (B i)]
  [IndexedSubstitution A] [IndexedSubstitution B] (p : IndexedSubstitution.Map A B (𝟭 I))
  {X : SplitDiagram (TotalContext A) C} {Y : SplitDiagram (TotalContext B) C}

lemma segal_of_isLan [RelativeTensor C] [ContinuousTensor C]
    [HasCofFactorization C] [CofCategory C] [PointwiseConservative C] [ExtendsLeft C]
    {f : DerivedHom X (p.strictOnSlots.preservesSlots.pullObj Y)}
    (hf : IsLan p.strictOnSlots.preservesSlots.activeCat
        (p.strictOnSlots.preservesSlots.underlyingMap f))
    (hx : X.Segal) :
    Y.Segal := by
  rw [Grothendieck.segal_fibers]
  intro i
  exact (p.map i).strictOnSlots.preservesSlots.lan_segal
    (p.change.isLan_fiberDiagramMap i p.strictOnSlots.preservesSlots.toPreservesCuts
      (p.map i).strictOnSlots.preservesSlots.toPreservesCuts hf)
    (hx.pull _)

end IndexedSubstitution.Map

end

end OAI.CategoryTheory.DG

/-! ## Segal transfer for reflected left Kan extension along `IndexedSubstitution` substitutions -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open Limits

namespace IndexedSubstitution.Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] [Relative C]
  {I : Type} [SmallCategory I]
  {A B : I → Type} [∀ i, SubstitutionSystem.{0} (A i)] [∀ i, SubstitutionSystem.{0} (B i)]
  [IndexedSubstitution A] [IndexedSubstitution B] (p : IndexedSubstitution.Map A B (𝟭 I))
  {X : SplitDiagram (TotalContext A) C} {Y : SplitDiagram (TotalContext B) C}
  [HasCofFactorization C] [CofCategory C] [HasColimitsOfSize.{0, 0} C] [CofibrantUnit C]
    [Finality C]

variable (C) in
lemma fiberComparison_initialLan : p.strictOnSlots.preservesSlots.InitialLan C :=
  AsphericNullary.initialLan (TotalContext.asphericNullary _) (TotalContext.asphericNullary _)
    (p.nullaryInitial_iff.mpr (HomotopyInitial.left_adjoint _))

variable [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C] [LeftProper C]

variable (C) in
lemma fiberComparison_detectsExtension : p.strictOnSlots.preservesSlots.DetectsDerivedExtension C :=
  p.strictOnSlots.preservesSlots.detectsDerivedExtension (p.fiberComparison_initialLan C)

lemma segal_reflectedLan [RelativeTensor C] [ContinuousTensor C]
    (o : SplitPrismAction (TotalContext B))
    {g : DerivedHom X (p.strictOnSlots.preservesSlots.pullObj Y)}
    (m : o.activeCat.ReflectedLan p.strictOnSlots.preservesSlots.activeCat
        (p.strictOnSlots.preservesSlots.underlyingMap g))
    (hx : X.Segal) :
    Y.Segal := by
  refine p.strictOnSlots.preservesSlots.reflectedLan_segal_of o ?_ m
  obtain ⟨Z, f, hf⟩ := p.strictOnSlots.preservesSlots.exists_derivedUniversal X
  have l := (p.fiberComparison_detectsExtension C f).mp hf
  exact ⟨_, _, hf, l, p.segal_of_isLan l hx⟩

end IndexedSubstitution.Map

end

end OAI.CategoryTheory.DG
