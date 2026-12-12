import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.CategoryTheory.DG.LiftComparison
import OAI.CategoryTheory.DG.LiftDescent
import OAI.CategoryTheory.DG.PrismWeights
import OAI.CategoryTheory.DG.SimplicialHomotopy.LocalSystems
import OAI.Geometry.Skein.CouponArray.LabelComparison

/-!
Localization of marked array diagrams and the coupon criterion give contractibility of compatible
trace lifts.
-/

/-! ## `CouponCriterion` comparison -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor SpatialAlgebra OAI.CategoryTheory.DG

universe w t
variable {v : ArrayAction} {H : Decoration}

namespace MarkedContext

lemma step_cocart (x : ActiveCat (MarkedContext v H)) {P : Topology.Prism}
    (r : P ⟶ x.underlying.base.prism) :
    Cocart (prismFunctor v H) (step x r) where
  exists_lift f a e := by
    obtain ⟨g, ⟨ea, ef⟩, _⟩ :=
      step_universal x r a.unop f (congrArg Quiver.Hom.unop e)
    exact ⟨g, ef, Quiver.Hom.unop_inj ea⟩
  ext {z} {g k} e t :=
    (step_universal x r k.underlying.base.base (step x r ≫ k) rfl).unique
      ⟨congrArg Quiver.Hom.unop t, e⟩ ⟨rfl, rfl⟩

def projectionLift (v : ArrayAction) (H : Decoration) :
    PrismAction.CocartesianLift PrismAction.standardAction (prismFunctor v H) where
  obj z := ⟨z.1.underlying.pull (Topology.Prism.fst _ z.2.unop)⟩
  insertion z := step z.1 _
  cocart _ := step_cocart _ _
  «over» _ := Iso.refl _
  fac _ := comp_id _

def projectionData (v : ArrayAction) (H : Decoration) :
    PrismAction (ActiveCat (MarkedContext v H)) :=
  (projectionLift v H).prismAction

lemma here_projectionData {C : Type t} [Category.{w} C] [Relative C]
    {X : ActiveCat (MarkedContext v H) ⥤ C} (h : Inverts (MarkedArrays.W v H) X) :
    (projectionData v H).IsLocal X :=
  fun _ _ => h _ (w_step _ _)

end MarkedContext

namespace MarkedArrays

local notation "S" => IndexedSubstitution.indexedCat (ColorsOverPrism (Rectangles H))

lemma profileStructure_envSteps {x y : ActiveCat (MarkedContext v H)} {f : x ⟶ y} (hf : W v H f) :
    Grothendieck.activeCatCocart S ((profileStructure v H).map f) :=
  (Grothendieck.activeCatCocart_iff _ _).mpr (W_fiber hf)

variable (v H) in
lemma commutes_profileStructure :
    (MarkedContext.projectionData v H).Commutes (Grothendieck.splitPrismAction S).activeCat
      (profileStructure v H) :=
  (Grothendieck.preservesLift_activeCat S).commutes_of
    (MarkedContext.projectionLift v H).preservesLift.commutes
    (fun _ _ => profileStructure_envSteps (MarkedContext.w_step _ _))

lemma inverts_profileStructure {C : Type t} [Category.{w} C] [Relative C] [Saturated C]
    (f : Grothendieck.IntervalRetract (S).activeCat)
    {Y : ActiveCat (RectangleIndex H) ⥤ C} (hy : (Grothendieck.splitPrismAction S).activeCat.IsLocal
        Y) :
    Inverts (W v H) (profileStructure v H ⋙ Y) := by
  have fold := (Grothendieck.isLocal_activeCat S Y).mp hy
  have stable :=
    (Grothendieck.activeLocal_iff Y).mpr (f.invertsCocart (fun {_ _} => Saturated.sat) fold)
  intro x y g w
  exact stable.cocart (profileStructure_envSteps w)

variable (v H) in
lemma profileStructure_surjective :
    Function.Surjective (profileStructure v H).obj := by
  rintro ⟨i⟩
  obtain ⟨x, rfl⟩ := profileFunctor_surjective v H i
  exact ⟨⟨x⟩, rfl⟩

variable (v H) in
lemma clear_profileFunctor : (tight_profileFunctor v H).NullaryInitial := by
  have := Grothendieck.nullaryOut_isEquivalence S (fun _ => TermContext.uniqueNullary _)
  exact (HomotopyInitial.post_equivalence_iff _ (Grothendieck.nullaryOut S)).mp
    ((cellIndex v H).covers_nullaryBase.homotopyInitial.comp (HomotopyInitial.of_adjunction (prismFunctorAdj v H)))

lemma CouponCriterion.localSpaceEquiv_profile (r : CouponCriterion v H) (f : Grothendieck.IntervalRetract
      (S).activeCat) :
    (Grothendieck.splitPrismAction S).activeCat.LocalSpaceEquiv (W v H) (profileStructure v H) := by
  have : (profileStructure v H).EssSurj := ⟨fun y => by
    obtain ⟨x, rfl⟩ := profileStructure_surjective v H y
    exact ⟨x, ⟨Iso.refl _⟩⟩⟩
  have c := commutes_profileStructure v H
  have real := (Grothendieck.splitPrismAction S).real_activeCat
  apply (PrismAction.localDiagramEquiv_iff_ran c real _
    (inverts_profileStructure f) MarkedContext.here_projectionData (fun _ _ => res_detects_essSurj _)).mpr
  intro X hx Y e re
  have hy :=
    inverts_profileStructure (v := v) f ((MarkedContext.here_projectionData hx).ran c real re)
  apply PointwiseConservative.pointwise
  intro x
  obtain ⟨I, a, g, w⟩ := MarkedContext.reduce x
  rw [hoEval_iso_along g (hy _ w) (hx _ w), ← hoEval_rightAt_self]
  exact r I a _ (fun _ _ k h => hx k.right h)
    _ _ ((isRan_iff _ _).mp re _)

lemma CouponCriterion.localSpaceEquiv_profile_of_cover (r : CouponCriterion v H)
    (f : Grothendieck.IntervalRetract (S).activeCat)
    {I : Type} [SmallCategory I] {u : I ⥤ MarkedArrays v H} (h : AsphericCover u) :
    (Grothendieck.splitPrismAction S).activeCat.LocalSpaceEquiv
      ((W v H).inverseImage ((cellIndex v H).preservesSlots_send u).activeCat)
      (((cellIndex v H).preservesSlots_send u).activeCat ⋙ profileStructure v H) :=
  (((cellIndex v H).covers_send_activeCat h).localDiagramEquiv_inverseImage SmallSSet _
      ((W v H).id_mem ·)).comp
    (r.localSpaceEquiv_profile f)

end MarkedArrays

end

end OAI.Geometry.Skein.CouponArray

/-! ## The low reading of a chart inverts W -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

open CylinderMovie

section
variable {I J : Type} {a : I → MarkedDG} {b : J → MarkedDG}
variable (A : IndexedTensor a) (B : IndexedTensor b)

private lemma of_post {X Y : MarkedDG} (q : SupportedMap A.diagram X) (f : X ⟶ Y) [IsIso f]
    (h : MarkedDG.DKEquivalence (q.post f).map) : MarkedDG.DKEquivalence q.map :=
  (MarkedDG.dk_of_iso f).of_comp_left h

private lemma dk_disjointUses {t s r} (p : DisjointUnion t s r) :
    MarkedDG.DKEquivalence (A.diagram.decompose p) :=
  have := A.strong p
  MarkedDG.dk_of_iso _

lemma dk_emit [Finite J] (f : SupportMap A.diagram B.diagram)
    (h : ∀ j, MarkedDG.DKEquivalence (f.substitute (B.var j)).map)
    (t : Set J) : MarkedDG.DKEquivalence (f.component t).map := by
  induction t, Set.toFinite t using Set.Finite.induction_on with
  | empty =>
    apply of_post A _ B.diagram.unit.hom
    rw [f.unit]
    exact MarkedDG.dk_of_iso A.diagram.unit.hom
  | @insert j t hj _ ih =>
    have single : MarkedDG.DKEquivalence (f.component {j}).map :=
      of_post A _ (B.singletonIso j).hom (h j)
    have p : DisjointUnion (insert j t) {j} t :=
      ⟨Set.disjoint_singleton_left.mpr hj, Set.singleton_union⟩
    have := B.strong p

    apply of_post A _ (B.diagram.decompose p)
    rw [f.decompose]
    exact (dk_disjointUses A _).comp (single.tensor ih)

private lemma dk_map [Finite J] (f : SupportMap A.diagram B.diagram)
    (h : ∀ j, MarkedDG.DKEquivalence (f.substitute (B.var j)).map)
    {t s} (e : f.support t = s) : MarkedDG.DKEquivalence (f.map e) := by
  subst s
  rw [SupportMap.map, SupportedMap.atSupport_rfl]
  exact dk_emit A B f h t

end

variable {C : CylinderAlgebra .bare} {o : PrismExtension C} (X : TracedAlgebra v o)
  {x y : MarkedArrays v H}

lemma selector_is_dk (f : x ⟶ y) (s : f.arrayMap.Select)
    {i j} (p : f.arrayMap.hit i j) :
    let q := ((barDiagram X.image H).map f).op j
    q.support = {i} ∧ MarkedDG.DKEquivalence q.map := by
  have a := (s j.1).1
  have e : (x.layoutFamily.edgeColor i).pull f.base = y.layoutFamily.edgeColor j := by
    obtain ⟨_, d, rfl⟩ := p
    exact (v.inert (f.actsOn.atBar j.1) _ _ a d).choose
  rw [barDiagram_op, cellMap_inert _ _ p a e]
  exact ⟨rfl, (MarkedDG.dk_of_iso ((tensor X.image x).singletonIso i).hom).comp
    ((X.trace.dk_pull _ _).comp (MarkedDG.dk_of_iso _))⟩

lemma dk_inputMap (f : x ⟶ y) (j k) :
    MarkedDG.DKEquivalence (inputMap X.image f j k).map :=
  (MarkedDG.dk_of_iso ((tensor X.image x).singletonIso ⟨f.arrayMap.src j, k⟩).hom).comp
    (X.trace.dk_pull _ _)

lemma dk_w {i j : ActiveCat (MarkedContext v H)} (f : i ⟶ j) (h : MarkedArrays.W v H f) :

    MarkedDG.DKEquivalence ((barDiagram X.image H).splitDiagram.activeCat.map f) := by
  have d (j) :
      MarkedDG.DKEquivalence (((barDiagram X.image H).map f.underlying.base).op j).map := by
    obtain ⟨k, p, _⟩ := h.1.left j
    exact (selector_is_dk X _ h.1 p).2
  rw [show f = SlotSubset.exactActive f.underlying.base h.2 from SlotSubset.activeCat_ext rfl,
    (barDiagram X.image H).splitDiagram_full _ h.2]
  exact dk_map (tensor X.image i.underlying.base) (tensor X.image j.underlying.base) _ d _

end

end OAI.Geometry.Skein.CouponArray.Comparison

/-! ## Calibrated limits -/

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

open CylinderMovie Limits
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} (X : TracedAlgebra v o)

private lemma products_step (x : MarkedArrays v H) (r : P ⟶ x.prism) :
    (barDiagram X.image H).Products (fun _ : Unit => x.step r) := by
  let e : (Σ _ : Unit, x.M) ≃ x.M := ⟨Sigma.snd, fun j => ⟨(), j⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e, fun _ j => selector_is_dk X (x.step r) ArrayMap.Select.id
    ((ArrayMap.id_hit _ j.val).mpr rfl)⟩

private lemma products_pick (x : MarkedArrays v H) :
    (barDiagram X.image H).Products (fun i : x.M => x.pick i) := by
  let e : (Σ i : x.M, (x.cell i).M) ≃ x.M :=
    { toFun := Sigma.fst
      invFun := fun i => ⟨i, ArrayFamily.star, (x.cell_M _ _).mpr i.property⟩
      left_inv := by
        rintro ⟨i, j, h⟩
        obtain rfl := ArrayFamily.unique_star j
        rfl
      right_inv := fun _ => rfl }
  exact ⟨e, fun i j => selector_is_dk X (x.pick i) (ArrayMap.select_cell i.val)
    ((ArrayMap.cell_hit _ _ j.val).mpr rfl)⟩

variable {A : Atom} (s : LocalEquivalences A X.image)

include s in
private lemma coherentPoints_full (t : LabeledLayout Topology.Prism.unit (1, 1))
    (h : A.test _ (t.cast (0, 0))) :
    (barDiagram X.image H).CoherentPoints (MarkedArrays.full v H t) := by
  intro i hi
  obtain rfl := ArrayFamily.unique_star i
  refine s.point _ _ ?_
  let e := erase (MarkedArrays.full v H t) ArrayFamily.star
  change A.test _ (e (e.symm (t.cast (0, 0))))
  rw [Equiv.apply_symm_apply]
  exact h

private lemma we_of_singletonProduct {L R : SmallSSet} (f : L ⟶ R)
    (w : WeakEq (Pi.lift (fun _ : Unit => f))) : WeakEq f := by
  let π := Pi.π (fun _ : Unit => R) ()
  have : IsIso π := by
    refine ⟨⟨Pi.lift (fun _ : Unit => 𝟙 R), ?_, Pi.lift_comp_π ..⟩⟩
    ext i
    set_option backward.isDefEq.respectTransparency false in rw [assoc, Pi.lift_comp_π, comp_id, id_comp]
  have t := w.comp (WeakEq.iso π)
  unfold π at t
  rwa [Pi.lift_comp_π] at t

include s in
lemma uniqueSection (h : MarkedArrays.Vanishing v H A) {Y : MarkedArrays v H ⥤ SmallSSet}
    (c : (barDiagram X.image H).PreservesMarkedProducts Y) : ContractibleSections Y := by
  obtain ⟨L, p, hp⟩ := ExtendsRight.cone Y
  exact (ContractibleSections.iff hp).mpr (h Y
    (fun x _ r => we_of_singletonProduct _ (c.fan _ (products_step X x r)))
    (fun x => c.fan _ (products_pick X x))
    (fun t a => c.tip _ (coherentPoints_full X s t a))
    L p hp)

end

end OAI.Geometry.Skein.CouponArray.Comparison

namespace OAI.Geometry.Skein.CouponArray.Comparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

universe w
variable {v : ArrayAction} {H : Decoration} {P Q : Topology.Prism}

attribute [local instance] DGCat.relativeDK
open Limits

variable [HasColimitsOfSize.{0, 0} DGCat] [HasLimitsOfSize.{0, 0} DGCat]
  [HasCofFactorization DGCat] [MatchingAcyclicity DGCat] [CofCategory DGCat] [LeftProper DGCat]
    [CofibrantUnit DGCat]
  [HasLocalPresheafModels DGCat]

section
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [HasProjections I] [HasProjections J] [HasProjections K]
  {f : I ⥤ J} {g : J ⥤ K}

private lemma via_cover (s : PreservesSlots f) (t : PreservesSlots g)
    (c : AsphericCover s.activeCat)
    (clear : t.NullaryInitial) (i : AsphericNullary I) (k : AsphericNullary K)
    (m : SplitPrismAction K) (W : MorphismProperty (ActiveCat J))
    (P : ObjectProperty (SplitDiagram K DGCat))
    (eq : ∀ Y, P Y ↔ m.activeCat.IsLocal Y.activeCat)
    (localSpaceEquiv_profile : m.activeCat.LocalSpaceEquiv (W.inverseImage s.activeCat) (s.comp t).activeCat)

    (L : SplitDiagram J MarkedDG)
    (locality : ∀ ⦃x y : ActiveCat J⦄ (e : x ⟶ y), W e → MarkedDG.DKEquivalence (L.activeCat.map e))
    (small : DiagramConnected (StrictLifts (s.pullObj L))) :
    DiagramConnected (((strictLiftFamily L).pull (FullSubcat.forget P ⋙ t.pull DGCat)).Total) := by
  let a := s.comp t
  let V := W.inverseImage s.activeCat
  let Q := SplitDiagram.inverts DGCat V
  let d : LocalDiagramEquiv DGCat V m.activeCat.entries a.activeCat :=
    localSpaceEquiv_profile.transfer m.real_activeCat
  let ok (Y) (p : P Y) : Q (a.pullObj Y) := d.pre ((eq Y).mp p).inverts
  have cl : a.NullaryInitial := (s.nullaryInitial_of_covers c).comp clear
  let e := m.prismExtension DGCat a (cl.initialLan i k)
  have w : ZigzagEquivalence (a.restrictFullSubcat ok) :=
    e.zigzagEquivalence d SplitDiagram.weakEqInvariant_inverts (fun Y => (eq Y).mp) le_rfl ok
      (fun Y h _ => (eq Y).mpr h)
  have := c.isLocalization
  exact (StrictLifts.zigzagEquivalence_of s (verticals s.activeCat)
    L (FullSubcat.forget P ⋙ t.pull DGCat) Q
    (fun x => x.inverts (fun _ _ g h => locality (s.activeCat.map g) h))
    (fun y => ok y.val y.prop) (fun _ _ f => a.homotopical_pull DGCat f.prop)
    w).diagramConnected_of small

end

local notation "S" => IndexedSubstitution.indexedCat (ColorsOverPrism (Rectangles H))

lemma descent_of_locality
    (r : MarkedArrays.CouponCriterion v H)
    (flat : Grothendieck.IntervalRetract (S).activeCat)
    (A : BarAlgebra v)
    (locality : ∀ ⦃i j : ActiveCat (MarkedContext v H)⦄ (f : i ⟶ j), MarkedArrays.W v H f →
      MarkedDG.DKEquivalence ((barDiagram A H).splitDiagram.activeCat.map f))

    (small : DiagramConnected (StrictLifts
      (((MarkedArrays.cellIndex v H).preservesSlots_send (SimplexChain.last (MarkedArrays v H))).pullObj (barDiagram A H).splitDiagram))) :
    DiagramConnected (AlignedLifts A H) := by
  have eq (Y : SpatialAlgebra.Diagram (Rectangles H)) :
      InvertsSteps H Y ↔ (Grothendieck.splitPrismAction S).activeCat.IsLocal Y.activeCat :=
    (invertsSteps_iff Y).trans ⟨Grothendieck.ActiveLocal.isLocal,
     fun h => (Grothendieck.activeLocal_iff Y.activeCat).mpr (flat.invertsCocart (fun {_ _} => Saturated.sat)
       ((Grothendieck.isLocal_activeCat S _).mp h))⟩
  have c := SimplexChain.covers_last (MarkedArrays v H)
  exact via_cover ((MarkedArrays.cellIndex v H).preservesSlots_send (SimplexChain.last _))
    (MarkedArrays.tight_profileFunctor v H) ((MarkedArrays.cellIndex v H).covers_send_activeCat c)
    (MarkedArrays.clear_profileFunctor v H)
    (MarkedArrays.cellIndex v H).asphericNullary_chains (TotalContext.asphericNullary (ColorsOverPrism (Rectangles H)))
    (Grothendieck.splitPrismAction S) (MarkedArrays.W v H) (InvertsSteps H) eq (r.localSpaceEquiv_profile_of_cover flat c)
    (barDiagram A H).splitDiagram locality small

end

end OAI.Geometry.Skein.CouponArray.Comparison

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG CylinderMovie _root_.CategoryTheory Category
  MonoidalCategory Limits
attribute [local instance] DGCat.relativeDK

variable {v : ArrayAction} {C : CylinderAlgebra .bare} {o : SpatialAlgebra.PrismExtension C}
  {X : TracedAlgebra v o}
  {T : TestBars} {A : Atom}

namespace Comparison

private lemma coherentEnd_sub {I J : Type} [Finite J] {a : I → MarkedDG} {b : J → MarkedDG}
    {U : MarkedDG}
    (D : IndexedTensor a) (B : IndexedTensor b)
    (q : ∀ j, SupportedMap D.diagram (b j)) (d : SupportedMap.DisjointSupports q)
      (r : SupportedMap B.diagram U)
    (h : ∀ j, MarkedDG.DKEquivalence (q j).map) (s : MarkedDG.CoherentEnd r.map) :
    MarkedDG.CoherentEnd (B.substitute q d r).map := by
  have dk := dk_emit D B (B.supportMap q d) (fun j => by rw [B.supportMap_var]; exact h j) r.support
  exact dk.coherentEnd_pre.mpr s

lemma liftCriterion {H : Decoration} (s : LocalEquivalences A X.image)
    (h : MarkedArrays.Vanishing v H A) :
    (barDiagram X.image H).LiftCriterion where
  strong := strong _ _
  coherentEnd f j := by
    rw [barDiagram_op, cellMap]

    exact coherentEnd_sub (tensor X.image _) _ _ _ _ (dk_inputMap X f j.1)
      (s.barAction (f.actsOn.atBar j.1) j.2)
  limit := uniqueSection X s h

end Comparison

open Comparison

variable [HasColimitsOfSize.{0, 0} DGCat] [HasLimitsOfSize.{0, 0} DGCat]
  [HasCofFactorization DGCat] [MatchingAcyclicity DGCat] [CofCategory DGCat] [LeftProper DGCat]
    [CofibrantUnit DGCat]
  [HasLocalPresheafModels DGCat]

theorem contractibleLifts
    (meter : MarkedLiftContractibility)
    (couponCriterionHyp : ∀ H, MarkedArrays.CouponCriterion v H)
    (vanishing : ∀ H, MarkedArrays.Vanishing v H A)
    (flat : ∀ H, Grothendieck.IntervalRetract (IndexedSubstitution.indexedCat
          (ColorsOverPrism (Rectangles H))).activeCat)
    (r : Recognizable T X)
    (strength : LocalEquivalences A X.image) :
    ContractibleLifts T X := by
  intro H
  exact (ZigzagEquivalence.equivalence (record H (couponCriterionHyp .plain) r)).diagramConnected.mp
    (descent_of_locality (couponCriterionHyp H) (flat H) X.image (fun _ _ => dk_w X)
      (meter _ (liftCriterion strength (vanishing H))))

end

end OAI.Geometry.Skein.CouponArray
