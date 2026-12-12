import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.MarkedAdjunctions
import OAI.CategoryTheory.DG.OpenSeamExtension
import OAI.CategoryTheory.DG.SegalExtension
import OAI.Geometry.ExoticSphere.Excision.MarkedSeams

/-!
Compatible Segal presentations on both sides of a square and the corresponding pointed comparison of
restricted diagrams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot

def basepointDiagram {d : SplitSeam.{0}} (p : d.Node) : SplitSeam.{0} where
  Node := Unit
  Mark _ _ := Empty
  Closed := d.Closed
  West := d.West
  East := d.East
  WestMark i _ := d.WestMark i p
  EastMark j _ := d.EastMark j p
  canJoin := d.canJoin

variable {d : SplitSeam.{0}}

def basepointInclusion (p : d.Node) : (basepointDiagram p).Change d where
  node _ := p
  mark := Empty.elim
  closed h := h
  west i := i
  east j := j
  westMark k := k
  eastMark k := k
  map_canJoin h := h

def basepointPair (p : d.Node) (k : d.Pair) : (basepointDiagram p).Pair where
  west := k.west
  east := k.east
  opens := k.opens

abbrev DGDiagram (d : SplitSeam.{0}) := SplitDiagram (TermContext d.Slot) DGCat

abbrev restrictAtPoint (p : d.Node) (F : DGDiagram d) : DGDiagram (basepointDiagram p) :=
  (basepointInclusion p).wordMap.rename.preservesSlots.pullObj F

structure SegalReplacement (p : d.Node) (F : DGDiagram d) where
  Y : DGDiagram (basepointDiagram p)
  normalized : Y.UnderlyingCofibrant
  segal : Y.Segal
  cocone (k : (basepointDiagram p).Pair) (e : d.Closed) :
    IsHocolim (ho ((k.preservesCuts.pullObj Y).joinCone e))
  comparisonMap : Y ⟶ restrictAtPoint p F
  fullyFaithfulAlgebra : DGCat.QuasiFullyFaithful (comparisonMap.app ctx⟦arrow () ()⟧)
  west (i : d.West) : DGCat.QuasiFullyFaithful (comparisonMap.app ctx⟦west i ()⟧)
  east (j : d.East) : DGCat.QuasiFullyFaithful (comparisonMap.app ctx⟦east j ()⟧)
  generatesAlgebra : (Y.obj ctx⟦arrow () ()⟧).bundled.Generates
    (fun _ : Unit => Y.nullaryValue (SplitSeam.entry (d := basepointDiagram p) ()))

section

/-- Renaming on nullary generators. -/
abbrev restrictContext {e : SplitSeam.{0}} (f : d.Change e) :=
  f.wordMap.rename.preservesSlots.activeCat

theorem activeHom_singleton_ext {δ : SplitSeam.{0}} {x : ActiveCat (TermContext δ.Slot)}
    {a : δ.Slot}
    {u v : x ⟶ ActiveCat.mk ctx⟦a⟧}
    (h : (u.underlying.term 0).word () = (v.underlying.term 0).word ()) : u = v := by
  refine ActiveCat.Hom.ext (ext_arrow ?_)
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact Fin.elim0 i

variable {e : SplitSeam.{0}} (f : d.Change e)

theorem restrictContext_entry (p : d.Node) :
    (restrictContext f).map (SplitSeam.entry p) = SplitSeam.entry (f.node p) :=
  activeHom_singleton_ext rfl

theorem restrictContext_west {i : d.West} {p : d.Node} (x : d.WestMark i p) :
    (restrictContext f).map (insertKey (.west x)) = insertKey (.west (f.westMark x)) :=
  activeHom_singleton_ext rfl

theorem restrictContext_east {j : d.East} {p : d.Node} (y : d.EastMark j p) :
    (restrictContext f).map (insertKey (.east y)) = insertKey (.east (f.eastMark y)) :=
  activeHom_singleton_ext rfl

end

variable {p : d.Node}

namespace SegalReplacement

variable {F : DGDiagram d} (K : SegalReplacement p F)

abbrev comparisonMapA : K.Y.obj ctx⟦arrow () ()⟧ ⟶ F.obj ctx⟦arrow p p⟧ :=
  K.comparisonMap.app _

abbrev comparisonMapW (i : d.West) : K.Y.obj ctx⟦Slot.west i ()⟧ ⟶ F.obj ctx⟦Slot.west i p⟧ :=
  K.comparisonMap.app _

abbrev comparisonMapE (j : d.East) : K.Y.obj ctx⟦Slot.east j ()⟧ ⟶ F.obj ctx⟦Slot.east j p⟧ :=
  K.comparisonMap.app _

abbrev comparisonMapZ {i : d.West} {j : d.East} (h : d.canJoin i j) :
    K.Y.obj ctx⟦Slot.join i j h⟧ ⟶ F.obj ctx⟦Slot.join i j h⟧ :=
  K.comparisonMap.app _

theorem entry :
    K.comparisonMapA.obj (K.Y.nullaryValue (SplitSeam.entry (d := basepointDiagram p) ())) =
      F.nullaryValue (SplitSeam.entry p) :=
  (K.comparisonMap.nullaryValue_map _).trans (congrArg F.nullaryValue
      (restrictContext_entry (basepointInclusion p) ()))

theorem comparisonMapW_obj {i : d.West} (x : d.WestMark i p) :
    (K.comparisonMapW i).obj (K.Y.nullaryValue (insertKey (.west (d := basepointDiagram p) (q := ())
            (i := i) x))) =
      F.nullaryValue (insertKey (.west x)) :=
  (K.comparisonMap.nullaryValue_map _).trans (congrArg F.nullaryValue
      (restrictContext_west (basepointInclusion p) (p := ()) (i := i) x))

theorem comparisonMapE_obj {j : d.East} (y : d.EastMark j p) :
    (K.comparisonMapE j).obj (K.Y.nullaryValue (insertKey (.east (d := basepointDiagram p) (p := ())
            (j := j) y))) =
      F.nullaryValue (insertKey (.east y)) :=
  (K.comparisonMap.nullaryValue_map _).trans (congrArg F.nullaryValue
      (restrictContext_east (basepointInclusion p) (p := ()) (j := j) y))

end SegalReplacement

def GeneratesWest (F : DGDiagram d) (p : d.Node) (i : d.West) :=
  (F.obj ctx⟦west i p⟧).bundled.Generates
    (fun x : d.WestMark i p => F.nullaryValue (insertKey (.west x)))

def GeneratesEast (F : DGDiagram d) (p : d.Node) (j : d.East) :=
  (F.obj ctx⟦east j p⟧).bundled.Generates
    (fun y : d.EastMark j p => F.nullaryValue (insertKey (.east y)))

structure Generation (F : DGDiagram d) (p : d.Node) : Prop where
  west (i : d.West) : GeneratesWest F p i
  east (j : d.East) : GeneratesEast F p j

namespace SegalReplacement
variable {F : DGDiagram d} (K : SegalReplacement p F)

theorem weakEquivalence_comparisonMapW {i : d.West} (h : GeneratesWest F p i) :
    WeakEq (K.comparisonMapW i) := by
  refine ⟨K.west i, ?_⟩
  intro M e
  refine h M (fun x => ?_)
  dsimp only
  rw [← K.comparisonMapW_obj]
  exact e _

theorem weakEquivalence_comparisonMapE {j : d.East} (h : GeneratesEast F p j) :
    WeakEq (K.comparisonMapE j) := by
  refine ⟨K.east j, ?_⟩
  intro M e
  refine h M (fun y => ?_)
  dsimp only
  rw [← K.comparisonMapE_obj]
  exact e _

end SegalReplacement

section

open OAI.CategoryTheory.DG.BarGluing OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private lemma line_id {B : DGCat} {x : B.Obj} (u : DGHom B x x) :
    BarGluing.mapAt (𝟙 B) rfl rfl u = u := by
  change mapH (Cochain.id _) u = _
  rw [mapH_id]
  rfl

private lemma stroke_unit {B : DGCat} {x y : B.Obj} (e : y = x) :
    ∃ (η : DGHom B x y) (ε : DGHom B y x),
      Morita.Homogeneous 0 η ∧ Morita.Homogeneous 0 ε ∧ CompMapsToId (𝟙 B) η (𝟙 B) ε x := by
  subst y
  let u := (Morita.IndexedCategory.ofCategory B).one x
  have g : Morita.Homogeneous 0 u := (Morita.IndexedCategory.ofCategory B).one_degree _
  refine ⟨u, u, g, g, x, rfl, rfl, rfl, rfl, ?_⟩
  rw [line_id]
  exact Morita.id_cohomComp u

lemma unit_adj {s : Seam.{0}} (L : MarkedComposition s) (q : s.Node)
    (hd : L.composite (.unit q) (.unit q) = L.generator (.unit q))
    (hl : L.left (.unit q) q = 𝟙 _)
    (hr : L.right (.unit q) q = 𝟙 _) :
    Nonempty (L.Adj (.unit q) (.unit q)) := by
  obtain ⟨η, ε, g, g', e⟩ := stroke_unit hd
  refine ⟨⟨η, ε, 0, g, g', ?_, ?_⟩⟩ <;> rw [hl, hr] <;> exact e

lemma rigid_single {s : Seam.{0}} [Subsingleton s.Node]
    (L : MarkedComposition s) (q : s.Node)
    (hd : L.composite (.unit q) (.unit q) = L.generator (.unit q))
    (hl : L.left (.unit q) q = 𝟙 _)
    (hr : L.right (.unit q) q = 𝟙 _)
    (hg : (L.arrowCat q q).bundled.Generates (fun _ : Unit => L.generator (.unit q))) :
    L.Rigid := by
  have u := unit_adj L q hd hl hr
  constructor
  all_goals
    intro p₁ p₂
    obtain rfl := Subsingleton.elim q p₁
    obtain rfl := Subsingleton.elim q p₂
    intro M h
    exact hg M fun _ => h ⟨.unit _, _, u⟩

end

theorem rigid_pullback_of_generates_entry [Subsingleton d.Node] (k : d.Pair) (q : d.Node)
    {X : DGDiagram d}
    (h : (X.obj ctx⟦arrow q q⟧).bundled.Generates
      (fun _ : Unit => X.nullaryValue (SplitSeam.entry q))) :
    (k.preservesCuts.pullObj X).Rigid := by
  let u : Seam.NullaryArrow q q := .unit q
  have key :
      (k.preservesCuts.pullObj X).seamAction.generator u = X.nullaryValue (SplitSeam.entry q) :=
    congrArg X.nullaryValue (show k.preservesCuts.activeCat.map u.toMap = SplitSeam.entry q from activeHom_singleton_ext rfl)
  apply rigid_single _ q
  · rw [key]
    exact congrArg X.nullaryValue (show k.preservesCuts.activeCat.map (u.compose u) =
        SplitSeam.entry q from activeHom_singleton_ext rfl)
  · exact (congrArg X.act (show k.preservesCuts.activeCat.map (u.left q) =
          𝟙 _ from activeHom_singleton_ext rfl)).trans
      X.act_id
  · exact (congrArg X.act (show k.preservesCuts.activeCat.map (u.right q) =
          𝟙 _ from activeHom_singleton_ext rfl)).trans
      X.act_id
  · rw [key]; exact h

theorem SegalReplacement.rigid {F : DGDiagram d} (K : SegalReplacement p F)
    (k : (basepointDiagram p).Pair) :
    (k.preservesCuts.pullObj K.Y).Rigid :=
  letI : Subsingleton (basepointDiagram p).Node := inferInstanceAs (Subsingleton Unit)
  rigid_pullback_of_generates_entry k () K.generatesAlgebra

end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.CategoryTheory.DG _root_.CategoryTheory Category

section
open OAI.CategoryTheory.DG.HasObjectLabels

abbrev emptyContextNaming {C : Type} [SubstitutionSystem.{0} C] : HasObjectLabels (TermContext C) :=
  let e : IsEmpty (Slot (ctx⟦⟧ : TermContext C)) := ⟨fun i => Fin.elim0 i⟩
  HasObjectLabels.byBaseObj ctx⟦⟧ e (fun _ h => (TermContext.uniqueNullary C).unique e h)

attribute [local instance] emptyContextNaming

variable {C : Type} [SubstitutionSystem.{0} C]

/-- Generated by nullaries. -/
def MarksGenerate (X : SplitDiagram (TermContext C) DGCat) : Prop :=
  ∀ x, (X.obj x).bundled.Generates (mark X)

variable {X Y : SplitDiagram (TermContext C) DGCat}

theorem marksGenerate_activeDiagram (X : SplitDiagram (TermContext C) DGCat) :
    MarksGenerate (labelledDiagram X) := by
  intro x
  rw [funext (labelledDiagram_mark X)]
  -- Generation by all objects.
  exact ((DGCat.weakEq_morita _).mp (WeakEq.id _)).2

theorem marksGenerate_congr {f : X ⟶ Y} (h : WeakEq f) :
    MarksGenerate X ↔ MarksGenerate Y := by
  constructor
  · intro hX x
    exact BarGluing.generates_image (hX x) (h x).2 (fun n => ⟨n, (mark_natural f n).symm⟩)
  · intro hY x
    exact BarGluing.generates_of_fullyFaithful (hY x) (h x).1 (fun n => ⟨n, mark_natural f n⟩)

theorem fullyFaithful_pointer (X : SplitDiagram (TermContext C) DGCat) (x : TermContext C) :
    DGCat.QuasiFullyFaithful ((labelInclusion X).app x) :=
  DGCat.qff_inducedInclusion _

private theorem fills_of_surj {A B : DGCat} {f : A ⟶ B}
    (h : Function.Surjective f.obj) : DGCat.SplitGenerates f := by
  intro M e
  refine ((DGCat.weakEq_morita _).mp (WeakEq.id B)).2 M ?_
  rintro y
  obtain ⟨x, rfl⟩ := h y
  exact e x

theorem activeDiagram_segal (seg : X.Segal) : (labelledDiagram X).Segal := by
  intro x y z p q c
  constructor
  · have fw := fullyFaithful_pointer X
    refine DGCat.QuasiFullyFaithful.left ?_ ((fw y).tensor (fw z))
    rw [← (labelInclusion X).split]
    exact (fw x).comp (seg c).1
  · refine fills_of_surj ?_
    rintro ⟨l, r⟩
    have s : Complementary (l : ctx⟦⟧ ⟶ y) (r : ctx⟦⟧ ⟶ z) :=
      Set.ext fun i => Fin.elim0 i
    obtain ⟨f, _, hl, hr⟩ := TermContext.glue_cut c s
    exact ⟨f, Prod.ext hl hr⟩

private theorem exists_markedResolution
    [MatchingAcyclicity DGCat] (seg : X.Segal) :
    ∃ (Y : SplitDiagram (TermContext C) DGCat) (f : Y ⟶ X),
      Y.UnderlyingCofibrant ∧ Y.Segal ∧ MarksGenerate Y ∧ (∀ x, DGCat.QuasiFullyFaithful
          (f.app x)) := by
  have w := SplitDiagram.weakEq_augmentation (labelledDiagram X)
  have := w.isIso
  exact ⟨_, SplitDiagram.augmentation.app _ ≫ labelInclusion X,
      SplitDiagram.underlyingCofibrant_replacement _,
    (SplitDiagram.segal_congr (ho (SplitDiagram.augmentation.app _))).mpr (activeDiagram_segal seg),
    (marksGenerate_congr w).mpr (marksGenerate_activeDiagram X),
    fun x => (w x).1.comp (fullyFaithful_pointer X x)⟩

end

section

variable {C D : Type} [SubstitutionSystem.{0} C] [SubstitutionSystem.{0} D]
  {r : TermContext C ⥤ TermContext D}
    (h : PreservesSlots r)

private theorem unit_weakEquivalence
    [h.activeCat.Full] [h.activeCat.Faithful]
    {X : SplitDiagram (TermContext C) DGCat} (hx : X.UnderlyingCofibrant) :
    WeakEq ((h.splitExtensionAdj DGCat).unit.app X) := by
  have u := (h.splitExtension_ctx_isLan hx).iso_ff
  rw [PreservesCuts.underlyingMap_ho] at u
  exact (SplitDiagram.weakEq_forget_iff _).mp (CofCategory.sat _ u)

private theorem exists_segalPresentation [ContinuousTensor DGCat] [MatchingAcyclicity DGCat]
    [h.activeCat.Full] [h.activeCat.Faithful]
    {X : SplitDiagram (TermContext D) DGCat}
    (seg : (h.pullObj X).Segal)
    (P : SplitDiagram (TermContext D) DGCat → Prop)
    (more : ∀ {U : SplitDiagram (TermContext C) DGCat},
      U.UnderlyingCofibrant → P ((h.splitExtension DGCat).obj U)) :
    ∃ (Y : SplitDiagram (TermContext D) DGCat) (f : Y ⟶ X),
      Y.UnderlyingCofibrant ∧ Y.Segal ∧ P Y ∧ MarksGenerate (h.pullObj Y) ∧
        ∀ x, DGCat.QuasiFullyFaithful (f.app (r.obj x)) := by
  obtain ⟨U, g, nu, su, au, ff⟩ := exists_markedResolution seg
  let f := ((h.splitExtensionAdj DGCat).homEquiv U X).symm g

  have fac : (h.splitExtensionAdj DGCat).unit.app U ≫ (h.pull DGCat).map f = g :=
    ((h.splitExtensionAdj DGCat).homEquiv_unit U X f).symm.trans (Equiv.apply_symm_apply _ g)
  have w := unit_weakEquivalence h nu
  refine ⟨_, f, nu.splitExtension h, h.splitExtension_segal nu su, more nu,
      (marksGenerate_congr w).mp au, ?_⟩
  rw [← fac] at ff
  intro x
  exact DGCat.QuasiFullyFaithful.right (ff x) (w x)

end

open OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot

variable {d : SplitSeam.{0}}

abbrev restrictDiagram (X : DGDiagram d) : DGDiagram d.withoutJoins :=
  d.includeOpen.wordMap.rename.preservesSlots.pullObj X

structure SegalPresentation (X : DGDiagram d) where
  Y : DGDiagram d
  comparison : Y ⟶ X
  normalized : Y.UnderlyingCofibrant
  segal : Y.Segal
  cocone (k : d.Pair) (e : d.Closed) :
    IsHocolim (ho ((k.preservesCuts.pullObj Y).joinCone e))
  marksGenerate : MarksGenerate (restrictDiagram Y)
  fullyFaithful (x : TermContext d.withoutJoins.Slot) : DGCat.QuasiFullyFaithful (comparison.app (d.includeOpenCtx.obj x))

theorem segalPresentation [ContinuousTensor DGCat] [MatchingAcyclicity DGCat]
    {X : DGDiagram d} (seg : (restrictDiagram X).Segal) :
    Nonempty (SegalPresentation X) := by
  let h := d.includeOpen.wordMap.rename.preservesSlots
  have : h.activeCat.Full := d.includeOpen_activeCat_full
  have : h.activeCat.Faithful := d.includeOpen_activeCat_faithful
  let P : DGDiagram d → Prop := fun Y =>
    ∀ (k : d.Pair) (e : d.Closed),
      IsHocolim (ho ((k.preservesCuts.pullObj Y).joinCone e))

  obtain ⟨Y, f, n, s, c, a, e⟩ := exists_segalPresentation h (X := X) seg P
    (fun {_} hu k e => k.from_withoutJoins e _ (h.splitExtension_ctx_isLan hu))
  exact ⟨⟨Y, f, n, s, c, a, e⟩⟩

open OAI.CategoryTheory.DG.WordGrammar

private theorem no_return (j : d.East) (q : d.Node)
    {l : Word (ctx⟦⟧ : TermContext d.Slot)}
    (h : Runs (S := Letter (ctx⟦⟧ : TermContext d.Slot)) Letter.profile ⟨Vertex.right j,
          Vertex.node q⟩ l) : False := by
  cases l with
  | nil =>
    cases (show Vertex.right j = Vertex.node q from h)
  | cons a l =>
    rcases a with ⟨(⟨i,_⟩|k),_⟩
    · exact Fin.elim0 i
    · cases k <;> cases h.1

private theorem algebra_nil
    (hm : ∀ a b, IsEmpty (d.Mark a b)) (p q : d.Node)
    {l : Word (ctx⟦⟧ : TermContext d.Slot)}
    (h : Runs (S := Letter (ctx⟦⟧ : TermContext d.Slot)) Letter.profile ⟨Vertex.node p,
          Vertex.node q⟩ l) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    rcases a with ⟨(⟨i,_⟩|k),_⟩
    · exact Fin.elim0 i
    · cases k with
      | act k => exact ((hm _ _).false k).elim
      | west => cases h.1
      | east => exact (no_return _ q h.2).elim

theorem algebra_unit
    (hm : ∀ a b, IsEmpty (d.Mark a b)) (p : d.Node)
    (f : ctx⟦⟧ ⟶ ctx⟦arrow p p⟧) :
    f = (SplitSeam.entry p).underlying := by
  refine ext_arrow (Fin.cases ?_ (fun i => Fin.elim0 i))
  exact algebra_nil hm p p ((f.term 0).spans ()).runs

attribute [local instance] emptyContextNaming

theorem MarksGenerate.unit {Y : DGDiagram d}
    (h : MarksGenerate (restrictDiagram Y))
    (hm : ∀ a b, IsEmpty (d.Mark a b)) (p : d.Node) :
    (Y.obj ctx⟦arrow p p⟧).bundled.Generates (fun _ : Unit => Y.nullaryValue
        (SplitSeam.entry p)) := by
  intro M e
  let p' : d.withoutJoins.Node := p
  refine h ctx⟦arrow p' p'⟧ M (fun f => ?_)
  rw [algebra_unit (d := d.withoutJoins) hm p' f]
  have eq :
      HasObjectLabels.mark (restrictDiagram Y) (SplitSeam.entry p').underlying =
        Y.nullaryValue (SplitSeam.entry p) :=
    congrArg Y.nullaryValue (restrictContext_entry d.includeOpen p')
  rw [eq]
  exact e ()

end EasternComparison

end

end OAI.Geometry.ExoticSphere

/-! ## Marked joint comparison -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam Excision.ChamberSquare
open _root_.CategoryTheory Category

variable {d : SplitSeam.{0}} {p : d.Node}

structure MatchedPair (d : SplitSeam.{0}) (p : d.Node) where
  i : d.West
  j : d.East
  pairing : d.canJoin i j
  x : d.WestMark i p
  y : d.EastMark j p

namespace MatchedPair

variable (f : MatchedPair d p)

abbrev markedSeam : MarkedSeam d := ⟨p, f.i, f.j, f.pairing, f.x, f.y⟩

abbrev restrictedSeam : MarkedSeam (basepointDiagram p) := ⟨(), f.i, f.j, f.pairing, f.x, f.y⟩

abbrev pair : d.Pair := ⟨f.i, f.j, fun _ => f.pairing⟩

abbrev restrictedPair := basepointPair p f.pair

theorem restrictContext_north :
    (restrictContext (basepointInclusion p)).map f.restrictedSeam.north = f.markedSeam.north :=
  activeHom_singleton_ext rfl

theorem restrictContext_west :
    (restrictContext (basepointInclusion p)).map f.restrictedSeam.west = f.markedSeam.west :=
  activeHom_singleton_ext rfl

theorem restrictContext_east :
    (restrictContext (basepointInclusion p)).map f.restrictedSeam.east = f.markedSeam.east :=
  activeHom_singleton_ext rfl

theorem restrictContext_south :
    (restrictContext (basepointInclusion p)).map f.restrictedSeam.south = f.markedSeam.south :=
  activeHom_singleton_ext rfl

theorem restrictContext_atZ :
    (restrictContext (basepointInclusion p)).map f.restrictedSeam.atZ = f.markedSeam.atZ := by
  rw [MarkedSeam.atZ, Functor.map_comp]
  exact congrArg₂ (fun u v => u ≫ v) (EasternComparison.restrictContext_east _ _)
    f.restrictContext_east

variable {F : DGDiagram d} (K : SegalReplacement p F)

theorem comparisonMapZ_obj :
    (K.comparisonMapZ f.pairing).obj (K.Y.nullaryValue f.restrictedSeam.atZ) =
      F.nullaryValue f.markedSeam.atZ :=
  (K.comparisonMap.nullaryValue_map _).trans (congrArg F.nullaryValue f.restrictContext_atZ)

abbrev comparisonMapTile : PointedSquare := f.restrictedSeam.pointedSquare K.Y

abbrev pointedSquare (F : DGDiagram d) : PointedSquare := f.markedSeam.pointedSquare F

theorem north :
    K.Y.act f.restrictedSeam.north ≫ (K.comparisonMapE f.j) = K.comparisonMapA ≫
      F.act f.markedSeam.north :=
  (K.comparisonMap.act_natural f.restrictedSeam.north).trans
    (congrArg (fun k => K.comparisonMapA ≫ F.act k) f.restrictContext_north)

theorem west :
    K.Y.act f.restrictedSeam.west ≫ (K.comparisonMapW f.i) = K.comparisonMapA ≫
      F.act f.markedSeam.west :=
  (K.comparisonMap.act_natural f.restrictedSeam.west).trans
    (congrArg (fun k => K.comparisonMapA ≫ F.act k) f.restrictContext_west)

theorem east :
    K.Y.act f.restrictedSeam.east ≫ (K.comparisonMapZ f.pairing) = (K.comparisonMapE f.j) ≫
      F.act f.markedSeam.east :=
  (K.comparisonMap.act_natural f.restrictedSeam.east).trans
    (congrArg (fun k => (K.comparisonMapE f.j) ≫ F.act k) f.restrictContext_east)

theorem south :
    K.Y.act f.restrictedSeam.south ≫ (K.comparisonMapZ f.pairing) = (K.comparisonMapW f.i) ≫
      F.act f.markedSeam.south :=
  (K.comparisonMap.act_natural f.restrictedSeam.south).trans
    (congrArg (fun k => (K.comparisonMapW f.i) ≫ F.act k) f.restrictContext_south)

def comparison : SquareMap (f.comparisonMapTile K) (f.pointedSquare F) where
  A := pointedMap _ _ K.comparisonMapA K.entry
  T := pointedMap _ _ (K.comparisonMapE _) (K.comparisonMapE_obj _)
  L := pointedMap _ _ (K.comparisonMapW _) (K.comparisonMapW_obj _)
  Z := pointedMap _ _ (K.comparisonMapZ _) (f.comparisonMapZ_obj K)
  north := Under.UnderMorphism.ext (f.north K)
  east := Under.UnderMorphism.ext (f.east K)
  south := Under.UnderMorphism.ext (f.south K)
  west := Under.UnderMorphism.ext (f.west K)

theorem beckChevalley [BarGluing.HasBarGluing] (e : d.Closed) :
    TwoSidedBeckChevalley
      (f.comparisonMapTile K).north.right (f.comparisonMapTile K).west.right
      (f.comparisonMapTile K).east.right (f.comparisonMapTile K).south.right :=
  BarGluing.HasBarGluing.join_splitSeam f.restrictedPair e K.segal
    (K.rigid _) (K.cocone _ _) f.restrictedSeam.x f.restrictedSeam.y

end MatchedPair

end EasternComparison

end

end OAI.Geometry.ExoticSphere
