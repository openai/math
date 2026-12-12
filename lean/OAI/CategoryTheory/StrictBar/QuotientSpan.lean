import OAI.CategoryTheory.DG.ActiveFactorization
import OAI.CategoryTheory.StrictBar.StrandPotentials

/-!
A span from the truncated diagram to the marked quotient transports classes and compatible
potentials.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open MarkedContext

structure AdmissibleReduction (P : SplitDiagram (MarkedContext C) DG.DGCat) :
    Prop extends MarkedReduction P where

  trivialCover {x y : MarkedContext C} {f : x ⟶ y} (h : Active f) (i : IsIso f.context) :
    TrivialCover (P.map h)
  section_bij {x y : MarkedContext C} {p : x ⟶ y} (g : StrandProjection p.context)
      {f : y ⟶ x} (e : f ≫ p = 𝟙 y) :
    Function.Bijective (P.map (section_active e)).obj

lemma MarkedQuotient.admissibleReduction {R : SplitDiagram (TotalContext C) DG.DGCat}
    (b : MarkedQuotient R) (h : SiteGenerated R) : AdmissibleReduction b.P where
  toMarkedReduction := b.markedReduction h
  trivialCover {x y f} a i := by
    apply (b.trivialCover x).post.mp
    rw [← b.π.natural]
    have := R.map_iso ((active_context f).mpr a)
    exact (TrivialCover.iso (R.map ((active_context f).mpr a))).comp (b.trivialCover y)
  section_bij {x y p} g {f} e := by
    have k : f.context ≫ p.context = 𝟙 y.context := congrArg (fun v => v.context) e
    apply (Function.Bijective.of_comp_iff _ (b.trivialCover y).obj).mp
    change Function.Bijective (b.π.app y ≫ b.P.map (section_active e)).obj
    rw [← b.π.natural]
    exact (b.trivialCover x).obj.comp (h.section_bij g k)

variable (C)

def unmarked : TotalContext C ⥤ MarkedContext C where
  obj x := ⟨x,∅, fun _ e => e.elim⟩
  map f := ⟨f, fun _ _ _ e => e.elim⟩

omit [StrandGrammar.FunctorialWiring C] in
lemma unmarked_trim : StrictOnSlots (unmarked C) where
  slots _ := rfl
  slotMaps _ _ := (congrFun Option.map_id _).symm
  proj h := ⟨h, fun _ _ _ => Iff.rfl⟩

abbrev unmarkedSites := WeightedSites.forget C true ⋙ unmarked C

lemma unmarkedSites_trim : StrictOnSlots (unmarkedSites C) where
  slots _ := rfl
  slotMaps _ _ := (congrFun Option.map_id _).symm
  proj h := (unmarked_trim C).proj h.1

abbrev bare := (unmarkedSites_trim C).preservesSlots.toPreservesCuts.pull DG.DGCat

lemma iso_apps {J : Type*} [Category* J] [HasProjections J] {F G : SplitDiagram J DG.DGCat}
    (f : F ⟶ G) (h : ∀ x, IsIso (f.app x)) : IsIso f := by
  have m : ObjectwiseMono f := fun x => inferInstance
  have := m.mono
  obtain ⟨k, e⟩ := m.lift (𝟙 G) (fun x => ⟨_, IsIso.inv_hom_id _⟩)
  exact ⟨k, by rw [← cancel_mono f, assoc, e, comp_id, id_comp], e⟩

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open BigradedDG.Curved DG.DGCat MarkedContext

namespace MarkedStrandInsertion

variable {i : I} (d : Fin 2 → C i) (hs : shape (d 0) ≠ strand)
  (ha : shape (d 1) = strand)

abbrev site := (unmarked C).obj (singleColor (d 0))

abbrev pair := (unmarked C).obj ((fiberIncl C i).obj (StrandInsertion.pair d))

abbrev fill : MarkedStrandInsertion.site d ⟶ pair d :=
  (unmarked C).map (StrandInsertion.unitAction d ha).fill

abbrev insert (n : PinIndex d) : pair d ⟶ MarkedStrandInsertion.site d :=
  (unmarked C).map (StrandInsertion.inducedOp d hs ha n n.isLt)

abbrev markedPair : MarkedContext C where
  context := (pair d).context
  marked := {(1 : Fin 2)}
  strandSlots := by rintro _ rfl; exact ha

abbrev markStrand : pair d ⟶ markedPair d ha :=
  ⟨𝟙 _, fun _ _ _ e => e.elim⟩

section
omit [StrandGrammar.FunctorialWiring C]

lemma filling : Active (fill d ha) := (StrandInsertion.unitAction d ha).active

lemma active_insert (n) : Active (insert d hs ha n) :=
  StrandInsertion.active_inducedOp d hs ha n n.isLt

lemma active_markStrand : Active (markStrand d ha) := Active.id ((pair d).context)

lemma strand_support : live (StrandInsertion.unitAction d ha).toStrand = {(1 : Fin 2)} :=
  (Grothendieck.live_fiberInclusion (IndexedSubstitution.indexedCat C) (i := i)
      (StrandInsertion.proj d 1)).trans (StrandInsertion.live_proj d 1)

lemma p_strict :
    MarkedContext.Strict (markedPair d ha) (MarkedStrandInsertion.site d)
      (StrandInsertion.unitAction d ha).toSite := by
  intro i _ w
  change i ∈ {(1 : Fin 2)} ↔ False
  rw [← strand_support d ha, (StrandInsertion.unitAction d ha).cuts.compl]
  exact iff_of_false (fun e => e ⟨_, w⟩) id

abbrev p : markedPair d ha ⟶ MarkedStrandInsertion.site d :=
  ⟨(StrandInsertion.unitAction d ha).toSite, fun _ _ w => (p_strict d ha w).mp⟩

abbrev q : markedPair d ha ⟶ markedColor (d 1) ha :=
  ⟨(StrandInsertion.unitAction d ha).toStrand, fun _ _ _ _ => Set.mem_univ _⟩

lemma cuts : Cuts (p d ha) (q d ha) :=
  ⟨⟨(StrandInsertion.unitAction d ha).cuts.fst, p_strict d ha⟩,
   ⟨(StrandInsertion.unitAction d ha).cuts.snd, fun _ _ w =>
     iff_of_true (show _ ∈ {(1 : Fin 2)} by rw [← strand_support d ha]; exact ⟨_, w⟩)
       (Set.mem_univ _)⟩, (StrandInsertion.unitAction d ha).cuts.compl⟩

end

def PotentialAction {P : SplitDiagram (MarkedContext C) DG.DGCat} (g : MarkedReduction P)
    (L : StrandPotentials P)
    (n : PinIndex d) {x : (P.obj (MarkedStrandInsertion.site d)).Obj} (z : EndClass _ x) : Prop :=
  ∃ r : EndClass _ ((P.map (filling d ha)).obj x),
    MapsClass (P.map (active_insert d hs ha n)) r z ∧
    MapsClass (P.map (active_markStrand d ha)) r
      ((L.slotPotential g (markedPair d ha) (1 : Fin 2) rfl).cls
          ((P.map (active_markStrand d ha)).obj
        ((P.map (filling d ha)).obj x)))

end MarkedStrandInsertion

section
variable {A B D : DG.DGCat} {f : A ⟶ B} {U : Potential A} {V : Potential B}
  {a : A.Obj} {b : B.Obj}

lemma mapsClass_of_sends (h : PreservesPotential U V f) (e : f.obj a = b) :
    MapsClass f (U.cls a) (V.cls b) := by
  subst b
  refine ⟨rfl, ?_⟩
  change mapH (f.map a a) ((A.homComplex a a).cl _ _) = V.cls _
  simp only [mapH_cl, h a]
  rfl

lemma tensorPotential_right_cls (a : A.Obj) (V : Potential B) (b : B.Obj) :
    ((Potential.zero _).externalTensor V).cls (a, b) = MapsClass.rightEndClass a (V.cls b) := by
  have h := mapsClass_of_sends (tensorPotential_right V a) (a := b) (b := (a, b)) rfl
  exact h.sends.symm

lemma mapsClass_cancel_with {g : B ⟶ D} {W : Potential D} {d : D.Obj}
    {m : EndClass A a} (w : QuasiFullyFaithful g) (h : PreservesPotential V W g)
    (e : f.obj a = b) (t : MapsClass (f ≫ g) m (W.cls d)) :
    MapsClass f m (V.cls b) :=
  MapsClass.left w (mapsClass_of_sends h ((congrArg _ e.symm).trans t.obj)) e t

end

namespace MarkedQuotient

open MarkedStrandInsertion

variable {R : SplitDiagram (TotalContext C) DG.DGCat} (b : MarkedQuotient R) (h : SiteGenerated R)
  (u : StrandClass R)
  {i : I} (d : Fin 2 → C i) (hs : shape (d 0) ≠ strand)
  (ha : shape (d 1) = strand)

lemma mapsClass_marking {x : (R.obj (singleColor (d 0))).Obj}
    {r : EndClass _ ((R.map (StrandInsertion.unitAction d ha).active).obj x)}
    (hr : MapsClass (R.split (StrandInsertion.unitAction d ha).cuts) r
      (MapsClass.rightEndClass x (u.classAt (d 1) ha)))
    {z : (b.P.obj (markedPair d ha)).Obj}
    (e : (b.π.app (pair d) ≫ b.P.map (active_markStrand d ha)).obj
      ((R.map (StrandInsertion.unitAction d ha).active).obj x) = z) :
    MapsClass (b.π.app (pair d) ≫ b.P.map (active_markStrand d ha)) r
      (((b.strandPotentials h u).slotPotential (b.markedReduction h) (markedPair d ha)
            (1 : Fin 2) rfl).cls z) := by
  have := b.fullyMarked.split (cuts d ha) (fullyMarked_context ha)
  let y := (b.π.app (markedColor _ ha)).obj (strandUnitObject R (d 1) ha)
  have t := (b.strandPotentials h u).onSlot (b.markedReduction h)
    (show (1 : Fin 2) ∈ _ from rfl) (cuts d ha) (markedStrand_context ha) (strand_support d ha)
  refine mapsClass_cancel_with (TrivialCover.iso _).fiberTrivialFib.ff t e
    (d := ((b.π.app (MarkedStrandInsertion.site d)).obj x, y)) ?_
  rw [tensorPotential_right_cls, ← b.π.natural]

  have k : ((before C).obj R).map (active_markStrand d ha) = 𝟙 _ := R.map_id _
  rw [k, id_comp, b.π.split]
  exact hr.comp (MapsClass.tensor_right rfl (b.strandPotentials_mapsClass h u (d 1) ha y))

lemma potentialAction (n : PinIndex d) {x : (R.obj (singleColor (d 0))).Obj} {z : EndClass _ x}
    (tr : ActsBy R (StrandInsertion.unitAction d ha) (StrandInsertion.active_inducedOp d hs ha n
          n.isLt)
      x (u.classAt (d 1) ha) z)
    {y : (b.P.obj (MarkedStrandInsertion.site d)).Obj} {v : EndClass _ y}
    (k : MapsClass (b.π.app (MarkedStrandInsertion.site d)) z v) :
    PotentialAction d hs ha (b.markedReduction h) (b.strandPotentials h u) n v := by
  obtain ⟨r, s, t⟩ := tr
  have e : (b.π.app (pair d)).obj ((R.map (StrandInsertion.unitAction d ha).active).obj x) =
      (b.P.map (filling d ha)).obj y :=
    (obj_congr (b.π.natural (filling d ha)) x).trans (congrArg _ k.obj)
  have w : MapsClass _ r (mapClass (b.π.app (pair d)) e r) := ⟨e, rfl⟩
  refine ⟨_, w.right ?_, w.right ?_⟩
  · rw [← b.π.natural]
    exact t.comp k
  · exact b.mapsClass_marking h u d ha s (congrArg _ e)

end MarkedQuotient

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat

structure PotentialDiagram (F : SplitDiagram (TotalContext C) DG.DGCat) where
  P : SplitDiagram (MarkedContext C) DG.DGCat
  admissible : AdmissibleReduction P
  siteIso : (restrictSites C).obj F ≅ (bare C).obj P
  strandPotentials (p : StrandClass F) : StrandPotentials P
  potentialAction {i : I} (d : Fin 2 → C i)
      (hs : shape (d 0) ≠ strand) (ha : shape (d 1) = strand)
      (price : ℕ → ℝ)
      (p : StrandClass F)
      {a : (F.obj (singleColor (d 0))).Obj}
      {z : PinIndex d → EndClass _ a}
      (h : PinClasses d hs ha p a z) (n : PinIndex d) :
    MarkedStrandInsertion.PotentialAction d hs ha admissible.toMarkedReduction (strandPotentials p) n
      (mapClass (siteIso.hom.app (weightedSite d hs price)) rfl (z n))

variable {F : SplitDiagram (TotalContext C) DG.DGCat}

namespace ReducedSubdiagram

variable (s : ReducedSubdiagram F) (p : StrandClass F)

lemma strandClass_lift : ∃ q : StrandClass s.R, q.Keeps p s.ι := by
  choose b hb using fun (i : I) (c : C i) (h : shape c = strand) =>
    (MapsClass.lift (s.strandSlots c h) (strandUnitObject_nat s.ι c h) (p.classAt c h)).exists
  refine ⟨⟨fun c h => b _ c h, ?_, ?_⟩, fun _ c h => hb _ c h⟩
  · intro i c h
    apply (mapClass _ _).reflects_degree (MapsClass.bij (s.strandSlots c h) (strandUnitObject_nat _ c h)).1
    rw [(hb i c h).sends]
    exact p.degree c h
  · intro i j f c h k
    let := (s.reducedDiagram.siteGenerated.strands_unique (strandsOnly_singleton k)).some
    let g : singleColor c ⟶ singleColor (IndexedSubstitution.carry f c) :=
      Grothendieck.lift (IndexedSubstitution.indexedCat C) f (StrandInsertion.single c)
    have a : Active g := step_active f (StrandInsertion.single c)
    change MapsClass (s.R.map a) _ _
    refine MapsClass.left (s.strandSlots _ k) (hb _ _ k) (Subsingleton.elim ..) ?_
    rw [s.ι.natural]
    exact (hb i c h).comp (p.natural f c h k)

def strandClass : StrandClass s.R := (s.strandClass_lift p).choose

lemma keeps : (s.strandClass p).Keeps p s.ι := (s.strandClass_lift p).choose_spec

lemma pinClasses_lift (w : AdmissibleInput F) {i : I} (d : Fin 2 → C i)
    (hs : shape (d 0) ≠ strand) (ha : shape (d 1) = strand)
    {a : (F.obj (singleColor (d 0))).Obj} {z : PinIndex d → EndClass _ a}
    (h : PinClasses d hs ha p a z) :
    ∃ (x : (s.R.obj (singleColor (d 0))).Obj) (v : PinIndex d → EndClass _ x),
      PinClasses d hs ha (s.strandClass p) x v ∧
        ∀ n, MapsClass (s.ι.app _) (v n) (z n) := by
  have := s.sites (singleColor (d 0)) (fun _ => hs)
  obtain ⟨x, e⟩ := (obj_bijective (s.ι.app (singleColor (d 0)))).2 a
  obtain ⟨v, t, -⟩ := pinClasses d hs ha (s.reducedDiagram.split _).ff (s.strandClass p) x
  refine ⟨x, v, t, fun n => ⟨e, ?_⟩⟩
  apply ActsBy.unique (fiberTrivialFib_of_trivialFib (w.1.split _)).ff _ (h n)
  exact ActsBy.naturality s.ι (t n) e (s.keeps p _ ha) ⟨e, rfl⟩

end ReducedSubdiagram

structure TruncationData (F : SplitDiagram (TotalContext C) DG.DGCat) where
  w : AdmissibleInput F
  s : ReducedSubdiagram F
  b : MarkedQuotient s.R

def TruncationDiagram.truncationData (t : TruncationDiagram F) (w : AdmissibleInput F) :
    TruncationData F where
  w := w
  s := t.baseSlot w
  b := (t.baseSlot w).reducedDiagram.markedQuotient

namespace TruncationData

variable (X : TruncationData F)

lemma baseSlot_iso : IsIso ((restrictSites C).map X.s.ι) :=
  iso_apps _ (fun x => X.s.sites x.context x.site)

lemma quotient_iso : IsIso ((bare C).map X.b.π) :=
  iso_apps _ (fun x => X.b.dark ((unmarkedSites C).obj x) rfl)

attribute [local instance] baseSlot_iso quotient_iso

def siteIso : (restrictSites C).obj F ≅ (bare C).obj X.b.P :=
  (asIso ((restrictSites C).map X.s.ι)).symm ≪≫ asIso ((bare C).map X.b.π)

@[reassoc]
lemma commute : (restrictSites C).map X.s.ι ≫ X.siteIso.hom = (bare C).map X.b.π :=
  IsIso.hom_inv_id_assoc _ _

def potentialDiagram : PotentialDiagram F where
  P := X.b.P
  admissible := X.b.admissibleReduction X.s.reducedDiagram.siteGenerated
  siteIso := X.siteIso
  strandPotentials p := X.b.strandPotentials X.s.reducedDiagram.siteGenerated (X.s.strandClass p)
  potentialAction d hs ha price p _ _ h n := by
    obtain ⟨x, v, t, k⟩ := X.s.pinClasses_lift p X.w d hs ha h
    apply X.b.potentialAction _ _ d hs ha n (t n)
    let y := weightedSite d hs price
    have e :
        X.s.ι.app (singleColor (d 0)) ≫ X.siteIso.hom.app y = X.b.π.app (MarkedStrandInsertion.site d) :=
      congrArg (fun f => f.app y) X.commute
    rw [← e]
    exact (k n).comp (.here _ _)

end TruncationData

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open BigradedDG.Curved DG.DGCat
open Functor.OplaxMonoidal

section
variable {A B : DG.DGCat}

def opPotential (U : Potential A) : Potential (opp.obj A) where
  val := U.val
  deg := U.deg
  closed := U.closed
  comm := by
    intro i j x
    change (A.comp j _ i).braided.e (U.val j) x = (A.comp j _ i).braided.e x (U.val i)
    induction x using (A.homComplex j i).cx.toGrading.induction with
    | A _ _ h k => rw [map_add,map_add,LinearMap.add_apply,h,k]
    | H p x hx =>
      rw [Pairing.braided_apply _ hx (U.deg j), Pairing.braided_apply _ (U.deg i) hx,
          koszulSign_comm p]
      exact congrArg _ (U.comm x).symm

lemma opPotential_sends {U : Potential A} {V : Potential B} {f : A ⟶ B}
    (h : PreservesPotential U V f) :
    PreservesPotential (opPotential U) (opPotential V) (opp.map f) := h

lemma opPotential_delta (U : Potential A) (V : Potential B) :
    PreservesPotential (opPotential (U.externalTensor V)) ((opPotential U).externalTensor
        (opPotential V)) (δ opp A B) :=
  fun _ => rfl

lemma opp_mapsClass (f : A ⟶ B) {x : A.Obj} {y : B.Obj} (m : EndClass _ x) (n : EndClass _ y) :
    MapsClass (opp.map f) (x := x) (y := y) m n ↔ MapsClass f m n := by
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

end

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

section
omit [StrandGrammar.FunctorialWiring C]

namespace MarkedContext

variable {x y : MarkedContext C}

def mirrorIndex : MarkedContext C ⥤ MarkedContext C where
  obj x := ⟨s.totalMap.obj x.context, x.marked,
    fun _ h => (portShape_flip s hs ..).trans (mirror_strand_iff.mpr (x.strandSlots h))⟩
  map f := ⟨s.totalMap.map f.context, fun i _ e => f.marked ((slotMap_move s f.context i).symm.trans e)⟩
  map_id _ := arrow_ext (s.totalMap.map_id _)
  map_comp _ _ := arrow_ext (s.totalMap.map_comp ..)

lemma mirrorIndex_slotMap (f : x ⟶ y) (i) : slotMap ((mirrorIndex s hs).map f) i = slotMap f i :=
  slotMap_move s f.context i

lemma mirrorIndex_live (f : x ⟶ y) : live ((mirrorIndex s hs).map f) = live f :=
  Set.ext fun i => exists_congr (fun j => by
    change slotMap ((mirrorIndex s hs).map f) i = some j ↔ slotMap f i = some j
    rw [mirrorIndex_slotMap])

lemma mirrorIndex_trim : StrictOnSlots (mirrorIndex s hs) where
  slots _ := rfl
  slotMaps f i := (mirrorIndex_slotMap s hs f i).trans (congrFun Option.map_id _).symm
  proj {_ _ f} h := ⟨s.strictOnSlots.proj h.1,
    fun i _ e => h.2 ((mirrorIndex_slotMap s hs f i).symm.trans e)⟩

end MarkedContext
open MarkedContext

abbrev mirrorIndex_preservesCuts := (mirrorIndex_trim s hs).preservesSlots.toPreservesCuts

abbrev mirrorMarkedContext := oppositePullback (mirrorIndex_preservesCuts s hs)

variable {x : MarkedContext C} {P : SplitDiagram (MarkedContext C) DG.DGCat}

lemma MarkedStrand.mirrorIndex (m : MarkedStrand x) :
    MarkedStrand ((MarkedContext.mirrorIndex s hs).obj x) :=
  ⟨m.fullyMarked, m.one⟩

lemma MarkedGrading.mirror (h : MarkedGrading P) :
    MarkedGrading ((mirrorMarkedContext s hs).obj P) where
  concentratedCat x m := (h.concentratedCat ((mirrorIndex s hs).obj x) m).opp
  split c m := by
    have := h.split ((mirrorIndex_preservesCuts s hs).cuts c) m
    change IsIso (opp.map (P.split ((mirrorIndex_preservesCuts s hs).cuts c)) ≫ δ _ _ _)
    infer_instance

lemma MarkedReduction.mirror (h : MarkedReduction P) :
    MarkedReduction ((mirrorMarkedContext s hs).obj P) where
  fullyMarked := h.fullyMarked.mirror s hs
  strandSlots {x} d := h.strandSlots (x := (mirrorIndex s hs).obj x)
    (fun i => (portShape_flip s hs ..).trans (mirror_strand_iff.mpr (d i)))

def StrandPotentials.mirror (L : StrandPotentials P) :
    StrandPotentials ((mirrorMarkedContext s hs).obj P) where
  potential _ m := opPotential (L.potential _ (m.mirrorIndex s hs))
  active a m n := opPotential_sends (L.active ((mirrorIndex_preservesCuts s hs).active a) (m.mirrorIndex s hs) (n.mirrorIndex s hs))

lemma StrandPotentials.slotPotential_mirror (L : StrandPotentials P) (d : MarkedReduction P)
    {i : Slot x} (hi : i ∈ x.marked) :
    (L.mirror s hs).slotPotential (d.mirror s hs) x i hi =
      opPotential (L.slotPotential d ((mirrorIndex s hs).obj x) i hi) := by
  obtain ⟨y, z, p, q, c, m, t⟩ := exists_markedCut hi
  have := (d.mirror s hs).fullyMarked.split c m.fullyMarked
  refine sends_inj ((L.mirror s hs).onSlot _ hi c m t) ?_
  have h := L.onSlot d (x := (mirrorIndex s hs).obj x) hi
    ((mirrorIndex_preservesCuts s hs).cuts c) (m.mirrorIndex s hs) ((mirrorIndex_live s hs q).trans t)
  exact (opPotential_sends h).comp (opPotential_delta _ _)

end

namespace StrandPotentials

variable {P Q : SplitDiagram (MarkedContext C) DG.DGCat}

def SendsPotentials (L : StrandPotentials P) (M : StrandPotentials Q) (f : P ⟶ Q) : Prop :=
  ∀ (x : MarkedContext C) (m : MarkedStrand x), PreservesPotential (L.potential x m)
    (M.potential x m) (f.app x)

omit [StrandGrammar.FunctorialWiring C] in
lemma SendsPotentials.slotPotential {L : StrandPotentials P} {M : StrandPotentials Q} {f : P ⟶ Q}
    (h : L.SendsPotentials M f) (d : MarkedReduction P) (e : MarkedReduction Q)
    {x : MarkedContext C} {i : Slot x} (hi : i ∈ x.marked) :
    PreservesPotential (L.slotPotential d x i hi) (M.slotPotential e x i hi) (f.app x) := by
  obtain ⟨y, z, p, q, c, m, t⟩ := exists_markedCut hi
  have := e.fullyMarked.split c m.fullyMarked
  refine sends_cancel (M.onSlot e hi c m t) ?_
  rw [f.split]
  exact (L.onSlot d hi c m t).comp (tensorPotential_map (sendsZero _) (h z m))

end StrandPotentials

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open MarkedContext

structure QuotientSpan (F : SplitDiagram (TotalContext C) DG.DGCat) where
  R : SplitDiagram (TotalContext C) DG.DGCat
  P : SplitDiagram (MarkedContext C) DG.DGCat
  ι : R ⟶ F
  π : (before C).obj R ⟶ P
  siteMap (x : WeightedSites C true) : F.obj x.context ⟶ P.obj ((unmarkedSites C).obj x)
  commute (x : WeightedSites C true) : ι.app x.context ≫ siteMap x = π.app ((unmarkedSites C).obj x)

attribute [reassoc] QuotientSpan.commute

variable {F G H : SplitDiagram (TotalContext C) DG.DGCat}
  {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

abbrev TruncationData.quotientSpan (X : TruncationData F) : QuotientSpan F :=
  ⟨X.s.R, X.b.P, X.s.ι, X.b.π, X.siteIso.hom.app, fun x => congrArg (fun f => f.app x) X.commute⟩

namespace QuotientSpan

abbrev mirror (Y : QuotientSpan G) : QuotientSpan ((mirrorContext s).obj G) where
  R := (mirrorContext s).obj Y.R
  P := (mirrorMarkedContext s hs).obj Y.P
  ι := (mirrorContext s).map Y.ι
  π := (mirrorMarkedContext s hs).map Y.π
  siteMap x := DGCat.opp.map (Y.siteMap ((WeightedSites.mirrorIndex s hs).obj x))
  commute x := congrArg DGCat.opp.map (Y.commute ((WeightedSites.mirrorIndex s hs).obj x))

def LiftsSpan (X : QuotientSpan F) (Y : QuotientSpan G) (f : F ⟶ G) (k : X.P ⟶ Y.P) : Prop :=
  ∃ g : X.R ⟶ Y.R, g ≫ Y.ι = X.ι ≫ f ∧ X.π ≫ k = (before C).map g ≫ Y.π

namespace LiftsSpan

lemma id (X : QuotientSpan F) : X.LiftsSpan X (𝟙 _) (𝟙 _) :=
  ⟨𝟙 _, by rw [id_comp, comp_id], by rw [(before C).map_id, id_comp, comp_id]⟩

variable {X : QuotientSpan F} {Y : QuotientSpan G} {Z : QuotientSpan H}
  {f : F ⟶ G} {k : X.P ⟶ Y.P}

lemma comp (h : X.LiftsSpan Y f k) {f' : G ⟶ H} {k' : Y.P ⟶ Z.P}
    (h' : Y.LiftsSpan Z f' k') :
    X.LiftsSpan Z (f ≫ f') (k ≫ k') := by
  obtain ⟨g, w, t⟩ := h
  obtain ⟨g', w', t'⟩ := h'
  exact ⟨g ≫ g',
    by rw [assoc,w',← assoc,w,assoc],
    by rw [← assoc,t,assoc,t',Functor.map_comp,assoc]⟩

lemma mirror (h : X.LiftsSpan Y f k) :
    (X.mirror s hs).LiftsSpan (Y.mirror s hs)
      ((mirrorContext s).map f) ((mirrorMarkedContext s hs).map k) := by
  obtain ⟨g, w, t⟩ := h
  refine ⟨(mirrorContext s).map g, ?_, ?_⟩
  · exact congrArg (mirrorContext s).map w
  · refine SplitDiagram.Hom.ext (funext fun x => ?_)
    exact congrArg (fun f => DGCat.opp.map (f.app ((mirrorIndex s hs).obj x))) t

lemma unique [Epi X.π] [Mono Y.ι] (h : X.LiftsSpan Y f k)
    {k' : X.P ⟶ Y.P} (h' : X.LiftsSpan Y f k') :
    k = k' := by
  obtain ⟨g, w, t⟩ := h
  obtain ⟨g', w', t'⟩ := h'
  obtain rfl : g = g' := (cancel_mono Y.ι).mp (w.trans w'.symm)
  exact (cancel_epi X.π).mp (t.trans t'.symm)

end LiftsSpan

structure Target (Y : QuotientSpan G) : Prop where
  mono : Mono Y.ι
  fullyMarked : MarkedGrading Y.P
  universal {D : SplitDiagram (TotalContext C) DG.DGCat} (h : ReducedDiagram D) (f : D ⟶ G) :
    ∃ g : D ⟶ Y.R, g ≫ Y.ι = f

end QuotientSpan

namespace TruncationData

variable (X : TruncationData F)

lemma target : X.quotientSpan.Target := ⟨X.s.objectwiseMono.mono, X.b.fullyMarked, X.s.universal⟩

lemma target_mirror : (X.quotientSpan.mirror s hs).Target :=
  ⟨(X.s.objectwiseMono.mirrorExtension s.strictOnSlots.preservesSlots.toPreservesCuts).mono,
      X.b.fullyMarked.mirror s hs, X.s.universal_mirrorExtension s hs⟩

variable {Y : QuotientSpan G}

lemma lifts (t : Y.Target) (f : F ⟶ G) :
    ∃! k, X.quotientSpan.LiftsSpan Y f k := by
  obtain ⟨g, w⟩ := t.universal X.s.reducedDiagram (X.s.ι ≫ f)
  obtain ⟨k, e⟩ := X.b.universal t.fullyMarked ((before C).map g ≫ Y.π)
  have h : X.quotientSpan.LiftsSpan Y f k := ⟨g, w, e⟩
  have : Epi X.quotientSpan.π := ObjectwiseEpi.epi (fun x => (X.b.trivialCover x).epi)
  have := t.mono
  exact ⟨k, h, fun _ h' => h'.unique h⟩

lemma lift_comm {f : F ⟶ G} {k : X.quotientSpan.P ⟶ Y.P} (h : X.quotientSpan.LiftsSpan Y f k)
    (x : WeightedSites C true) :
    X.quotientSpan.siteMap x ≫ k.app ((unmarkedSites C).obj x) = f.app x.context ≫ Y.siteMap x := by
  obtain ⟨g, w, t⟩ := h
  have : IsIso (X.quotientSpan.ι.app x.context) := X.s.sites _ x.site
  have e : g.app x.context ≫ Y.ι.app x.context = X.quotientSpan.ι.app x.context ≫ f.app x.context :=
    congrArg (fun a => a.app x.context) w
  rw [← cancel_epi (X.quotientSpan.ι.app x.context), X.quotientSpan.commute_assoc, ← assoc, ← e,
      assoc, Y.commute]
  exact congrArg (fun a => a.app ((unmarkedSites C).obj x)) t

end TruncationData

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat MarkedContext BigradedDG.Curved

variable {F G : SplitDiagram (TotalContext C) DG.DGCat}
  {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

def QuotientSpan.ClassCompatibility (Y : QuotientSpan G) (x : MarkedContext C)
    {b : (G.obj x.context).Obj} (v : EndClass _ b)
    (V : Potential (Y.P.obj x)) : Prop :=
  ∀ ⦃a : (Y.R.obj x.context).Obj⦄ ⦃r : EndClass _ a⦄,
    MapsClass (Y.ι.app x.context) r v →
    ∀ y, MapsClass (Y.π.app x) r (V.cls y)

lemma QuotientSpan.ClassCompatibility.mirror {Y : QuotientSpan G} {x : MarkedContext C}
    {b : (G.obj ((mirrorIndex s hs).obj x).context).Obj} {v : EndClass _ b}
    {V : Potential (Y.P.obj ((mirrorIndex s hs).obj x))}
    (h : Y.ClassCompatibility ((mirrorIndex s hs).obj x) v V) :
    (Y.mirror s hs).ClassCompatibility x (b := b) v (opPotential V) :=
  fun _ _ t y => (opp_mapsClass _ _ _).mpr (h ((opp_mapsClass _ _ _).mp t) y)

namespace TruncationData

lemma classCompatibility (X : TruncationData F) (p : StrandClass F) {i : I} (c : C i)
    (solo : shape c = strand) :
    X.quotientSpan.ClassCompatibility (markedColor c solo) (p.classAt c solo)
      ((X.potentialDiagram.strandPotentials p).potential _ (markedStrand_context solo)) := by
  intro a r t y
  let := (X.s.reducedDiagram.siteGenerated.strands_unique (strandsOnly_singleton solo)).some
  obtain rfl : a = strandUnitObject X.s.R c solo :=
    Subsingleton.elim (α := (X.s.R.obj (singleColor c)).Obj) ..

  obtain rfl : r = (X.s.strandClass p).classAt c solo :=
    (MapsClass.lift (X.s.strandSlots c solo) t.obj (p.classAt c solo)).unique t (X.s.keeps p c solo)
  exact X.b.strandPotentials_mapsClass X.s.reducedDiagram.siteGenerated _ c solo y

variable (X : TruncationData F)

lemma lift_sends {Y : QuotientSpan G} (l : MarkedGrading Y.P) {f : F ⟶ G}
    {k : X.quotientSpan.P ⟶ Y.P} (lift : X.quotientSpan.LiftsSpan Y f k)
    (p : StrandClass F) {i : I} (c : C i) (sa : shape c = strand)
    {b : (G.obj (singleColor c)).Obj} {v : EndClass _ b}
    (h : MapsClass (f.app _) (p.classAt c sa) v)
    {V : Potential (Y.P.obj (markedColor c sa))}
    (ch : Y.ClassCompatibility (markedColor c sa) v V) :
    PreservesPotential ((X.potentialDiagram.strandPotentials p).potential _ (markedStrand_context sa))
      V (k.app _) := by
  refine sends_of_mapsClass (l.concentratedCat _ (fullyMarked_context sa)) fun a => ?_
  obtain ⟨g, w, t⟩ := lift
  let y := markedColor c sa
  let x := singleColor c
  have wx : g.app x ≫ Y.ι.app x = X.quotientSpan.ι.app x ≫ f.app x :=
    congrArg (fun a => a.app x) w
  have ty : X.quotientSpan.π.app y ≫ k.app y = g.app x ≫ Y.π.app y :=
    congrArg (fun a => a.app y) t
  have be := X.s.keeps p c sa
  have si := MapsClass.here (g.app x) ((X.s.strandClass p).classAt c sa)
  refine (X.classCompatibility p c sa be a).right ?_
  rw [ty]
  exact si.comp (ch (si.right (by rw [wx]; exact be.comp h)) _)

lemma lift_keeps (Y : TruncationData G) {f : F ⟶ G} {k : X.quotientSpan.P ⟶ Y.quotientSpan.P}
    (lift : X.quotientSpan.LiftsSpan Y.quotientSpan f k)
    {p : StrandClass F} {q : StrandClass G} (h : p.Keeps q f) :
    (X.potentialDiagram.strandPotentials p).SendsPotentials (Y.potentialDiagram.strandPotentials q)
      k := by
  intro x m
  obtain ⟨i, c, sa, rfl⟩ := m.context
  exact X.lift_sends Y.target.fullyMarked lift p c sa (h c sa) (Y.classCompatibility q c sa)

lemma lift_respectsMirror (Y : TruncationData G) {f : F ⟶ (mirrorContext s).obj G}
    {k : X.quotientSpan.P ⟶ (Y.quotientSpan.mirror s hs).P}
    (lift : X.quotientSpan.LiftsSpan (Y.quotientSpan.mirror s hs) f k)
    {p : StrandClass F} {q : StrandClass G} (h : p.RespectsMirror q s f) :
    (X.potentialDiagram.strandPotentials p).SendsPotentials
      ((Y.potentialDiagram.strandPotentials q).mirror s hs) k := by
  intro x m
  obtain ⟨i, c, sa, rfl⟩ := m.context
  have sb : shape (s.send i c) = strand :=
    (hs.shape_send c).trans (mirror_strand_iff.mpr sa)
  exact X.lift_sends (Y.target_mirror s hs).fullyMarked lift p c sa (h c sa sb)
    (QuotientSpan.ClassCompatibility.mirror s hs (x := markedColor c sa) (Y.classCompatibility q _ sb))

end TruncationData

end

end OAI.CategoryTheory.StrictBar
