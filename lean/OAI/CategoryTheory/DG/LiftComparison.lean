import OAI.CategoryTheory.DG.ChainSubdivision
import OAI.CategoryTheory.DG.DiagramLifting
import OAI.CategoryTheory.DG.DiagramPresentation
import OAI.CategoryTheory.DG.HomotopyFinality

/-!
We compare strict presentations over a change of index by passing to common refinements.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

namespace MarkedDiagram
variable {J : Type} [SmallCategory J] {s : MarkedSlots J} (A : MarkedDiagram s MarkedDG)

def Products {I : Type} {x : J} {y : I → J} (f : ∀ i, x ⟶ y i) : Prop :=
  ∃ e : (Σ i, s.mark (y i)) ≃ s.mark x,
    ∀ i j,
    let op := (A.map (f i)).op j.val
    op.support = {(e ⟨i, j⟩).val} ∧ MarkedDG.DKEquivalence op.map

def CoherentPoints (x : J) : Prop :=
  ∀ i hi, MarkedDG.CoherentEnd ((A.pointedDiagram x).point i hi)

structure PreservesMarkedProducts (X : J ⥤ SmallSSet) : Prop where
  fan {I : Type} [Finite I] {x : J} {y : I → J} (f : ∀ i, x ⟶ y i) :
    A.Products f → WeakEq (Pi.lift (fun i => X.map (f i)))
  tip (x : J) : A.CoherentPoints x → WeakEq (terminal.from (X.obj x))

structure LiftCriterion : Prop where
  strong : A.Strong
  coherentEnd {x y : J} (f : x ⟶ y) (j) : MarkedDG.CoherentEnd ((A.map f).op j).map
  limit {X : J ⥤ SmallSSet} : A.PreservesMarkedProducts X → ContractibleSections X

end MarkedDiagram

/-- Principle over a marked diagram, lifting over a sparse presentation. -/
def MarkedLiftContractibility : Prop :=
  ∀ ⦃J : Type⦄ [SmallCategory J] {s : MarkedSlots J} (A : MarkedDiagram s MarkedDG),
    A.LiftCriterion →
    DiagramConnected (StrictLifts ((s.preservesSlots_send (SimplexChain.last J)).pullObj
          A.splitDiagram))

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

namespace LiftComparison
universe u v t w
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type t} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
  {J T : Type} [SmallCategory J] [SmallCategory T] {s : MarkedSlots J}
  {F : D ⥤ C} [F.Braided] {A : MarkedDiagram s C}
  {p : T ⥤ J} {B B' : MarkedDiagram (s.pull p) D}

abbrev pullDiagram (A : MarkedDiagram s C) (p : T ⥤ J) :=
  (s.preservesSlots_send p).pullObj A.splitDiagram

def diagramMap (m : A.pull p ⟶ B.post F) :
    pullDiagram A p ⟶ B.splitDiagram.postObj F :=
  eqToHom (A.splitDiagram_pull p).symm ≫ m.splitDiagram ≫ eqToHom (B.splitDiagram_post F)

lemma underlyingMap_app (m : A.pull p ⟶ B.post F) (x) :
    (diagramMap m).app x = m.splitDiagram.app x := by
  rw [diagramMap, SplitDiagram.comp_app, SplitDiagram.comp_app,
    MarkedDiagram.splitDiagram_app_eqToHom, MarkedDiagram.splitDiagram_app_eqToHom]
  exact (id_comp _).trans (comp_id _)

instance iso_diagramMap (m : A.pull p ⟶ B.post F) [IsIso m] :
    IsIso (diagramMap m) := by
  have : IsIso m.splitDiagram := inferInstanceAs (IsIso ((MarkedDiagram.realize C _).map m))
  unfold diagramMap; infer_instance

lemma underlyingMap_comp (m : A.pull p ⟶ B.post F) (f : B ⟶ B') :
    diagramMap (m ≫ (MarkedDiagram.postFunctor F _).map f) =
      diagramMap m ≫ (SplitDiagram.post _ F).map f.splitDiagram := by
  refine SplitDiagram.Hom.ext <| funext fun x => ?_
  rw [underlyingMap_app, SplitDiagram.comp_app, underlyingMap_app, SplitDiagram.post_map_app]
  have eq := (MarkedDiagram.realize C _).map_comp m ((MarkedDiagram.postFunctor F _).map f)
  exact (congrArg (fun g => g.app x) eq).trans
    (congrArg (m.splitDiagram.app x ≫ ·) (MarkedDiagram.splitDiagram_map_post F f x))

lemma underlyingMap_exists (b : pullDiagram A p ⟶ B.splitDiagram.postObj F) (i : IsIso b) :
    ∃ m : A.pull p ⟶ B.post F, IsIso m ∧ diagramMap m = b := by
  let k := eqToIso (A.splitDiagram_pull p) ≪≫ asIso b ≪≫ (eqToIso (B.splitDiagram_post F)).symm
  let l : A.pull p ≅ B.post F :=
    (MarkedDiagram.fullyFaithful C _).preimageIso k
  have w : l.hom.splitDiagram = k.hom := (MarkedDiagram.fullyFaithful C _).map_preimage _
  exact ⟨l.hom, inferInstance, by rw [diagramMap, w]; simp [k]⟩

variable {S : Type} [SmallCategory S]

def pullMap (m : A.pull p ⟶ B.post F) (q : S ⥤ T) :
    A.pull (q ⋙ p) ⟶ (B.pull q).post F :=
  (MarkedDiagram.pullFunctor q).map m

lemma iso_pullMap (m : A.pull p ⟶ B.post F) (h : IsIso m) (q : S ⥤ T) :
    IsIso (pullMap m q) := inferInstanceAs (IsIso ((MarkedDiagram.pullFunctor q).map m))

lemma underlyingMap_pull (m : A.pull p ⟶ B.post F) (q : S ⥤ T) :
    diagramMap (pullMap m q) ≫
      (SplitDiagram.post _ F).map (eqToHom (B.splitDiagram_pull q)) =
    (((s.pull p).preservesSlots_send q).pull C).map (diagramMap m) := by
  refine SplitDiagram.Hom.ext <| funext fun x => ?_
  rw [SplitDiagram.comp_app, SplitDiagram.post_map_app, MarkedDiagram.splitDiagram_app_eqToHom,
      underlyingMap_app]
  exact (congrArg (_ ≫ ·) (F.map_id _)).trans
    ((comp_id _).trans (underlyingMap_app m (((s.pull p).send q).obj x)).symm)

end LiftComparison

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace LiftComparison
open DKPresentation

variable {J T : Type} [SmallCategory J] [SmallCategory T] {s : MarkedSlots J}
  {A : MarkedDiagram s MarkedDG} {p : T ⥤ J}
  {B B' : MarkedDiagram (s.pull p) DKPresentation}

def toPresentation (m : A.pull p ⟶ B.post markedFunctor) (_ : IsIso m) :
    DiagramPresentation (pullDiagram A p) :=
  decode (diagramMap m) (iso_diagramMap m)

def toPresentationMap {m : A.pull p ⟶ B.post markedFunctor} {n : A.pull p ⟶ B'.post markedFunctor}
    (h : IsIso m) (k : IsIso n) (f : B ⟶ B')
    (w : m ≫ (MarkedDiagram.postFunctor markedFunctor _).map f = n) :
    toPresentation m h ⟶ toPresentation n k :=
  decodeMap _ _ f.splitDiagram (by rw [← underlyingMap_comp, w])

private lemma decode_eq [HasProjections J]
    {X : SplitDiagram J MarkedDG} {P P' : SplitDiagram J DKPresentation} (e : P = P')
    {b : X ⟶ P.postObj markedFunctor} {b' : X ⟶ P'.postObj markedFunctor}
    {h : IsIso b} {h' : IsIso b'}
    (w : b ≫ (SplitDiagram.post J markedFunctor).map (eqToHom e) = b') :
    decode b h = decode b' h' := by
  subst P'
  erw [eqToHom_refl, CategoryTheory.Functor.map_id, comp_id] at w
  subst b'
  rfl

variable {S : Type} [SmallCategory S]

abbrev Presentations (A : MarkedDiagram s MarkedDG) (p : T ⥤ J) :=
  DiagramPresentation (pullDiagram A p)

def along (q : S ⥤ T) : Presentations A p ⥤ Presentations A (q ⋙ p) :=
  DiagramPresentation.pull ((s.pull p).preservesSlots_send q).toPreservesCuts _

lemma toPresentation_pull (m : A.pull p ⟶ B.post markedFunctor) (h : IsIso m) (q : S ⥤ T) :
    (along q).obj (toPresentation m h) = toPresentation (pullMap m q) (iso_pullMap m h q) :=
  (pull_decode ((s.pull p).preservesSlots_send q).toPreservesCuts (diagramMap m)
      (iso_diagramMap m)).trans
    (decode_eq (B.splitDiagram_pull q) (underlyingMap_pull m q)).symm

lemma strong_pullDiagram (a : A.Strong) : (pullDiagram A p).Strong :=
  SplitDiagram.Strong.pull (Y := A.splitDiagram) (fun _ _ _ _ _ c => a.splitDiagram_split c) _

lemma toPresentation_exists (x : Presentations A p) (a : A.Strong) (c : x.base.Strong) :
    ∃ (B : MarkedDiagram (s.pull p) DKPresentation) (m : A.pull p ⟶ B.post markedFunctor)
      (h : IsIso m), B.Strong ∧ toPresentation m h = x := by
  obtain ⟨P, b, i, e⟩ : ∃ (P : SplitDiagram (SlotSubset (s.pull p)) DKPresentation)
      (b : pullDiagram A p ⟶ P.postObj markedFunctor) (i : IsIso b), decode b i = x :=
    ⟨_, decode_encode x⟩
  subst x
  have r : P.Strong := fun _ _ _ _ _ d => split_iso b i d (strong_pullDiagram a d) (c d)
  obtain ⟨B, e, k⟩ : ∃ B : MarkedDiagram (s.pull p) DKPresentation, B.splitDiagram = P ∧ B.Strong :=
    ⟨_, P.splitDiagram_markedDiagram, P.strong_markedDiagram (fun d => r d)⟩
  subst P
  obtain ⟨m, h, e⟩ := underlyingMap_exists b i
  subst b
  exact ⟨B, m, h, k, rfl⟩

lemma toPresentation_reaches (n : A.pull p ⟶ B.post markedFunctor) (i : IsIso n) (q : S ⥤ T)
    {D : MarkedDiagram (s.pull (q ⋙ p)) DKPresentation}
    (m : A.pull (q ⋙ p) ⟶ D.post markedFunctor) (h : IsIso m)
    (f : D ⟶ B.pull q)
    (w : m ≫ (MarkedDiagram.postFunctor markedFunctor _).map f = pullMap n q) :
    Nonempty (toPresentation m h ⟶ (along q).obj (toPresentation n i)) := by
  rw [toPresentation_pull]
  exact ⟨toPresentationMap h _ f w⟩

lemma liftComparison_toPresentation {P : DiagramLifting markedFunctor A} (i : IsIso P.displayMap)
    {m : A.pull p ⟶ B.post markedFunctor} (h : IsIso m) (c : P.DiagramLift m) :
    Nonempty (toPresentation m h ⟶ (along c.lift).obj (toPresentation P.displayMap i)) :=
  toPresentation_reaches _ i c.lift (D := B) m h c.toLift c.join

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

open SimplexChain

variable {p : T ⥤ J} {b : E ⥤ J}

def DescentAt (A : MarkedDiagram s MarkedDG) (b : E ⥤ J) : Prop :=
  ∀ ⦃S : Type⦄ [SmallCategory S] (g : S ⥤ E), AsphericCover g →
    ZigzagEquivalence (along (A := A) (p := b) (last S ⋙ g))

def SameComponent {p q : T ⥤ J} (x : Presentations A p) (y : Presentations A q) : Prop :=
  ∃ h : q = p, Zigzag x (h ▸ y)

lemma SameComponent.pull {q : T ⥤ J} {x : Presentations A p} {y : Presentations A q}
    (c : SameComponent x y) (f : S ⥤ T) :
    SameComponent ((along f).obj x) ((along f).obj y) := by
  obtain ⟨rfl, z⟩ := c
  exact ⟨rfl, zigzag_obj_of_zigzag (along f) z⟩

variable {x : Presentations A p} {y : Presentations A b}

def pullSameComponent (y : Presentations A b) (x : Presentations A p) (f : S ⥤ E) (g : S ⥤ T) :
    Prop :=
  SameComponent ((along f).obj y) ((along g).obj x)

private lemma pull_comp [HasProjections J] [HasProjections S] [HasProjections T]
    {g : S ⥤ T} {f : T ⥤ J} (hg : PreservesCuts g) (hf : PreservesCuts f)
    {P : SplitDiagram J MarkedDG} (x : DiagramPresentation P) :
    x.pullObj (hg.comp hf) = (x.pullObj hf).pullObj hg :=
  rfl

lemma along_comp (g : S ⥤ T) (k : E ⥤ S) (x : Presentations A p) :
    (along (k ⋙ g)).obj x = (along k).obj ((along g).obj x) :=
  pull_comp ((s.pull (g ⋙ p)).preservesSlots_send k).toPreservesCuts
    ((s.pull p).preservesSlots_send g).toPreservesCuts x

lemma pullSameComponent.pull {f : S ⥤ E} {g : S ⥤ T}
    (r : pullSameComponent y x f g) {U : Type} [SmallCategory U] (k : U ⥤ S) :
    pullSameComponent y x (k ⋙ f) (k ⋙ g) := by
  unfold pullSameComponent
  rw [along_comp, along_comp]
  exact SameComponent.pull r k

def Compares (y : Presentations A b) (x : Presentations A p) (L : CoverPullback p b) : Prop :=
  pullSameComponent y x (last L.X ⋙ L.p) (last L.X ⋙ L.w)

private lemma link {L M : CoverPullback p b} {D : Type} [SmallCategory D]
    (t : L.X ⥤ M.X)
    {f : L.X ⥤ D} {g : M.X ⥤ D} (e : t ⋙ g = f) :
    liftMap t ⋙ (last M.X ⋙ g) = last L.X ⋙ f := by
  subst f
  exact congrArg (· ⋙ g) (liftMap_last t)

lemma Compares.back {L M : CoverPullback p b} (w : Compares y x M) (f : L ⟶ M) :
    Compares y x L := by
  have h := w.pull (liftMap f.t)
  rw [link f.t f.tp, link f.t f.tw] at h
  exact h

variable (d : DescentAt A b)

lemma DescentAt.exists_compares (d : DescentAt A b) (x : Presentations A p)
    (L : CoverPullback p b) :
    ∃ y, Compares y x L := by
  have e : (last L.X ⋙ L.w) ⋙ p = (last L.X ⋙ L.p) ⋙ b :=
    congrArg (last L.X ⋙ ·) L.eqn
  obtain ⟨y, h⟩ := (d _ L.covers).surj (e ▸ (along (last L.X ⋙ L.w)).obj x)
  exact ⟨y, e, h⟩

lemma Compares.move (d : DescentAt A b) {L : CoverPullback p b}
    (w : Compares y x L) (z : Presentations A b) : Compares z x L ↔ Zigzag z y := by
  obtain ⟨e, t⟩ := w
  refine ⟨fun ⟨_, h⟩ => (d _ L.covers).obj_iff.mp (h.trans t.symm),
    fun h => ⟨e, ((d _ L.covers).obj_iff.mpr h).trans t⟩⟩

def CommonRefinement (y : Presentations A b) (x : Presentations A p) :=
  ∃ L, Compares y x L

lemma CommonRefinement.of {f : S ⥤ E} (c : AsphericCover f) (g : S ⥤ T)
    (r : pullSameComponent y x f g) :
    CommonRefinement y x :=
  ⟨⟨S, f, g, c, r.choose⟩, r.pull (last S)⟩

variable [IsConnected (CoverPullback p b)]
include d

lemma CommonRefinement.compares (h : CommonRefinement y x) (L : CoverPullback p b) :
    Compares y x L := by
  obtain ⟨M, h⟩ := h
  refine (constant_of_preserves_morphisms (Compares y x) ?_ M L) ▸ h
  intro N Q f
  obtain ⟨z, w⟩ := d.exists_compares x Q
  exact propext <| ((w.back f).move d y).trans (w.move d y).symm

lemma CommonRefinement.zigzag {z : Presentations A b} (a : CommonRefinement y x)
    (c : CommonRefinement z x) :
    Zigzag y z := by
  obtain ⟨L, w⟩ := c
  exact (w.move d _).mp (a.compares d L)

theorem has_presentations (x : Presentations A p) :
    Nonempty (Presentations A b) :=
  ⟨(d.exists_compares x (Classical.arbitrary (CoverPullback p b))).choose⟩

omit d

def AdmitsStrongLift (x : Presentations A p) : Prop :=
  ∃ (S : Type) (_ : SmallCategory S) (f : S ⥤ T) (y : Presentations A (f ⋙ p)),
    AsphericCover f ∧ Zigzag ((along f).obj x) y ∧ y.base.Strong

lemma admitsStrongLift_of {w : Presentations A p} (z : Zigzag x w) (h : AdmitsStrongLift w) :
    AdmitsStrongLift x := by
  obtain ⟨S, _, f, y, c, a, i⟩ := h
  exact ⟨S, _, f, y, c, (zigzag_obj_of_zigzag (along f) z).trans a, i⟩

structure EffectiveDescent (A : MarkedDiagram s MarkedDG) (b : E ⥤ J) : Prop where
  descent : DescentAt A b
  admitsStrongLift (y : Presentations A b) : AdmitsStrongLift y
  unique (X : J ⥤ SmallSSet) : ContractibleSections X → ContractibleSections (b ⋙ X)

end LiftComparison

end

end OAI.CategoryTheory.DG
