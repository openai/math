import OAI.CategoryTheory.DG.RelativeResolution
import OAI.Geometry.ExoticSphere.JetRealization.DiskDiagram

/-!
We formulate gap and coverage tests for marked comparisons after forgetting labels.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
open OAI.CategoryTheory.DG.UnmarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

section

variable {I J : Type} {D : Morita.IndexedCategory I} {E : Morita.IndexedCategory J} {i i' j j' : I}

private def conjugate (u : Morita.CohomologyIso D i i') (v : Morita.CohomologyIso D j j') :
    Morita.CohomologyMap (D.homComplex i j) (D.homComplex i' j') :=
  (Morita.CohomologyMap.atLeft (D.compPair i' j j') v.degree).comp (Morita.CohomologyMap.atRight
      (D.compPair i' i j) u.inv_degree)

private lemma conjugate_apply (u : Morita.CohomologyIso D i i') (v : Morita.CohomologyIso D j j')
    (x : D.cohomHom i j) :
    conjugate u v x = v.val ⋄ x ⋄ u.inv := rfl

private lemma conjugate_leftInverse (u : Morita.CohomologyIso D i i')
    (v : Morita.CohomologyIso D j j') :
    Function.LeftInverse (conjugate u.symm v.symm) (conjugate u v) := by
  intro x
  change v.inv ⋄ (v.val ⋄ x ⋄ u.inv) ⋄ u.val = _
  rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, u.inverse_laws.2, Morita.cohomComp_id,
      ← Morita.cohomComp_assoc, v.inverse_laws.2, Morita.id_cohomComp]

private lemma conjugate_bij (u : Morita.CohomologyIso D i i') (v : Morita.CohomologyIso D j j') :
    Bijective (conjugate u v) :=
  ⟨(conjugate_leftInverse u v).injective,
    Function.RightInverse.surjective (conjugate_leftInverse u.symm v.symm)⟩

end

variable {X Y Z : MarkedDG} {f : X ⟶ Y} {g : Y ⟶ Z}
variable {n : ℤ}

/-- Gap at one hom. -/
abbrev GapAt (n : ℤ) (f : X ⟶ Y) (i j : X.Obj) :=
  Morita.ConeBound n (f.map (i := i) (j := j))

lemma gapAt_comp {i j : X.Obj} (hf : GapAt n f i j) (hg : GapAt n g (f.obj i) (f.obj j)) :
    GapAt n (f ≫ g) i j :=
  Morita.ConeBound.post hf hg (fun x => (comp_map f g x).symm)

lemma gapAt_via {h : X ⟶ Y} {p} (e : Comparison f h p) {i j} (hf : GapAt n f i j) :
    GapAt n h i j := by
  obtain ⟨u, hu⟩ := e.representsIso i
  obtain ⟨v, hv⟩ := e.representsIso j
  apply Morita.ConeBound.post hf (Morita.ConeBound.of_bij (conjugate_bij u v))
  intro x
  have a := e.natural (ArrowMonoid.represents_tag x)
  rw [←hu, ←hv, ArrowUnit.val_ofIso, ArrowUnit.val_ofIso, Hom.monoidMap_tag, Hom.monoidMap_tag,
    ← ArrowMonoid.tag_mul, ← ArrowMonoid.tag_mul] at a
  rw [conjugate_apply, ← Morita.cohomComp_assoc, ← ArrowMonoid.tag_inj a, Morita.cohomComp_assoc,
      u.inverse_laws.1, Morita.cohomComp_id]

-- Up to isomorphism at the source.
private def imageIso (f : X ⟶ Y) {i j : X.Obj} (p : Morita.CohomologyIso X.dg i j) :
    Morita.CohomologyIso Y.dg (f.obj i) (f.obj j) where
  val := f.map p.val
  inv := f.map p.inv
  degree := f.map.map_degree p.degree
  inv_degree := f.map.map_degree p.inv_degree
  inverse_laws :=
    ⟨by rw [← f.map_mul,p.inverse_laws.1,f.map_one],
     by rw [← f.map_mul,p.inverse_laws.2,f.map_one]⟩

/-- Essentially surjective. -/
def EssentiallySurjective (f : X ⟶ Y) :=
  ∀ j, ∃ i, Y.dg.bundled.Isomorphic (f.obj i) j

namespace EssentiallySurjective

lemma comp (hf : EssentiallySurjective f) (hg : EssentiallySurjective g) :
    EssentiallySurjective (f ≫ g) := by
  intro k
  obtain ⟨j, ⟨v⟩⟩ := hg k
  obtain ⟨i, ⟨u⟩⟩ := hf j
  exact ⟨i, ⟨(imageIso g u).trans v⟩⟩

lemma via {h : X ⟶ Y} {p} (e : Comparison f h p) (hf : EssentiallySurjective f) :
    EssentiallySurjective h := by
  intro j
  obtain ⟨i, ⟨u⟩⟩ := hf j
  exact ⟨i, ⟨(e.representsIso i).iso.symm.trans u⟩⟩

lemma dk (hf : DKEquivalence f) : EssentiallySurjective f := by
  intro j
  obtain ⟨i, _, p⟩ := hf.cover j
  exact ⟨i, ⟨p.iso.symm⟩⟩

end EssentiallySurjective

private lemma dk_id_comp (u : X ⟶ Y) (v : Y ⟶ X)
    (e : U.map u ≫ U.map v = 𝟙 _) : DKEquivalence (u ≫ v) := by
  obtain ⟨_, h⟩ := (UnmarkedDG.eq_iff (a := u ≫ v) (b := 𝟙 _)).mp e
  exact h.symm.dk (dk_of_iso _)

lemma reflects_dk (hf : IsIso (U.map f)) : DKEquivalence f := by
  obtain ⟨g, e⟩ := U.map_surjective (inv (U.map f))
  have h := dk_id_comp f g (by rw [e, IsIso.hom_inv_id])
  have k := dk_id_comp g f (by rw [e, IsIso.inv_hom_id])
  refine ⟨fun i j => ?_, fun a => ?_⟩
  · have l := h.qff i j
    have r := k.qff (f.obj i) (f.obj j)
    rw [funext (comp_map f g)] at l
    rw [funext (comp_map g f)] at r
    exact (Function.Bijective.of_comp_iff'
      ⟨fun _ _ e => r.injective (congrArg _ e), fun z =>
        let ⟨x, hx⟩ := l.surjective z; ⟨f.map x, hx⟩⟩ _).mp l
  · obtain ⟨b, p, q⟩ := k.cover a
    exact ⟨g.obj b, p, q⟩

def GapConditionAt (n : ℤ) (h : U.obj X ⟶ U.obj Y) (i j : X.Obj) : Prop :=
  ∀ a : X ⟶ Y, U.map a = h → GapAt n a i j

lemma gapConditionAt_iff : ∀ i j, GapConditionAt n (U.map f) i j ↔ GapAt n f i j := by
  intro i j
  refine ⟨fun h => h f rfl, fun h a e => ?_⟩
  obtain ⟨_, v⟩ := UnmarkedDG.eq_iff.mp e.symm
  exact gapAt_via v h

lemma GapConditionAt.comp {h : U.obj X ⟶ U.obj Y} {k : U.obj Y ⟶ U.obj Z}
    {i j : X.Obj} (c : GapConditionAt n h i j) (d : ∀ x y, GapConditionAt n k x y) :
    GapConditionAt n (h ≫ k) i j := by
  obtain ⟨a, rfl⟩ := U.map_surjective h
  obtain ⟨b, rfl⟩ := U.map_surjective k
  rw [← U.map_comp, gapConditionAt_iff]
  exact gapAt_comp (c _ rfl) (d _ _ _ rfl)

structure GapCondition (h : U.obj X ⟶ U.obj Y) : Prop where
  essentiallySurjective (a : X ⟶ Y) : U.map a = h → EssentiallySurjective a
  gap (i j : X.Obj) : GapConditionAt 2 h i j

namespace GapCondition

lemma of (r : EssentiallySurjective f) (w : ∀ i j, GapAt 2 f i j) : GapCondition (U.map f) where
  essentiallySurjective a e := by
    obtain ⟨_, v⟩ := UnmarkedDG.eq_iff.mp e.symm
    exact EssentiallySurjective.via v r
  gap i j := (gapConditionAt_iff i j).mpr (w i j)

lemma comp {f : U.obj X ⟶ U.obj Y} {g : U.obj Y ⟶ U.obj Z}
    (hf : GapCondition f) (hg : GapCondition g) : GapCondition (f ≫ g) := by
  obtain ⟨a, rfl⟩ := U.map_surjective f
  obtain ⟨b, rfl⟩ := U.map_surjective g
  rw [← U.map_comp]
  exact of ((hf.essentiallySurjective _ rfl).comp (hg.essentiallySurjective _ rfl))
    fun i j => gapAt_comp (hf.gap i j _ rfl) (hg.gap _ _ _ rfl)

end GapCondition

lemma gapCondition_iso (f : U.obj X ⟶ U.obj Y) [w : IsIso f] : GapCondition f where
  essentiallySurjective _ e := EssentiallySurjective.dk (reflects_dk (e.symm ▸ w))
  gap _ _ _ e := Morita.ConeBound.of_bij ((reflects_dk (e.symm ▸ w)).qff ..)

lemma gapConditionAt_iso (n : ℤ) (f : U.obj X ⟶ U.obj Y) [w : IsIso f] (i j) :
    GapConditionAt n f i j :=
  fun _ e => Morita.ConeBound.of_bij ((reflects_dk (e.symm ▸ w)).qff ..)

section
variable {A B : DGCat}

lemma gapAt_strict (f : A ⟶ B) (i j : A.Obj) :
    GapAt n (strict f) i j ↔ Morita.ConeBound n (Morita.CohomologyMap.ofMap (f.map i j)) := by
  rw [GapAt]
  erw [show ((strict f).map (i := i) (j := j)) = Morita.CohomologyMap.ofMap (f.map i j) from
    DFunLike.ext _ _ (strict_map _)]

lemma gapCondition_strict (f : A ⟶ B) :
    GapCondition (forgetMarks.map f) ↔ DGCat.EssSurjH₀ f ∧ ∀ i j, Morita.ConeBound 2
      (Morita.CohomologyMap.ofMap (f.map i j)) :=
  ⟨fun h => ⟨h.essentiallySurjective (strict f) rfl, fun i j =>
      (gapAt_strict ..).mp (h.gap i j (strict f) rfl)⟩,
    fun h => GapCondition.of (f := strict f) h.1 fun i j =>
      (gapAt_strict ..).mpr (h.2 i j)⟩

end

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {A B C : SplitDiagram J DGCat}

def forgetLabelsAt (x : J) : Ho (SplitDiagram J DGCat) ⥤ UnmarkedDG :=
  Ho.ext
    ({ obj A := A.obj x, map f := f.app x : SplitDiagram J DGCat ⥤ DGCat } ⋙ forgetMarks)
    (fun _ _ _ w => strict_iso (w x))

abbrev ForgetAt (x : J) (f : DerivedHom A B) :
    U.obj (A.obj x).marked ⟶ U.obj (B.obj x).marked := (forgetLabelsAt x).map f

lemma forgetAt_ho (x : J) (f : A ⟶ B) :
    ForgetAt x (ho f) = forgetMarks.map (f.app x) :=
  Ho.ext_map_ho ..

lemma forgetAt_comp (x : J) (f : DerivedHom A B) (g : DerivedHom B C) :
    ForgetAt x (f ≫ g) = ForgetAt x f ≫ ForgetAt x g :=
  (forgetLabelsAt x).map_comp f g

/-- Essential surjectivity, `Morita.ConeBound` 2, and at v `Morita.ConeBound` 3. -/
structure AdmissibleDegree (x : J) (v : (A.obj x).Obj) (f : DerivedHom A B) : Prop where
  gapCondition : GapCondition (ForgetAt x f)
  high : GapConditionAt 3 (ForgetAt x f) v v

lemma AdmissibleDegree.post {x : J} {v : (A.obj x).Obj} {f : DerivedHom A B}
    (h : AdmissibleDegree x v f)
    (g : DerivedHom B C) [IsIso g] : AdmissibleDegree x v (f ≫ g) := by
  have : IsIso (ForgetAt x g) := inferInstanceAs (IsIso ((forgetLabelsAt x).map g))
  constructor
  · rw [forgetAt_comp]
    exact h.gapCondition.comp (gapCondition_iso _)
  · rw [forgetAt_comp]
    exact h.high.comp (gapConditionAt_iso _ _)

lemma admissibleDegree_ho (x : J) (v : (A.obj x).Obj) (f : A ⟶ B) :
    AdmissibleDegree x v (ho f) ↔ DGCat.EssSurjH₀ (f.app x) ∧
      (∀ i j, Morita.ConeBound 2 (Morita.CohomologyMap.ofMap ((f.app x).map i j))) ∧
      Morita.ConeBound 3 (Morita.CohomologyMap.ofMap ((f.app x).map v v)) := by
  rw [← and_assoc, ← gapCondition_strict, ← gapAt_strict, ← gapConditionAt_iff, ← forgetAt_ho,
    ← show ForgetAt x (ho f) = U.map (strict (f.app x)) from forgetAt_ho ..]
  exact ⟨fun h => ⟨h.gapCondition, h.high⟩, fun h => ⟨h.1, h.2⟩⟩

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
open OAI.CategoryTheory.DG.UnmarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded

variable {J : Type} [SmallCategory J] [HasProjections J]

structure DiskComparison (X : SplitDiagram J DGCat) where
  weakSegal : Truncation.LowerSupported X
  segal : X.Segal
  diskComparison : Truncation.zeroCohomologyDiagram.obj X ⟶ (JetRealization.diskMatrixLabels J).scalarDiagram
  weakEquivalence : WeakEq diskComparison

/-- Marking. Conditions on labels only. The marking on the blank word is canonical. -/
structure LabelLifts (P : JetRealization.DiskOperations J) {X : SplitDiagram J DGCat}
    (c : DiskComparison X) where
  label : JetRealization.PhasedWord → (X.obj P.one).Obj
  vacuum : label AnnularWords.Word.nil = P.blankObj X
  single (x) : (c.diskComparison.app P.one).obj (label x) = P.single x
  pairLabel : JetRealization.PhasedWord → JetRealization.PhasedWord → (X.obj P.two).Obj
  pair (x y) : (X.split P.cut).obj (pairLabel x y) = (label x, label y)
  double (x y) : (c.diskComparison.app P.two).obj (pairLabel x y) = P.double x y

variable {P : JetRealization.DiskOperations J}

structure MarkedDiagram (P : JetRealization.DiskOperations J) where
  X : SplitDiagram J DGCat
  data : DiskComparison X
  labelLifts : LabelLifts P data

variable {A B C : MarkedDiagram P}

structure Aligns (A B : MarkedDiagram P) (f : A.X ⟶ B.X) : Prop where
  diskComparison : Truncation.zeroCohomologyDiagram.map f ≫ B.data.diskComparison = A.data.diskComparison
  single (x) : (f.app P.one).obj (A.labelLifts.label x) = B.labelLifts.label x
  double (x y) : (f.app P.two).obj (A.labelLifts.pairLabel x y) = B.labelLifts.pairLabel x y

inductive Zigzag {P : JetRealization.DiskOperations J} :
    MarkedDiagram P → MarkedDiagram P → Type 1 where
  | fwd {A B : MarkedDiagram P} (f : A.X ⟶ B.X) (h : Aligns A B f)
      (g : ∀ i j, Morita.ConeBound 2 (Morita.CohomologyMap.ofMap ((f.app P.one).map i j))) : Zigzag A B
  | rev {A B : MarkedDiagram P} (f : B.X ⟶ A.X) (h : Aligns B A f)
      (w : WeakEq f) : Zigzag A B
  | comp {A B C : MarkedDiagram P} : Zigzag A B → Zigzag B C → Zigzag A C

def Zigzag.map : {A B : MarkedDiagram P} → Zigzag A B → DerivedHom A.X B.X
  | _, _, .fwd f _ _ => ho f
  | _, _, .rev _ _ w => w.isoHo.inv
  | _, _, .comp a b => a.map ≫ b.map

def Zigzag.fwdWeakEquivalence (f : A.X ⟶ B.X) (h : Aligns A B f) (w : WeakEq f) : Zigzag A B :=
  .fwd f h fun i j =>
    (gapAt_strict ..).mp <| Morita.ConeBound.of_bij (((MarkedDG.dk_strict _).mpr (w P.one)).qff i j)

open Skein.EnhancedSewing

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularWords.AnnularModel R b}
variable {X : SplitDiagram J DGCat} {r : P.DiskDiagram D X}

/-- Sector and augmentation test on the actual disk frame. -/
structure SegalComparison (r : P.DiskDiagram D X) : Prop where
  weakSegal : Truncation.LowerSupported X
  weakEquivalence : WeakEq (r.scalarRealization.zeroComparison r.segal)

def SegalComparison.actual (e : SegalComparison r) : MarkedDiagram P where
  X := X
  data := ⟨e.weakSegal, r.segal, r.scalarRealization.zeroComparison _, e.weakEquivalence⟩
  labelLifts := {
    label := r.marks.atWord
    vacuum := r.marks.at_empty
    single := r.preservesLabels.single
    pairLabel := r.marks.side
    pair := r.marks.pair
    double := r.preservesLabels.double }

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

/-! The canonical map from the scalar `SplitDiagram` on a panel travels down the track. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded
variable {J : Type} [SmallCategory J] [HasProjections J] {P : JetRealization.DiskOperations J}
variable {A B : MarkedDiagram P}

variable {X Y T : SplitDiagram J DGCat}

/-- The map from a representative of the zero-degree truncation. -/
def comparisonArrow (h : Truncation.LowerSupported X) {c : Truncation.zeroCohomologyDiagram.obj X ⟶
      T} (e : WeakEq c) :
    DerivedHom T X :=
  e.isoHo.inv ≫ Truncation.ZeroCohomologyDiagram.comparison h

@[reassoc]
lemma comparisonArrow_spec (h : Truncation.LowerSupported X)
    {c : Truncation.zeroCohomologyDiagram.obj X ⟶ T} (e : WeakEq c) :
    ho c ≫ comparisonArrow h e = Truncation.ZeroCohomologyDiagram.comparison h :=
  e.isoHo.hom_inv_id_assoc _

lemma comparisonArrow_seed (h : Truncation.LowerSupported X)
    {c : Truncation.zeroCohomologyDiagram.obj X ⟶ T} (e : WeakEq c)
    (k : Truncation.StrictlySupported X) {f : T ⟶ X} (s : c ≫ f =
        Truncation.ZeroCohomologyDiagram.inclusion k) :
    comparisonArrow h e = ho f := by
  have := e.isIso
  rw [← cancel_epi (ho c), comparisonArrow_spec, Truncation.ZeroCohomologyDiagram.comparison_agrees
      h k, ← ho_comp, s]

lemma comparisonArrow_next (h : Truncation.LowerSupported X)
    {c : Truncation.zeroCohomologyDiagram.obj X ⟶ T} (e : WeakEq c)
    (k : Truncation.LowerSupported Y) {d : Truncation.zeroCohomologyDiagram.obj Y ⟶ T}
      (z : WeakEq d)
    {f : X ⟶ Y} (s : Truncation.zeroCohomologyDiagram.map f ≫ d = c) :
    comparisonArrow h e ≫ ho f = comparisonArrow k z := by
  have := e.isIso
  rw [← cancel_epi (ho c), comparisonArrow_spec_assoc,
      Truncation.ZeroCohomologyDiagram.comparison_natural f h k]
  rw [← s, ho_comp, assoc, comparisonArrow_spec]

lemma comparisonArrow_pull {K : Type} [SmallCategory K] [HasProjections K]
    {F : K ⥤ J} (s : PreservesCuts F)
    (h : Truncation.LowerSupported X) {c : Truncation.zeroCohomologyDiagram.obj X ⟶ T}
      (e : WeakEq c)
    {U : SplitDiagram K DGCat} (g : s.pullObj T ⟶ U)
    (w : WeakEq ((s.pull DGCat).map c ≫ g)) :
    ho g ≫ comparisonArrow (h.pull s) w = s.derivedPull (comparisonArrow h e) := by
  have := (s.homotopical_pull DGCat e).isIso
  rw [← cancel_epi (ho ((s.pull DGCat).map c)), ← ho_comp_assoc]
  refine (comparisonArrow_spec (h.pull s) w).trans ?_
  erw [← PreservesCuts.derivedPull_ho s c, ← HoAction.comp, comparisonArrow_spec,
      Truncation.ZeroCohomologyDiagram.drag_comparison]

abbrev MarkedDiagram.realizationMap (A : MarkedDiagram P) :=
  comparisonArrow A.data.weakSegal A.data.weakEquivalence

lemma Zigzag.realizationMap (t : Zigzag A B) : A.realizationMap ≫ t.map = B.realizationMap := by
  induction t with
  | fwd f h _ => exact comparisonArrow_next _ _ _ _ h.diskComparison
  | @rev A B f h w =>
    have s : B.realizationMap ≫ w.isoHo.hom = A.realizationMap :=
      comparisonArrow_next _ _ _ _ h.diskComparison
    rw [map, ← s, assoc, Iso.hom_inv_id, comp_id]
  | comp a b ha hb => rw [map, ← assoc, ha, hb]

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded
variable {J : Type} [SmallCategory J] [HasProjections J] {P : JetRealization.DiskOperations J}
variable {A B : MarkedDiagram P}

open AnnularWords OAI.CategoryTheory.GroupoidCoefficients
  OAI.CategoryTheory.DG.Truncation.SupportCone

section
open OAI.CategoryTheory.DG.DGCat

lemma spur_inj {C : DGCat} {a b : C.Obj} :
    Injective (Truncation.ZeroCohomology.representative (A := C) (a := a) (b := b)) := by
  intro x y e
  have h := Truncation.ZeroCohomology.representative_representsAtZero y
  rw [← e] at h
  exact (Truncation.ZeroCohomology.representative_representsAtZero x).eq.symm.trans h.eq

lemma mono_seed {C : DGCat} (h : lexNonnegative.Supported C) :
    Mono (Truncation.ZeroCohomology.inclusion h) where
  right_cancellation g k e := by
    refine hom_ext (fun x => obj_congr e x) ?_
    intro x y
    have :
        Mono (on (Truncation.ZeroCohomology.inclusion h) (a := k.obj x) (b := k.obj y) rfl rfl) :=
      (Chains.mono_iff _).mpr spur_inj
    rw [← cancel_mono (on (Truncation.ZeroCohomology.inclusion h) rfl rfl), on_comp, on_comp]
    exact on_congr e ..

end

variable {X Y : SplitDiagram J DGCat}

lemma mono_spot (h : Truncation.StrictlySupported X) :
    Mono (Truncation.ZeroCohomologyDiagram.inclusion h) where
  right_cancellation g k e := by
    refine SplitDiagram.Hom.ext (funext fun x => ?_)
    have : Mono ((Truncation.ZeroCohomologyDiagram.inclusion h).app x) := mono_seed _
    exact (cancel_mono ((Truncation.ZeroCohomologyDiagram.inclusion h).app x)).mp
      (congrArg (fun f => f.app x) e)

lemma vacuum_image (P : JetRealization.DiskOperations J) (f : X ⟶ Y) :
    (f.app P.one).obj (P.blankObj X) = P.blankObj Y := by
  have e : (X.unit P.empty_slots).inv ≫ f.app P.zero = (Y.unit P.empty_slots).inv := by
    rw [← cancel_mono (Y.unit P.empty_slots).hom, assoc, f.unit, Iso.inv_hom_id, Iso.inv_hom_id]
  have k : ((X.unit P.empty_slots).inv ≫ X.map P.active_unit) ≫ f.app P.one =
      (Y.unit P.empty_slots).inv ≫ Y.map P.active_unit := by
    rw [assoc, f.natural, ← assoc, e]
  exact congrArg (fun z => z.obj ()) k

local notation "Foam" => (MatrixLabels.scalarDiagram (JetRealization.diskMatrixLabels J))

lemma scalarDiagram_vacuum (P : JetRealization.DiskOperations J) :
    P.single Word.nil = P.blankObj Foam := by
  have e : (((Foam).unit P.empty_slots).inv).obj () = LabelledWord.empty := by
    have := P.empty_slots
    exact Subsingleton.elim (α := LabelledWord .lifted (Slot P.zero)) ..
  refine (LabelledWord.point_empty _).trans ?_
  change LabelledWord.empty = (JetRealization.diskMatrixLabels J).tag P.η
    ((((Foam).unit P.empty_slots).inv).obj ())
  rw [e]
  exact (LabelledWord.tag_empty ..).symm

lemma scalarDiagram_pair (P : JetRealization.DiskOperations J) (x y : JetRealization.PhasedWord) :
    ((Foam).split P.cut).obj (P.double x y) = (P.single x, P.single y) :=
  Prod.ext ((LabelledWord.assembleL (SlotSystem.slots J) P.cut _ _).tag_eq _)
    ((LabelledWord.assembleR (SlotSystem.slots J) P.cut _ _).tag_eq _)

structure ScalarComparison (X : SplitDiagram J DGCat) extends DiskComparison X where
  iso : IsIso toDiskComparison.diskComparison
  dry : Truncation.StrictlySupported X
  scalarInclusion : Foam ⟶ X
  spec : toDiskComparison.diskComparison ≫ scalarInclusion = Truncation.ZeroCohomologyDiagram.inclusion dry

namespace ScalarComparison

variable (g : ScalarComparison X)

lemma as_iso : IsIso g.diskComparison := g.iso

lemma labels_inj (x : J) : Injective (g.diskComparison.app x).obj := by
  have := g.as_iso
  exact Function.LeftInverse.injective
    (g := ((inv g.diskComparison).app x).obj)
    fun t => congrArg (fun f => (f.app x).obj t) (IsIso.hom_inv_id g.diskComparison)

lemma obj_left_inv (x : J) (i : ((Foam).obj x).Obj) :
    (g.diskComparison.app x).obj ((g.scalarInclusion.app x).obj i) = i := by
  have := g.as_iso
  have e :
      g.scalarInclusion = inv g.diskComparison ≫ Truncation.ZeroCohomologyDiagram.inclusion
        g.dry := by
    rw [← g.spec, IsIso.inv_hom_id_assoc]
  rw [e]
  exact congrArg (fun f => (f.app x).obj i) (IsIso.inv_hom_id g.diskComparison)

lemma mono : Mono g.scalarInclusion := by
  have := g.as_iso
  have := mono_spot g.dry
  have e :
      g.scalarInclusion = inv g.diskComparison ≫ Truncation.ZeroCohomologyDiagram.inclusion
        g.dry := by
    rw [← g.spec, IsIso.inv_hom_id_assoc]
  rw [e]
  infer_instance

def markedDiagram (P : JetRealization.DiskOperations J) : MarkedDiagram P where
  X := X
  data := g.toDiskComparison
  labelLifts := {
    label := fun x => (g.scalarInclusion.app P.one).obj (P.single x)
    vacuum := by rw [scalarDiagram_vacuum]; exact vacuum_image ..
    single := fun x => g.obj_left_inv ..
    pairLabel := fun x y => (g.scalarInclusion.app P.two).obj (P.double x y)
    pair := fun x y => by
      refine (congrArg (fun f => f.obj (P.double x y)) (g.scalarInclusion.split P.cut)).trans ?_
      let obj := (g.scalarInclusion.app P.one).obj
      exact congrArg (fun t => (obj t.1, obj t.2)) (scalarDiagram_pair P x y)
    double := fun x y => g.obj_left_inv ..
  }

lemma aligns_of_diskComparison {f : A.X ⟶ X}
    (s : Truncation.zeroCohomologyDiagram.map f ≫ g.diskComparison = A.data.diskComparison) :
    Aligns A (g.markedDiagram P) f where
  diskComparison := s
  single x := (g.labels_inj P.one)
    ((congrArg (fun a => (a.app P.one).obj (A.labelLifts.label x)) s).trans
      ((A.labelLifts.single x).trans ((g.markedDiagram P).labelLifts.single x).symm))
  double x y := (g.labels_inj P.two)
    ((congrArg (fun a => (a.app P.two).obj (A.labelLifts.pairLabel x y)) s).trans
      ((A.labelLifts.double x y).trans ((g.markedDiagram P).labelLifts.double x y).symm))

lemma aligns (k : ScalarComparison Y) {f : X ⟶ Y} (s : g.scalarInclusion ≫ f = k.scalarInclusion) :
    Aligns (g.markedDiagram P) (k.markedDiagram P) f :=
  k.aligns_of_diskComparison (show Truncation.zeroCohomologyDiagram.map f ≫ k.diskComparison =
      g.diskComparison from by
    have := k.mono
    rw [← cancel_mono k.scalarInclusion, assoc, k.spec, ← s, ← assoc, g.spec]
    exact (Truncation.ZeroCohomologyDiagram.natural ..).symm)

end ScalarComparison

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
