import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.SplitCofibrations
import OAI.CategoryTheory.DG.Truncation
import OAI.Geometry.ExoticSphere.Holonomy.MarkedDiagrams
import OAI.RepresentationTheory.Graded.ScalarDiagram

/-!
A relative resolution of diagrams and its degree-zero comparison on marked objects.
-/

namespace OAI

/-! Naturality and canonical comparison by a positive resolution. -/
noncomputable section

namespace CategoryTheory.DG.Truncation
open DG _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

universe u v

structure RelativeResolution (C : Type u) [Category.{v} C] [Relative C] where
  retractFunctor : C ⥤ C
  Supported : C → Prop
  StrictlySupported : C → Prop
  inverse {x y : C} {f : x ⟶ y} : Supported y → WeakEq f → Supported x
  we {x y : C} {f : x ⟶ y} : Supported y → WeakEq f → WeakEq (retractFunctor.map f)
  counit {x : C} : StrictlySupported x → (retractFunctor.obj x ⟶ x)
  map {x y} (f : x ⟶ y) (hx : StrictlySupported x) (hy : StrictlySupported y) :
    counit hx ≫ f = retractFunctor.map f ≫ counit hy
  resolution : C ⥤ C
  toOriginal : resolution ⟶ 𝟭 C
  wr (x) : WeakEq (toOriginal.app x)
  replacement : C ⥤ C
  toReplacement : resolution ⟶ replacement
  weq {x} : Supported x → WeakEq (toReplacement.app x)
  strictReplacement (x) : StrictlySupported (replacement.obj x)
  desc {x y} (f : resolution.obj x ⟶ y) : StrictlySupported y → ∃ g, toReplacement.app x ≫ g = f

namespace RelativeResolution

variable {C : Type u} [Category.{v} C] [Relative C] (A : RelativeResolution C) {x y z : C}

def derivedCounit (x : C) :
    DerivedHom (A.retractFunctor.obj (A.resolution.obj x)) (A.replacement.obj x) :=
  ho (A.retractFunctor.map (A.toReplacement.app x) ≫ A.counit (A.strictReplacement x))

@[reassoc]
lemma derivedCounit_natural (f : x ⟶ y) :
    A.derivedCounit x ≫ ho (A.replacement.map f) =
    ho (A.retractFunctor.map (A.resolution.map f)) ≫ A.derivedCounit y := by
  unfold derivedCounit
  rw [← ho_comp, ← ho_comp, assoc, A.map _ _ (A.strictReplacement y),
    ← assoc, ← A.retractFunctor.map_comp, ← A.toReplacement.naturality,
    A.retractFunctor.map_comp, assoc]

def derivedCounit' (h : A.Supported x) :
    DerivedHom (A.retractFunctor.obj (A.resolution.obj x)) (A.resolution.obj x) :=
  A.derivedCounit x ≫ (A.weq h).isoHo.inv

@[reassoc]
lemma derivedCounit'_e (h : A.Supported x) :
    A.derivedCounit' h ≫ ho (A.toReplacement.app x) = A.derivedCounit x := by
  rw [derivedCounit', assoc, ← WeakEq.isoHo_hom (A.weq h), Iso.inv_hom_id, comp_id]

@[reassoc]
lemma derivedCounit'_natural (f : x ⟶ y) (h : A.Supported x) (k : A.Supported y) :
    A.derivedCounit' h ≫ ho (A.resolution.map f) =
    ho (A.retractFunctor.map (A.resolution.map f)) ≫ A.derivedCounit' k := by
  have := (A.weq k).isIso
  rw [← cancel_mono (ho (A.toReplacement.app y)), assoc, ← ho_comp,
    A.toReplacement.naturality, ho_comp, derivedCounit'_e_assoc,
    derivedCounit_natural, assoc, derivedCounit'_e]

def resolveMap (x : C) : A.resolution.obj x ⟶ x := A.toOriginal.app x

lemma resolveMap_we (x) : WeakEq (A.resolveMap x) := A.wr x

def comparison (h : A.Supported x) : DerivedHom (A.retractFunctor.obj x) x :=
  (A.we h (A.resolveMap_we x)).isoHo.inv ≫ A.derivedCounit' h ≫ ho (A.resolveMap x)

@[reassoc]
lemma r_comparison (h : A.Supported x) :
    ho (A.retractFunctor.map (A.resolveMap x)) ≫ A.comparison h = A.derivedCounit' h ≫
      ho (A.resolveMap x) :=
  (A.we h (A.resolveMap_we x)).isoHo.hom_inv_id_assoc ..

lemma r_natural (f : x ⟶ y) : A.resolveMap x ≫ f = A.resolution.map f ≫ A.resolveMap y :=
  (A.toOriginal.naturality f).symm

@[reassoc]
theorem natural (f : x ⟶ y) (h : A.Supported x) (k : A.Supported y) :
    A.comparison h ≫ ho f = ho (A.retractFunctor.map f) ≫ A.comparison k := by
  have := (A.we h (A.resolveMap_we x)).isIso
  rw [← cancel_epi (ho (A.retractFunctor.map (A.resolveMap x))), r_comparison_assoc,
    ← ho_comp, r_natural, ho_comp, A.derivedCounit'_natural_assoc f h k,
    ← ho_comp_assoc (A.retractFunctor.map (A.resolveMap x)), ← A.retractFunctor.map_comp,
    r_natural, A.retractFunctor.map_comp, ho_comp_assoc, r_comparison]

@[reassoc]
theorem natural_counit (f : x ⟶ y) (h : A.Supported x) (k : A.StrictlySupported y) :
    A.comparison h ≫ ho f = ho (A.retractFunctor.map f) ≫ ho (A.counit k) := by
  obtain ⟨g, eg⟩ := A.desc (A.resolveMap x ≫ f) k
  have := (A.we h (A.resolveMap_we x)).isIso
  rw [← cancel_epi (ho (A.retractFunctor.map (A.resolveMap x))), r_comparison_assoc,
    ← ho_comp, ← ho_comp_assoc (A.retractFunctor.map (A.resolveMap x)), ← A.retractFunctor.map_comp,
    ← eg]
  rw [ho_comp, derivedCounit'_e_assoc, derivedCounit, ← ho_comp,
    assoc, A.map g _ k, ← assoc, ← A.retractFunctor.map_comp, ho_comp]

theorem agrees (h : A.Supported x) (k : A.StrictlySupported x) :
    A.comparison h = ho (A.counit k) := by
  simpa only [ho_id, A.retractFunctor.map_id, id_comp, comp_id] using A.natural_counit (𝟙 x) h k

theorem cert (h : A.Supported x) :
    ∃ (z y : C) (f : z ⟶ x) (g : z ⟶ y) (k : A.StrictlySupported y)
      (p : DerivedHom (A.retractFunctor.obj z) z), WeakEq f ∧ WeakEq g ∧
      p ≫ ho f = ho (A.retractFunctor.map f) ≫ A.comparison h ∧
      p ≫ ho g = ho (A.retractFunctor.map g) ≫ ho (A.counit k) := by
  have l := A.inverse h (A.resolveMap_we x)
  exact ⟨_, _, _, _, _, A.comparison l, A.resolveMap_we x, A.weq h,
    A.natural _ _ _, A.natural_counit _ _ (A.strictReplacement _)⟩

theorem certify (h : A.Supported x) (q : DerivedHom (A.retractFunctor.obj x) x)
    (f : z ⟶ x) (g : z ⟶ y) (k : A.StrictlySupported y)
    (p : DerivedHom (A.retractFunctor.obj z) z) (u : WeakEq f) (v : WeakEq g)
    (e : p ≫ ho f = ho (A.retractFunctor.map f) ≫ q)
    (t : p ≫ ho g = ho (A.retractFunctor.map g) ≫ ho (A.counit k)) :
    q = A.comparison h := by
  have := v.isIso
  have := (A.we h u).isIso
  have l := A.inverse h u
  have w : p = A.comparison l := (cancel_mono (ho g)).mp (t.trans (A.natural_counit g l k).symm)
  rw [← cancel_epi (ho (A.retractFunctor.map f)), ← e, w]
  exact A.natural ..

private theorem certify_heq (h : A.Supported x) {ix iy iz : C}
    (ex : ix = A.retractFunctor.obj x) (ey : iy = A.retractFunctor.obj y) (ez : iz =
        A.retractFunctor.obj z)
    (q : DerivedHom ix x) (f : z ⟶ x) (g : z ⟶ y) (k : A.StrictlySupported y) (p : DerivedHom iz z)
    (u : WeakEq f) (v : WeakEq g)
    {f' : iz ⟶ ix} {g' : iz ⟶ iy} {j : iy ⟶ y}
    (mf : HEq f' (A.retractFunctor.map f)) (mg : HEq g' (A.retractFunctor.map g))
      (mj : HEq j (A.counit k))
    (e : p ≫ ho f = ho f' ≫ q) (t : p ≫ ho g = ho g' ≫ ho j) :
    HEq q (A.comparison h) := by
  subst ix
  subst iy
  subst iz
  rw [eq_of_heq mf] at e
  rw [eq_of_heq mg, eq_of_heq mj] at t
  exact heq_of_eq (A.certify h q f g k p u v e t)

universe u' v'
variable {D : Type u'} [Category.{v'} D] [Relative D]

theorem cert_map (h : A.Supported x) {F : C ⥤ D} (d : Homotopical F) :
    ∃ (z y : C) (f : z ⟶ x) (g : z ⟶ y) (k : A.StrictlySupported y)
      (p : DerivedHom (F.obj (A.retractFunctor.obj z)) (F.obj z)), WeakEq (F.map f) ∧
        WeakEq (F.map g) ∧
      p ≫ ho (F.map f) = ho (F.map (A.retractFunctor.map f)) ≫ d.map (A.comparison h) ∧
      p ≫ ho (F.map g) = ho (F.map (A.retractFunctor.map g)) ≫ ho (F.map (A.counit k)) := by
  obtain ⟨z, y, f, g, k, p, u, v, e, t⟩ := A.cert h
  refine ⟨z, y, f, g, k, d.map p, d u, d v, ?_, ?_⟩
  · rw [← d.map_ho, ← d.map_comp, e, d.map_comp, d.map_ho]
  · rw [← d.map_ho, ← d.map_comp, t, d.map_comp, d.map_ho, d.map_ho]

end RelativeResolution
end CategoryTheory.DG.Truncation

end

noncomputable section

namespace CategoryTheory.DG.Truncation.RelativeResolution
open DG OAI.Geometry.ExoticSphere.Holonomy _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

universe u v
variable {C : Type u} [Category.{v} C] [Relative C]
    (A : RelativeResolution C) (O : LabelTransport C)

open OAI.Geometry.ExoticSphere.Holonomy.LabelTransport

private theorem rwit (l : O.RespectsWeakEquivalences) :
    ∃ p, Nonempty (SectionComparison (Functor.whiskerLeft O.forget A.toOriginal) p O.label) :=
  sectionComparison_back (Functor.whiskerLeft O.forget A.toOriginal) O.label
    (fun x => l (A.wr x.base))

def markedResolution (l : O.RespectsWeakEquivalences) (S : O.LabeledObj ⥤ O.LabeledObj)
    (w : ∀ {x y : O.LabeledObj} {f : x ⟶ y}, A.Supported y.base → WeakEq f → WeakEq (S.map f))
    (s : ∀ {x : O.LabeledObj}, A.StrictlySupported x.base → (S.obj x ⟶ x))
    (m : ∀ {x y : O.LabeledObj} (f : x ⟶ y) (hx : A.StrictlySupported x.base)
        (hy : A.StrictlySupported y.base),
       s hx ≫ f = S.map f ≫ s hy) : RelativeResolution O.LabeledObj :=
  let p := (A.rwit O l).choose
  let α := Functor.whiskerLeft O.forget A.toReplacement
  { retractFunctor := S
    Supported := fun x => A.Supported x.base
    StrictlySupported := fun x => A.StrictlySupported x.base
    inverse := fun {x y f} => A.inverse (f := f.base)
    we := w
    counit := s
    map := m
    resolution := p.lift
    toOriginal := (A.rwit O l).choose_spec.some.lift
    wr := fun x => A.wr x.base
    replacement := (CoherentSectionOn.next α p).lift
    toReplacement := (SectionComparison.next α p).lift
    weq := fun {x} => A.weq (x := x.base)
    strictReplacement := fun x => A.strictReplacement x.base
    desc := fun {x y} f h => by
      obtain ⟨g, k⟩ := A.desc (x := x.base) f.base h
      refine ⟨⟨g, f.witness, ?_⟩, LabeledHom.ext k ?_⟩
      · change O.Relates (O.mapLabel g (O.mapLabel (A.toReplacement.app x.base) (p.atObj x))) _ _
        rw [← O.mapLabel_comp, k]
        exact f.relates
      · change O.mapWitness g 1 * f.witness = f.witness
        rw [map_one, one_mul]
  }

end CategoryTheory.DG.Truncation.RelativeResolution

end

noncomputable section

open scoped Classical
open Module

namespace CategoryTheory.DG.Truncation
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {X Y Z : SplitDiagram J DG.DGCat} {x a b : J}

def zeroCohomologyDiagram : SplitDiagram J DG.DGCat ⥤ SplitDiagram J DGCat :=
  SplitDiagram.post J totalCohomology ⋙ zeroCone.reflectDiagram

namespace ZeroCohomologyDiagram

theorem obj_split (X : SplitDiagram J DG.DGCat) {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    (zeroCohomologyDiagram.obj X).split c = zeroCohomology.map (X.split c) ≫
      ZeroCohomology.tensorComparison (X.obj a) (X.obj b) := by
  apply (cancel_epi (zeroCone.projectTo (totalCohomology.obj (X.obj x)))).mp
  rfl

theorem segal (s : X.Segal) (h : ∀ x, lexNonnegative.CohomologicallySupported (X.obj x)) :
    (zeroCohomologyDiagram.obj X).Segal := by
  intro x a b p q c
  rw [obj_split]
  exact (ZeroCohomology.we ((h a).tensor (h b)) (s c)).comp (WeakEq.iso _)

theorem we {f : X ⟶ Y} (hf : WeakEq f) (hy : ∀ x, lexNonnegative.CohomologicallySupported
      (Y.obj x)) :
    WeakEq (zeroCohomologyDiagram.map f) := fun x => ZeroCohomology.we (hy x) (hf x)

def inclusion (h : ∀ x, lexNonnegative.Supported (X.obj x)) : zeroCohomologyDiagram.obj X ⟶ X where
  app x := ZeroCohomology.inclusion (h x)
  natural hf := (ZeroCohomology.inclusion_natural (X.map hf) _ _).symm
  unit he := (cancel_epi ((zeroCohomologyDiagram.obj X).unit he).inv).mp (DGCat.unit_ext rfl)
  split c := by
    rw [obj_split, Category.assoc, ZeroCohomology.tensorComparison_inclusion]
    exact ZeroCohomology.inclusion_natural ..

theorem natural (f : X ⟶ Y)
    (h : ∀ x, lexNonnegative.Supported (X.obj x)) (k : ∀ y, lexNonnegative.Supported (Y.obj y)) :
    inclusion h ≫ f = zeroCohomologyDiagram.map f ≫ inclusion k :=
  SplitDiagram.Hom.ext (funext fun x => ZeroCohomology.inclusion_natural (f.app x) _ _)

end ZeroCohomologyDiagram
end CategoryTheory.DG.Truncation

end

noncomputable section

open scoped Classical
open Module

namespace RepresentationTheory.Graded
open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG MonoidalCategory
open OAI.CategoryTheory.BigradedDG EntryTest
set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.Truncation.SupportCone
attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {X Y Z : SplitDiagram J DGCat} {x a b : J}

namespace MatrixLabels.ScalarRealization
variable {G : Type} [Group G] {L : SlotSystem J} {O : CoordinateRing G}
variable {P : MatrixLabels L O} (r : P.ScalarRealization X)

def cohomologyComparison (h : X.Segal) :
    (SplitDiagram.post J Truncation.totalCohomology).obj X ⟶ P.scalarDiagram where
  app := r.scalarFunctor
  natural hf := (r.scalarFunctor_map hf).symm
  unit he := (cancel_epi (((SplitDiagram.post J Truncation.totalCohomology).obj X).unit he).inv).mp (DGCat.unit_ext rfl)
  split c := (r.scalarFunctor_split h c).trans (Category.assoc ..).symm

def zeroComparison (h : X.Segal) : Truncation.zeroCohomologyDiagram.obj X ⟶ P.scalarDiagram :=
  zeroCone.descendDiagram (r.cohomologyComparison h) P.concentrated

theorem zeroComparison_projection (h : X.Segal) {s t : (X.obj x).Obj}
    (u : Morita.Cohomology ((X.obj x).homComplex s t)) :
    P.matrix (chainMap (((r.zeroComparison h).app x).map s t) (Truncation.ZeroCohomology.projectionH
          (X.obj x) u)) = r.read u :=
  r.matrix_scalarFunctor u

theorem zeroComparison_bij (h : X.Segal) {s t : (X.obj x).Obj} (c : r.FullyFaithful s t) :
    Function.Bijective (chainMap (((r.zeroComparison h).app x).map s t)) := by
  constructor
  · intro u v e
    obtain ⟨u, hu, rfl⟩ := Truncation.ZeroCohomology.projectionH_exists u
    obtain ⟨v, hv, rfl⟩ := Truncation.ZeroCohomology.projectionH_exists v
    apply congrArg _
    refine sub_eq_zero.mp (c.faithful _ (hu.sub hv) ?_)
    rw [map_sub, sub_eq_zero, ← r.zeroComparison_projection h, ← r.zeroComparison_projection h]
    exact congrArg _ e
  · intro m
    obtain ⟨u, _, e⟩ := c.range (P.matrix m) m.property
    exact ⟨_, P.matrix_inj ((r.zeroComparison_projection h u).trans e)⟩

theorem zeroComparison_ff (h : X.Segal) (c : ∀ s t : (X.obj x).Obj, r.FullyFaithful s t) :
    DGCat.QuasiFullyFaithful ((r.zeroComparison h).app x) := by
  intro s t
  rw [quasi_iff_total]
  have s₁ :=
    ((Truncation.zeroCohomology.obj (X.obj x)).homComplex s t).toCohomology_bijective
      (Truncation.ZeroCohomology.point_zeroCohomology _).differential_eq_zero
  have s₂ :=
    ((P.scalarCategory x).homComplex (r.label s) (r.label t)).toCohomology_bijective
      (P.concentrated x).differential_eq_zero
  apply (Function.Bijective.of_comp_iff _ s₁).mp
  exact s₂.comp (r.zeroComparison_bij h (c s t))

end MatrixLabels.ScalarRealization
end RepresentationTheory.Graded

end

noncomputable section

open scoped Classical
open Module

namespace CategoryTheory.DG.Truncation
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

variable {J : Type} [SmallCategory J] [HasProjections J]
    {X Y Z : SplitDiagram J DG.DGCat}

def LowerSupported (X : SplitDiagram J DG.DGCat) :=
  ∀ x, PositiveRegion.low.cone.CohomologicallySupported (X.obj x)

def StrictlySupported (X : SplitDiagram J DG.DGCat) := ∀ x, lexNonnegative.Supported (X.obj x)

theorem LowerSupported.cohomologicallySupported (h : LowerSupported X) (x : J) :
    lexNonnegative.CohomologicallySupported (X.obj x) :=
  (h x).mono PositiveRegion.low.cone_lexNonnegative

theorem LowerSupported.back {f : X ⟶ Y} (h : LowerSupported Y) (k : WeakEq f) : LowerSupported X :=
  fun x => (h x).back (k x).1

open SplitDiagram

theorem ZeroCohomologyDiagram.truncation_of_replacement_we (h : LowerSupported X) :
    WeakEq (lexNonnegative.projectDiagram ((replacement J DG.DGCat).obj X)) :=
  fun x => we_lexNonnegative ((underlyingCofibrant_replacement X).cofibrant_obj x)
    (h.back (weakEq_augmentation X) x)

def ZeroCohomologyDiagram.resolution : RelativeResolution (SplitDiagram J DG.DGCat) where
  retractFunctor := zeroCohomologyDiagram
  Supported := LowerSupported
  StrictlySupported := StrictlySupported
  inverse := LowerSupported.back
  we h w := ZeroCohomologyDiagram.we w h.cohomologicallySupported
  counit := ZeroCohomologyDiagram.inclusion
  map := ZeroCohomologyDiagram.natural
  resolution := replacement J DG.DGCat
  toOriginal := augmentation
  wr := weakEq_augmentation
  replacement := replacement J DG.DGCat ⋙ lexNonnegative.reflectDiagram
  toReplacement := Functor.whiskerLeft (replacement J DG.DGCat) lexNonnegative.diagramUnit
  weq := ZeroCohomologyDiagram.truncation_of_replacement_we
  strictReplacement _ _ := lexNonnegative.supported_reflection _
  desc f h := ⟨lexNonnegative.descendDiagram f h, rfl⟩

def ZeroCohomologyDiagram.comparison (h : LowerSupported X) :
    DerivedHom (zeroCohomologyDiagram.obj X) X :=
  ZeroCohomologyDiagram.resolution.comparison h

theorem ZeroCohomologyDiagram.comparison_natural (f : X ⟶ Y) (h : LowerSupported X)
    (k : LowerSupported Y) :
    ZeroCohomologyDiagram.comparison h ≫ ho f = ho (zeroCohomologyDiagram.map f) ≫
      ZeroCohomologyDiagram.comparison k :=
  ZeroCohomologyDiagram.resolution.natural f h k

theorem ZeroCohomologyDiagram.comparison_agrees (h : LowerSupported X) (k : StrictlySupported X) :
    ZeroCohomologyDiagram.comparison h = ho (ZeroCohomologyDiagram.inclusion k) :=
  ZeroCohomologyDiagram.resolution.agrees h k

variable {K : Type} [SmallCategory K] [HasProjections K]
  {F : K ⥤ J} (s : PreservesCuts F)

theorem LowerSupported.pull (h : LowerSupported X) : LowerSupported (s.pullObj X) :=
  fun x => h (F.obj x)

private theorem ZeroCohomologyDiagram.print_eq {A B : SplitDiagram J DG.DGCat} (o : A.obj = B.obj)
    (m : HEq (@A.map) (@B.map)) (u : HEq (@A.unit) (@B.unit))
    (c : HEq (@A.split) (@B.split)) : A = B := by
  cases A
  cases B
  cases o
  cases eq_of_heq m
  cases eq_of_heq u
  cases eq_of_heq c
  rfl

private theorem ZeroCohomologyDiagram.pull_zeroCohomologyDiagram (A : SplitDiagram J DG.DGCat) :
    s.pullObj (zeroCohomologyDiagram.obj A) = zeroCohomologyDiagram.obj (s.pullObj A) :=
  ZeroCohomologyDiagram.print_eq rfl HEq.rfl HEq.rfl HEq.rfl

private theorem ZeroCohomologyDiagram.print_hom_heq {A B C D : SplitDiagram J DG.DGCat}
    (p : A = C) (q : B = D) {f : A ⟶ B} {g : C ⟶ D}
    (h : HEq f.app g.app) : HEq f g := by
  subst C
  subst D
  exact heq_of_eq (SplitDiagram.Hom.ext (eq_of_heq h))

private theorem ZeroCohomologyDiagram.pull_map (f : X ⟶ Y) :
    HEq ((s.pull DG.DGCat).map (zeroCohomologyDiagram.map f)) (zeroCohomologyDiagram.map
        ((s.pull DG.DGCat).map f)) :=
  ZeroCohomologyDiagram.print_hom_heq (ZeroCohomologyDiagram.pull_zeroCohomologyDiagram s X)
    (ZeroCohomologyDiagram.pull_zeroCohomologyDiagram s Y)
    (HEq.refl (fun x => zeroCohomology.map (f.app (F.obj x))))

private theorem ZeroCohomologyDiagram.pull_inclusion (k : StrictlySupported X) :
    HEq ((s.pull DG.DGCat).map (ZeroCohomologyDiagram.inclusion k)) (ZeroCohomologyDiagram.inclusion
        (X := s.pullObj X) (fun x => k (F.obj x))) :=
  ZeroCohomologyDiagram.print_hom_heq (ZeroCohomologyDiagram.pull_zeroCohomologyDiagram s X) rfl
    (HEq.refl (fun x => ZeroCohomology.inclusion (k (F.obj x))))

private theorem ZeroCohomologyDiagram.drag_comparison_heq (h : LowerSupported X) :
    HEq (s.derivedPull (ZeroCohomologyDiagram.comparison h)) (ZeroCohomologyDiagram.comparison
        (h.pull s)) := by
  obtain ⟨Z, Y, f, g, k, p, u, v, e, t⟩ :=
    ZeroCohomologyDiagram.resolution.cert_map h (s.homotopical_pull DG.DGCat)
  exact ZeroCohomologyDiagram.resolution.certify_heq (h.pull s)
    (ZeroCohomologyDiagram.pull_zeroCohomologyDiagram s X)
    (ZeroCohomologyDiagram.pull_zeroCohomologyDiagram s Y)
    (ZeroCohomologyDiagram.pull_zeroCohomologyDiagram s Z)
    _ ((s.pull DG.DGCat).map f) ((s.pull DG.DGCat).map g) (fun x => k (F.obj x)) p u v
    (ZeroCohomologyDiagram.pull_map s f) (ZeroCohomologyDiagram.pull_map s g) (ZeroCohomologyDiagram.pull_inclusion s k) e t

theorem ZeroCohomologyDiagram.drag_comparison (h : LowerSupported X) :
    s.derivedPull (ZeroCohomologyDiagram.comparison h) = ZeroCohomologyDiagram.comparison
      (h.pull s) :=
  eq_of_heq (ZeroCohomologyDiagram.drag_comparison_heq s h)

end CategoryTheory.DG.Truncation

end

noncomputable section

open scoped Classical
open Module

namespace CategoryTheory.DG.Truncation
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

open OAI.Geometry.ExoticSphere.Holonomy
attribute [local irreducible] Cochain.coh

namespace ZeroCohomology
variable {A B : DG.DGCat}

abbrev arrowMonoid (A : DG.DGCat) := ArrowMonoid A.marked.dg

abbrev arrow (A : DG.DGCat) {i j : A.Obj} (x : Morita.Cohomology (A.homComplex i j)) :
    arrowMonoid A :=
  ArrowMonoid.tag (A := A.marked.dg) (i := i) (j := j) x

lemma strict_arrow (f : A ⟶ B) {i j : A.Obj} (x : Morita.Cohomology (A.homComplex i j)) :
    (MarkedDG.strict f).monoidMap (arrow A x) = arrow B (mapH (f.map i j) x) := by
  unfold arrow
  erw [MarkedDG.Hom.monoidMap_tag, MarkedDG.strict_map]

def arrowMonoidMap (A : DG.DGCat) : arrowMonoid A →* arrowMonoid (zeroCohomology.obj A) :=
  ArrowMonoid.lift (fun _ _ x => arrow _ (onClasses A x))
    (fun i => (congrArg (arrow _) onClasses_one).trans (ArrowMonoid.tag_one i))
    (fun _ _ _ x y => (congrArg (arrow _) (onClasses_mul y x)).trans (ArrowMonoid.tag_mul ..))

theorem arrowMonoidMap_arrow {i j : A.Obj} (x : Morita.Cohomology (A.homComplex i j)) :
    arrowMonoidMap A (arrow A x) = arrow (zeroCohomology.obj A) (onClasses A x) :=
  ArrowMonoid.lift_tag ..

abbrev phasedWord (A : DG.DGCat) :
    ArrowUnit A.marked.dg →* ArrowUnit (zeroCohomology.obj A).marked.dg :=
  Units.map (arrowMonoidMap A)

theorem phasedWord_map (f : A ⟶ B) (t : ArrowUnit A.marked.dg) :
    phasedWord B ((MarkedDG.strict f).arrowUnit t) =
      (MarkedDG.strict (zeroCohomology.map f)).arrowUnit (phasedWord A t) := by
  suffices (arrowMonoidMap B).comp (MarkedDG.strict f).monoidMap =
      (MarkedDG.strict (zeroCohomology.map f)).monoidMap.comp (arrowMonoidMap A) from
    Units.ext (DFunLike.congr_fun this t.val)
  apply ArrowMonoid.hom_ext
  intro i j x
  change arrowMonoidMap B ((MarkedDG.strict f).monoidMap (arrow A x)) =
    (MarkedDG.strict (zeroCohomology.map f)).monoidMap (arrowMonoidMap A (arrow A x))
  rw [strict_arrow, arrowMonoidMap_arrow, arrowMonoidMap_arrow, strict_arrow]
  exact congrArg _ (onClasses_map f x)

variable {i j : A.Obj} {t : ArrowUnit A.marked.dg}

theorem phasedWord_says (h : ArrowUnit.RepresentsIso i j t) :
    ArrowUnit.RepresentsIso i j (phasedWord A t) := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨onClasses_iso v, Units.ext (arrowMonoidMap_arrow v.val).symm⟩

theorem phasedWord_inclusion (k : lexNonnegative.Supported A) (h : ArrowUnit.RepresentsIso i j t) :
    (MarkedDG.strict (inclusion k)).arrowUnit (phasedWord A t) = t := by
  obtain ⟨v, rfl⟩ := h
  apply Units.ext
  change (MarkedDG.strict (inclusion k)).monoidMap (arrowMonoidMap A (arrow A v.val)) =
    arrow A v.val
  rw [arrowMonoidMap_arrow, strict_arrow]
  exact congrArg _ (inclusion_onClasses k v.degree)

end ZeroCohomology

universe u v
variable {I : Type} {J : Type u} [Category.{v} J] [HasProjections J]
    {r : I → J} {X Y : MarkedDiagram r}

namespace ZeroCohomologyDiagram

def markedDiagram : MarkedDiagram r ⥤ MarkedDiagram r where
  obj X := MarkedDiagram.mk (zeroCohomologyDiagram.obj X.base) (MarkedDiagram.label X)
  map {X Y} f := {
    base := zeroCohomologyDiagram.map f.base
    witness := fun i => ZeroCohomology.phasedWord (Y.base.obj (r i)) (MarkedDiagram.tag f i)
    relates := fun i => ZeroCohomology.phasedWord_says (MarkedDiagram.say f i)
  }
  map_id X := LabelTransport.LabeledHom.ext (zeroCohomologyDiagram.map_id _) (funext fun i => map_one (ZeroCohomology.phasedWord (X.base.obj (r i))))
  map_comp {X Y Z} f g := LabelTransport.LabeledHom.ext (zeroCohomologyDiagram.map_comp _ _) (funext fun i => by
    let t := ZeroCohomology.phasedWord (Z.base.obj (r i))
    exact (map_mul t ((MarkedDG.strict (g.base.app (r i))).arrowUnit (MarkedDiagram.tag f i))
        (MarkedDiagram.tag g i)).trans
      (congrArg (· * _) (ZeroCohomology.phasedWord_map (g.base.app (r i)) (MarkedDiagram.tag f i))))

theorem markedDiagram_plain (f : X ⟶ Y) (h : MarkedDiagram.Plain f) :
    MarkedDiagram.Plain (markedDiagram.map f) := by
  intro i
  change ZeroCohomology.phasedWord (Y.base.obj (r i)) (MarkedDiagram.tag f i) = 1
  rw [h, map_one]

def markedInclusion (h : ∀ x, lexNonnegative.Supported (X.base.obj x)) : markedDiagram.obj X ⟶ X :=
  MarkedDiagram.arrow (inclusion h) (fun _ => rfl)

theorem markedInclusion_plain (h : ∀ x, lexNonnegative.Supported (X.base.obj x)) :
    MarkedDiagram.Plain (markedInclusion h) :=
  fun _ => rfl

theorem markedInclusion_natural (f : X ⟶ Y)
    (h : ∀ x, lexNonnegative.Supported (X.base.obj x)) (k : ∀ x, lexNonnegative.Supported
        (Y.base.obj x)) :
    markedInclusion h ≫ f = markedDiagram.map f ≫ markedInclusion k := by
  refine LabelTransport.LabeledHom.ext (natural f.base h k) (funext fun i => ?_)
  change (MarkedDG.strict (f.base.app (r i))).arrowUnit 1 * MarkedDiagram.tag f i =
    (MarkedDG.strict (ZeroCohomology.inclusion (k (r i)))).arrowUnit (ZeroCohomology.phasedWord (Y.base.obj (r i)) (MarkedDiagram.tag f i)) * 1
  rw [map_one, one_mul, mul_one, ZeroCohomology.phasedWord_inclusion _ (MarkedDiagram.say f i)]

end ZeroCohomologyDiagram
end CategoryTheory.DG.Truncation

end

noncomputable section

open scoped Classical
open Module

namespace CategoryTheory.DG.Truncation.ZeroCohomologyDiagram
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

open OAI.Geometry.ExoticSphere.Holonomy
attribute [local irreducible] Cochain.coh

variable {I : Type} {J : Type} [SmallCategory J] [HasProjections J]
    {r : I → J} {X Y : MarkedDiagram r}

def markedResolution : RelativeResolution (MarkedDiagram r) :=
  resolution.markedResolution (objectFamilies r) (objectFamilies_calm r) markedDiagram
    (fun {_ _ f} => resolution.we (f := f.base)) markedInclusion markedInclusion_natural

def markedComparison (h : LowerSupported X.base) : DerivedHom (markedDiagram.obj X) X :=
  markedResolution.comparison h

theorem markedComparison_natural (f : X ⟶ Y) (h : LowerSupported X.base)
    (k : LowerSupported Y.base) :
    markedComparison h ≫ ho f = ho (markedDiagram.map f) ≫ markedComparison k :=
  markedResolution.natural f h k

theorem markedComparison_markedInclusion (f : X ⟶ Y) (h : LowerSupported X.base)
    (k : StrictlySupported Y.base) :
    markedComparison h ≫ ho f = ho (markedDiagram.map f) ≫ ho (markedInclusion k) :=
  markedResolution.natural_counit f h k

theorem forget_markedComparison (h : LowerSupported X.base) :
    (MarkedDiagram.derives_forget r).map (markedComparison h) = comparison h := by
  obtain ⟨_, _, f, g, k, p, u, v, e, t⟩ :=
    markedResolution.cert_map h (MarkedDiagram.derives_forget r)
  exact resolution.certify h _ f.base g.base k p u v e t

theorem select_markedComparison (h : LowerSupported X.base) {L : Type} (a : L → I) :
    (MarkedDiagram.derives_select r a).map (markedComparison h) =
      markedComparison (X := (MarkedDiagram.select r a).obj X) h := by
  obtain ⟨_, _, f, g, k, p, u, v, e, t⟩ :=
    markedResolution.cert_map h (MarkedDiagram.derives_select r a)
  exact markedResolution.certify _ _ ((MarkedDiagram.select r a).map f)
    ((MarkedDiagram.select r a).map g)
    k p u v e t

end CategoryTheory.DG.Truncation.ZeroCohomologyDiagram

end

end OAI
