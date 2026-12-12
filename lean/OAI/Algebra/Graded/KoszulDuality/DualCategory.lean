import OAI.Algebra.Graded.KoszulDuality.HochschildComparison
import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions

/-!
Comparing projective resolutions of the simples gives a path presentation of the Koszul dual and a
bound on diagonal Hochschild homology for a fully faithful subcategory.
-/

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function OAI.CategoryTheory.DGCat
  OAI.CategoryTheory.DGCat.RightModuleHom

variable {I K : Type} {A : Morita.IndexedCategory I} {C : PositiveCategory I}

abbrev HProjective (A : Morita.IndexedCategory I) (M : moduleR A) :=
  RightModuleHom.HProjective (A := A.toCategory) M

lemma hProjective_transfer {M N : moduleR A} (u : M.Unital A.units)
    (p : KoszulDuality.HProjective A N)
    (f : M.Morphism N) (b : ∀ i, Bijective (f.hom i)) : KoszulDuality.HProjective A M := by
  refine ⟨u, fun Z v q => ?_⟩
  let e := fun i => Morita.chainIsoOfBijective _ (b i)
  let g : N.Morphism M := {
    hom := fun i => (e i).inv
    naturality := fun i j x a => by
      apply (b i).injective
      rw [f.naturality]
      exact ((e i).hom_inv_apply _).trans (congrArg (fun y => (N.act i j).e y a) ((e j).hom_inv_apply x).symm) }
  have r (i) (x) : f.hom i (g.hom i x) = x := (e i).hom_inv_apply _
  have l (i) (x) : g.hom i (f.hom i x) = x := (e i).inv_hom_apply _
  let iso : Iso (space N Z).cx (space M Z).cx := {
    hom := precomp (A := A.toCategory) f Z
    inv := precomp (A := A.toCategory) g Z
    inv_hom_apply := fun _ => evalAt_ext (A:=A.toCategory) fun _ _ => by rw [evalAt_precomp,evalAt_precomp,r]
    hom_inv_apply := fun _ => evalAt_ext (A:=A.toCategory) fun _ _ => by rw [evalAt_precomp,evalAt_precomp,l] }
  exact iso.acyclic (p.2 Z v q)

lemma base_barResolution (X : KoszulDuality.RightModule C) : (barResolution X).HProjective :=
  hProjective_transfer ((barResolution X).dgModule.unital.a ()) (X.dgModule.barHProjective ())
    (barComparison X) (barComparison_bij X)

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

section
variable {S : Morita.BundledCategory} {x y s t : S}

def OrthogonalEquiv (S : Morita.BundledCategory) (P : S → Prop) {x y : S} (f : S.cohomology x y) :=
  Morita.Homogeneous 0 f ∧ ∀ z, P z → Bijective (postH f z)

lemma lift_gr {X Y : Cochain} (m : Morita.CohomologyMap X Y) (b : Bijective m)
    (u : Morita.Cohomology Y) (h : Morita.Homogeneous 0 u) :
    ∃ k, m k = u ∧ Morita.Homogeneous 0 k :=
  ⟨m.inv b u, m.apply_inv b u, (m.inv b).map_degree h⟩

lemma comp_post {f : S.cohomology x t} {g : S.cohomology t s} (z : S) :
    ⇑(postH (g ⋄ f) z) = postH g z ∘ postH f z :=
  funext fun _ => Morita.cohomComp_assoc ..

lemma mul_post {f : S.cohomology x t} {g : S.cohomology t s} (z : S) (b : Bijective (postH g z)) :
    Bijective (postH (g ⋄ f) z) ↔ Bijective (postH f z) := by
  rw [comp_post]; exact Bijective.of_comp_iff' b _

variable {P : S → Prop}

lemma like_from {f : S.cohomology x y} (u : OrthogonalEquiv S P f) (px : P x) (py : P y) :
    S.Isomorphic x y :=
  ⟨postIso u.1 (u.2 x px).injective (u.2 y py)⟩

lemma mul_orthogonalEquiv {f : S.cohomology x t} {g : S.cohomology t s} (u : OrthogonalEquiv S P f)
    (v : OrthogonalEquiv S P g) :
    OrthogonalEquiv S P (g ⋄ f) :=
  ⟨by simpa only [zero_add] using v.1.mul u.1, fun z p =>
    (mul_post z (v.2 z p)).mpr (u.2 z p)⟩

lemma lift_orthogonalEquiv {f : S.cohomology x s} {g : S.cohomology t s}
    (u : OrthogonalEquiv S P f) (v : OrthogonalEquiv S P g) (px : P x) :
    ∃ k : S.cohomology x t, g ⋄ k = f ∧ Morita.Homogeneous 0 k :=
  lift_gr (Morita.CohomologyMap.atLeft (S.underlying.compPair x t s) v.1) (v.2 x px) f u.1

lemma like_orthogonalEquiv (px : P x) (py : P y)
    {f : S.cohomology x s} {g : S.cohomology t s} {h : S.cohomology t y}
    (u : OrthogonalEquiv S P f) (v : OrthogonalEquiv S P g) (w : OrthogonalEquiv S P h) :
    S.Isomorphic x y := by
  obtain ⟨k, e, a⟩ := lift_orthogonalEquiv u v px
  have b : OrthogonalEquiv S P k := ⟨a, fun z p =>
    (mul_post z (v.2 z p)).mp (by rw [e]; exact u.2 z p)⟩
  exact like_from (mul_orthogonalEquiv b w) px py

end

lemma orthogonalEquiv_rows (R : K → moduleR A) {x y : K} (m : (R x).Morphism (R y))
    (q : m.ObjectwiseQuasi) (u : (R x).Unital A.units) (v : (R y).Unital A.units) :
    OrthogonalEquiv (Morita.PerfectModules.category R) (fun z => KoszulDuality.HProjective A (R z))
      (Morita.PerfectModules.transformationClass R m) :=
  ⟨Morita.PerfectModules.homogeneous_transformationClass R m,
   fun z p => (Morita.PerfectModules.transformationClass_bijective_iff R m z).mpr (quasi_postcomp_of_hProjective (A := A.toCategory) m p u v q)⟩

namespace ModuleComparison

inductive ModuleIndex (I : Type) where
  | simpleResolution (i : I)
  | simpleComplex (i : I)
  | trunc (i : I)
  | original (i : I)

variable (R : I → moduleR C.dg)

def modules : ModuleIndex I → moduleR C.dg
  | .simpleResolution i => (simpleResolution C i).modR
  | .simpleComplex i => (simpleR C i).modR
  | .trunc i => truncModule (R i)
  | .original i => R i

abbrev moduleCategory := Morita.PerfectModules.category (modules R)

attribute [local irreducible] Morita.PerfectModules.indexedCategory

lemma resolution_equivalent (i : I) (p : KoszulDuality.HProjective C.dg (R i))
    (h : ∀ j, Geometry.ExoticSphere.JetBounds.SimplePairing j i ((R i).C j)) :
    (ModuleComparison.moduleCategory R).Isomorphic (.simpleResolution i) (.original i) := by
  let l := simpleComplexModuleBasis p.1 h
  exact like_orthogonalEquiv (base_barResolution (simpleR C i)) p
    (orthogonalEquiv_rows (modules R) (x := .simpleResolution i) (y := .simpleComplex i)
      ((BarResolution.map (simpleR C i)).dgModule.underlying.asRight ())
      ((BarResolution.map (simpleR C i)).quasi (BarResolution.quasi_eps _) ())
      ((simpleResolution C i).dgModule.unital.a ()) ((simpleR C i).dgModule.unital.a ()))
    (orthogonalEquiv_rows (modules R) (x := .trunc i) (y := .simpleComplex i) l.truncationMap l.quasi_view
      (truncModule_unit _ p.1) ((simpleR C i).dgModule.unital.a ()))
    (orthogonalEquiv_rows (modules R) (x := .trunc i) (y := .original i) (truncInclusion _) l.quasi_show
      (truncModule_unit _ p.1) p.1)

end ModuleComparison

/-- A fully faithful functor on graded homology. -/
structure HomologyEmbedding (A : Morita.IndexedCategory I) (S : Morita.BundledCategory)
    (f : I → S) where
  h {i j : I} : Morita.CohomologyMap (A.homComplex i j) (S.homComplex (f i) (f j))
  ff {i j : I} : Bijective (@h i j)
  one (i : I) : h (A.one i) = S.one (f i)
  mul {i j k : I} (x : A.cohomHom i j) (y : A.cohomHom j k) : h (y ⋄ x) = h y ⋄ h x

def homologyEmbedding {S : Morita.BundledCategory} (F : Morita.DGFunctor A S.underlying)
    (b : ∀ i j, (F.map i j).QuasiIso) :
    HomologyEmbedding A S F.obj where
  h := (Morita.toQuasiFunctor F).mapCohomology
  ff := (Morita.toQuasiFunctor_fullyFaithful_iff F).mpr b _ _
  one := (Morita.toQuasiFunctor F).mapCohomology_one
  mul x y := (Morita.toQuasiFunctor F).mapCohomology_mul y x

section
variable {S : Morita.BundledCategory} {f g : I → S}
variable (F : HomologyEmbedding A S f) (p : ∀ i, S.Iso (g i) (f i))

def transportHom {i j : I} : Morita.CohomologyMap (A.homComplex i j) (S.homComplex (g i) (g j)) :=
  (Morita.CohomologyMap.atLeft (S.underlying.compPair _ _ _) (p j).inv_degree).comp
    ((Morita.CohomologyMap.atRight (S.underlying.compPair _ _ _) (p i).degree).comp F.h)

lemma transportHom_bij {i j : I} : Bijective (transportHom F p (i := i) (j := j)) :=
  ((p j).symm.post_bijective _).comp (((p i).pre_bijective _).comp F.ff)

lemma transportHom_val {i j : I} (x : A.cohomHom i j) :
    transportHom F p x = (p j).inv ⋄ (F.h x ⋄ (p i).val) := rfl

def HomologyEmbedding.move (F : HomologyEmbedding A S f) (p : ∀ i, S.Iso (g i) (f i)) :
    HomologyEmbedding A S g where
  h := transportHom F p
  ff := transportHom_bij F p
  one i := by rw [transportHom_val,F.one,Morita.id_cohomComp]; exact (p i).inverse_laws.2
  mul {i j k} x y := by
    rw [transportHom_val, transportHom_val, transportHom_val, F.mul, Morita.cohomComp_assoc,
        Morita.cohomComp_assoc, Morita.cohomComp_assoc,
      ←Morita.cohomComp_assoc (p j).val, (p j).inverse_laws.1, Morita.id_cohomComp]

end

namespace ModuleComparison

structure HomComparison (A : Morita.IndexedCategory I) (c : I → I → Cochain)
    (unit : ∀ i, (c i i).V)
    (cl : ∀ i, (c i i).d (unit i) = 0)
    (p : ∀ i j k, Pairing (c j k) (c i j) (c i k)) where
  h {i j : I} : Morita.CohomologyMap (A.homComplex i j) (c i j)
  ff {i j : I} : Bijective (@h i j)
  one (i : I) : h (A.one i) = (c i i).cl _ (cl i)
  mul {i j k : I} (x : A.cohomHom i j) (y : A.cohomHom j k) :
    h (y ⋄ x) = (p i j k).H.e (h y) (h x)

abbrev reflection (A : Morita.IndexedCategory I) (S : Morita.BundledCategory) (f : I → S) :=
  HomComparison A (fun i j => S.homComplex (f i) (f j)) (fun _ => S.underlying.id _)
    (fun _ => S.underlying.id_closed _)
    (fun _ _ _ => S.underlying.compPair ..)

def frame {S : Morita.BundledCategory} {f : I → S} (F : HomologyEmbedding A S f) :
    reflection A S f :=
  ⟨F.h, F.ff, F.one, F.mul⟩

def unframe (S : Morita.BundledCategory) (f : I → S) (F : reflection A S f) :
    HomologyEmbedding A S f :=
  ⟨F.h, F.ff, F.one, F.mul⟩

def resolutionModel
    (F : HomComparison A (resolutionHom C) (fun i => (simpleResolution C i).identity)
        (fun _ => RightModule.identity_cycle)
      (fun i j k => RightModule.compose (simpleResolution C i) (simpleResolution C j) (simpleResolution C k))) :
    ResolutionModel C A :=
  ⟨F.h, F.ff, F.one, F.mul⟩

variable {B : Morita.IndexedCategory K}

def truncFrame {S : Morita.BundledCategory} {f : K → S} (F : HomologyEmbedding B S f) (s : I → K) :
    reflection (B.restrict s) S (fun i => f (s i)) :=
  frame ⟨F.h, F.ff, fun _ => F.one _, F.mul⟩

variable (M : Morita.Bimodule B C.dg) (s : I → K)

abbrev pieces (i : I) : moduleR C.dg := M.underlying.right (s i)

def witness (ff : ∀ x y, (M.rowAct x y).QuasiIso) :
    HomologyEmbedding (B.restrict s) (ModuleComparison.moduleCategory (pieces M s))
      ModuleIndex.original :=
  unframe (ModuleComparison.moduleCategory (pieces M s)) ModuleIndex.original
    (truncFrame (homologyEmbedding (S := M.rowCategory) M.sourceToRows ff) s)

def resolutionComparison
    (hp : M.RowsHProjective)
    (ff : ∀ x y, (M.rowAct x y).QuasiIso)
    (h : ∀ i j, Geometry.ExoticSphere.JetBounds.SimplePairing j i (M.c (s i) j)) :
    ResolutionModel C (B.restrict s) :=
  resolutionModel (frame (f := ModuleIndex.simpleResolution) (S := ModuleComparison.moduleCategory
        (pieces M s)) (HomologyEmbedding.move (witness M s ff)
    (fun i => (resolution_equivalent (pieces M s) i (hp (s i)) (h i)).some)))

end ModuleComparison

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

/-! Ext via the positive algebra presentation. -/

open BigradedComplex OAI.CategoryTheory.BigradedDG Function OAI.Geometry.ExoticSphere.JetBounds

variable {I K : Type} {C : PositiveCategory I} {B : Morita.IndexedCategory K} {f : I → K}

lemma HomologyIso.single {i j : I} {V W : Cochain} (e : HomologyIso V W) (s : SimplePairing i j V) :
    SimplePairing i j W := by
  obtain ⟨m, b⟩ := e
  constructor
  · intro n
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := b.surjective x
    obtain ⟨y, rfl⟩ := b.surjective y
    exact congrArg _ ((s.1 n).allEq x y)
  · intro h
    obtain ⟨x, w, n, a⟩ := s.2 h
    refine ⟨m x, m.map_degree w, fun p => n (b.injective (p.trans (map_zero _).symm)), ?_⟩
    intro y
    obtain ⟨y, rfl⟩ := b.surjective y
    obtain ⟨c, rfl⟩ := a y
    exact ⟨c, map_smul ..⟩

variable (F : Morita.QuasiFunctor C.dg B f)

lemma rightModule_homologyIso (r : Morita.RightAdjoint F) (i j) :
    HomologyIso (B.homComplex (f i) j) (r.bimodule.c j i) :=
  ⟨.atRight (r.bimodule.pairLeft ..) (r.generator_gr i), (r.generator_corepresentable i).bij j⟩

def dualModel
    (ff : F.FullyFaithful) (gen : B.bundled.Generates f)
    (s : I → K) (h : ∀ i j, SimplePairing i j (B.homComplex (f i) (s j))) :
    ResolutionModel C (B.restrict s) :=
  let r := F.rightAdjointData
  let e := r.bimodule.rightUnit.symm
  ModuleComparison.resolutionComparison _ s r.bimodule.barHProjective
    (r.rowAction_quasiIso ff gen r.bimodule.barHProjective e)
    (fun i j => ((rightModule_homologyIso F r j (s i)).trans ⟨e.cohomMap, e.bijective ..⟩).single
        (h j i))

def dualPresentation
    (ff : F.FullyFaithful) (gen : B.bundled.Generates f)
    (s : I → K) (h : ∀ i j, SimplePairing i j (B.homComplex (f i) (s j))) :
    CochainPresentation C (B.restrict s) :=
  (dualModel F ff gen s h).cochainPresentation fun _ => base_barResolution _

variable {A : Morita.IndexedCategory I}

abbrev dualCategory (a : KoszulAmbient A) := a.hull.category.underlying.restrict a.simple

namespace HomologyModel

lemma finite (g : HomologyModel C A) (a : KoszulAmbient A) (i j : I) : Finite (C.A i j) := by
  obtain ⟨n, f, h⟩ := a.finite_homs j i
  have : Module.Finite ℂ (C.A i j →₀ ℂ) :=
    .of_injective (f.comp (g.r i j).coordinates) (h.comp (g.r i j).bij.injective)
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ))

def pathPresentation (g : HomologyModel C A) (a : KoszulAmbient A) :
    PathPresentation C (dualCategory a) :=
  letI := a.finite_objects
  letI := g.finite a
  (dualPresentation (g.fromGraded.compose a.hull.inclusion)
      (g.fromGraded_ff.compose a.hull.fullyFaithful) a.hull.generates a.simple
      a.simple_pairing).pathPresentation
    (fun i j => a.koszul i j)

end HomologyModel

lemma quadratic_corner (a : KoszulAmbient A) (e : K ↪ I) (r : Morita.QuasiFunctor B A e)
    (ff : r.FullyFaithful) (b : HochschildModel B) :
    DiagonalSupport b.hochschild ∧ Injects (diagonal b.hochschild 1)
      (ComplementTraces (dualCategory a) (Set.range e)) := by
  obtain ⟨_, ⟨g⟩⟩ := koszulAmbient_homologyModel a
  have iso := (g.corner e r ff).hochschild_homologyIso b
  constructor
  · intro d _ w n
    obtain ⟨_, h, k⟩ := iso.pull w n
    exact secure_part (e := e) (g.pureHH a) (g.parityGrading a) h k
  · exact injects_trans (iso.diag_inj _) ((g.pathPresentation a).into_traces (g.parityGrading a) e
        (g.pureHH a))

end

end OAI.Algebra.Graded.KoszulDuality
