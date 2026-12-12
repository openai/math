import OAI.Geometry.Skein.SignedDisk.Generators.DotMovies
import OAI.Geometry.Skein.SignedDisk.Generators.Factorization
import OAI.Geometry.Skein.SignedDisk.MovieMap.CriticalLabels

/-!
Degree bounds and geometric dot movies give generating maps between planar representatives.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam
open scoped Matrix

section

variable {x y : Web a b}

private abbrev endomorphismClass (t : Base) :
    (WebCategory t a b).homComplex x y ≃ₗ[ℂ] HomologyMap (webObject t x) (webObject t y) :=
  homologyEquiv (S := webModel a b)

private lemma endomorphismClass_one (x : Web a b) (t : Base) :
    endomorphismClass t (ResolutionCube.matrixClass t x.one_inDegree) =
      identityMap (webObject t x) :=
  homologyEquiv_e (S := webModel a b) ..

private lemma endomorphismClass_gr {u : HomologyMap (webObject t x) (webObject t y)}
    {d} (g : CategoryTheory.BigradedDG.Morita.Homogeneous d u) (n : u ≠ 0) :
    ∃ (i : ℤ) (F : x.Matrix y) (m : IsPolynomialAt i F),
      d = qDegree i ∧ endomorphismClass t (ResolutionCube.matrixClass t m) = u ∧ F ≠ 0 := by
  obtain ⟨f, l, h⟩ := rep_homogeneous g
  obtain ⟨v, rfl⟩ := inclusionMap_bij.surjective f
  have w : Represents (inclusionMap v) (endomorphismClass t v) := ⟨d_web (S := webModel a b) _, rfl⟩
  have e := w.unique h
  have k : v ≠ 0 := fun z => n (by rw [← e, z, map_zero])
  obtain ⟨i, F, m, g, w⟩ :=
    (exists_homClass (S := webModel a b) ((homogeneous_inclusionMap_iff _).mp l)).resolve_left k
  change ResolutionCube.matrixClass t m = v at w
  refine ⟨i, F, m, g, by rwa [w], ?_⟩
  rintro rfl
  exact k (w.symm.trans (homClass_zero (S := webModel a b) ..))

lemma nonnegHom_thin (t : Base) (hx : CircleFree x) (hy : CircleFree y) :
    NonnegHom (webObject t x) (webObject t y) := by

  obtain ⟨I, _, ⟨D⟩⟩ := exists_circleBasis x y
  intro d f g n
  obtain ⟨i, F, m, rfl, _, k⟩ := endomorphismClass_gr g n
  refine ⟨rfl, show 0 ≤ i from le_of_not_gt fun h => k (D.below m ?_)⟩
  have := D.few hx hy
  unfold minDegree; omega

lemma gradedBrick_thin (t : Base) (hx : CircleFree x) :
    GradedBrick (webObject t x) := by
  obtain ⟨I, _, ⟨D⟩⟩ := exists_circleBasis x x
  refine ⟨?_, nonnegHom_thin _ hx hx, ?_⟩
  · have ne : ResolutionCube.matrixClass .special x.one_inDegree ≠ 0 := by
      intro h
      have m := (homClass_special (S := webModel a b) (x := x) (y := x) x.one_inDegree).mp h
      let : Nonempty x.BinaryColoring := ⟨hx.pairingEquiv.extend (fun _ => true)⟩
      exact one_ne_zero (D.below m (by rw [D.minDegree_self hx]; norm_num))
    intro h
    have z : ResolutionCube.matrixClass t x.one_inDegree = 0 :=
      (endomorphismClass t).injective (by rw [endomorphismClass_one, map_zero]; exact h)
    cases t with
    | special => exact ne z
    | formal =>
      have k :
          specialize (S := webModel a b) (ResolutionCube.matrixClass .formal x.one_inDegree) =
            ResolutionCube.matrixClass .special x.one_inDegree :=
        specialize_ofMatrix ..
      exact ne (by rw [← k, z, map_zero])
  · intro f g
    by_cases n : f = 0
    · exact ⟨0, by rw [zero_smul, n]⟩
    obtain ⟨i, F, m, e, rfl, _⟩ := endomorphismClass_gr g n
    have : i = 0 := congrArg Prod.snd e.symm
    subst i

    obtain ⟨c, eq⟩ := D.low (f := F) (by rw [D.minDegree_self hx]; exact m)
    obtain ⟨d, w⟩ := D.blank_self hx
    rw [w, smul_smul] at eq
    subst F
    use c*d
    have k : ResolutionCube.matrixClass t m = (c*d) • ResolutionCube.matrixClass t x.one_inDegree :=
      homClass_smul (S := webModel a b) ..
    rw [k, map_smul, endomorphismClass_one]

lemma StackInvertible.gradedBrick {u : WebComplexes t a b} (h : StackInvertible u) :
    GradedBrick u :=
  ((gradedBrick_thin t (through_circleFree b)).equivalenceOnHomology h.pre).turn
    (stackRightUnitIso u)

lemma IsBraid.scalar (H : GeneratorLayouts) {X : MovieMap.BasedTangle p q}
    (h : Generators.IsBraid X) :
    BrickAtBothBases X :=
  ⟨(h.stackInvertible H).gradedBrick, (h.stackInvertible H).reduce.gradedBrick⟩

private def webReductionIso (x : Web a b) :
    HomologyIso (ResolutionCube.reduce (webObject .formal x)) (webObject .special x) :=
  (baseChangeIso (S := webModel a b) x).iso

lemma seed_onto (x y : Web a b) :
    Surjective (reduceMap (u := webObject .formal x) (u' := webObject .formal y)) := by
  intro f
  obtain ⟨g, h⟩ :=
    (endomorphismClass _).surjective ((webReductionIso x).transportHom (webReductionIso y) f)
  obtain ⟨w, rfl⟩ := specialize_surj (S := webModel a b) g
  exact ⟨endomorphismClass _ w, ((webReductionIso x).transportHom_bijective
        (webReductionIso y)).injective
    ((reduction_homologyEquiv (S := webModel a b) w).trans h)⟩

lemma onto_turn {u v w z : WebComplexes .formal a b} (i : HomologyIso u w) (j : HomologyIso v z)
    (h : Surjective (reduceMap (u := u) (u' := v))) :
    Surjective (reduceMap (u := w) (u' := z)) := by

  intro f
  obtain ⟨g, rfl⟩ := ((reduceIso i).transportHom_bijective (reduceIso j)).surjective f
  obtain ⟨k, rfl⟩ := h g
  exact ⟨i.transportHom j k, (reduceMap_square (OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.transportHom_square ..)).transportHom.symm⟩

end

lemma scalar_of_turn {X : MovieMap.BasedTangle p q} {x : OrderedBoundaryWeb p q} (h : CircleFree x)
    (t : HomologyIso X.formalComplex (webObject .formal x)) : BrickAtBothBases X :=
  ⟨(gradedBrick_thin _ h).turn t.symm,
    (gradedBrick_thin _ h).turn ((reduceIso t).trans (webReductionIso x)).symm⟩

namespace PlanarRepresentative

def reductionIso {x : OrderedBoundaryWeb p q} (U : PlanarRepresentative p q x) :
    HomologyIso (webObject .special x) (ResolutionCube.reduce U.rod.formalComplex) :=
  (webReductionIso x).symm.trans (reduceIso U.chart)

abbrev Index (p q : Boundary) :=
  WebSector.Matching (ResolutionCube.rowModel.degree p.boundary)
    (ResolutionCube.rowModel.degree q.boundary)

def fixed (hp : p.boundary.n = 0) (U : ∀ i : Index p q, PlanarRepresentative p q i.web)
    (d : ∀ i, (U i).RealizesFootDots)
    (t : ∀ i, (U i).RealizesParameter) :
    GeneratingFamily p q where
  Index := Index p q
  finite_index := finite_line
  tangle i := (U i).rod
  formal i j := (nonnegHom_thin _ i.circleFree j.circleFree).turn (U i).chart (U j).chart
  special i j := (nonnegHom_thin _ i.circleFree j.circleFree).turn (U i).reductionIso (U j).reductionIso
  scalar i := scalar_of_turn i.circleFree (U i).chart.symm
  gen := GeneratedByCones.line_complete (fun i => (GeneratedByCones.start i).turnMove (U i).chart.symm)
  gen_special := GeneratedByCones.line_complete (fun i => (GeneratedByCones.start i).turnMove (U i).reductionIso.symm)

  span i j := PlanarRepresentative.top _ _ hp i.circleFree j.circleFree (d j) (t j)
  surj i j := onto_turn (U i).chart (U j).chart (seed_onto _ _)

lemma base_array (H : GeneratorLayouts) (l : PlanarFeet p) (hp : p.boundary.n = 0)
    (k : HasDotRepresentative q) (s : ConstantBoundaryColor true q.boundary) :
    Nonempty (GeneratingFamily p q) := by
  have start (i : Index p q) :=
    thin l k.planarFeet i.circleFree ((constantBoundaryColor_empty hp).admitsOrientation s i.web)
  choose U d t using fun i => exists_dot_realization H hp (start i).some k
  exact ⟨fixed hp U d t⟩

end PlanarRepresentative

theorem GeneratorLayouts.generators (H : GeneratorLayouts) (p q : Boundary) :
    Nonempty (GeneratingFamily p q) := by
  apply H.array_test
  intro v _ s
  obtain ⟨a, e, l⟩ := PlanarRepresentative.hasDotRepresentative H Boundary.empty.boundary
  obtain ⟨b, f, r⟩ := PlanarRepresentative.hasDotRepresentative H v.boundary
  exact H.nonempty_generatingFamily_of_degree_eq (congrArg _ e) (congrArg _ f)
    (PlanarRepresentative.base_array H l.planarFeet (by rw [e]; rfl) r (by rwa [f]))

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

variable {D : OrientedBoundary}

def sideComparison (a b : PlanarRescaling) (x : Tangle A B) (y : Tangle C D)
    (l : (x.place a).lower (y.place b)) :
    HomologyIso (juxtapose (degree_both ..) (degree_both ..) x.formalComplex y.formalComplex)
      ((x.place a).pair (y.place b) l).formalComplex :=
  (sideIsos _ _ (placementIso x a) (placementIso y b)).trans (sideLayout _ _ l)

lemma sideComparison_square (a b : PlanarRescaling) {x u : Tangle A B} {y v : Tangle C D}
    (m : Movie x u) (n : Movie y v)
    (l : (m.place a).lower (n.place b)) :
    Square (sideComparison a b x y l.bot) (sideComparison a b u v l.top)
      (sideMaps (degree_both ..) (degree_both ..) m.formalMap n.formalMap)
      ((m.place a).pair (n.place b) l).formalMap :=
  (sideMaps_square _ _ (m.formalMap_place a) (n.formalMap_place b)).trans
    ((m.place a).formalMap_pair _ l)

def generatorLayouts : GeneratorLayouts where
  stackIso x y := stackLayout _ _ (x.meets y) _
  stackIso_sq m n := m.toMovie.formalMap_stack n.toMovie (m.meets n) .mid
  sideIso x y :=
    sideComparison OrderedPlacements.mid.low.toPlanarRescaling OrderedPlacements.mid.high.toPlanarRescaling x.toTangle y.toTangle (x.separates y .mid)
  sideIso_sq m n :=
    sideComparison_square OrderedPlacements.mid.low.toPlanarRescaling OrderedPlacements.mid.high.toPlanarRescaling m.toMovie n.toMovie (m.separates n .mid)

theorem generators (p q : Boundary) : Nonempty (GeneratingFamily p q) :=
  generatorLayouts.generators p q

lemma scalar_small (X : MovieMap.BasedTangle p q) (x : Word p.boundary q.boundary)
    (n : ReadsWord X.toTangle x) (l : stepCount x ≤ 1) :
    BrickAtBothBases X := by
  rcases small_word l with k | ⟨s,rfl,h⟩
  · exact (isBraid_braidWord n k).scalar generatorLayouts
  obtain ⟨y, t, ⟨u⟩⟩ := small_turn h
  exact scalar_of_turn t (n.diagramIso.symm.trans u)

lemma induction_on_generators (P : ∀ {p q}, MovieMap.BasedTangle p q → Prop)
    (link : ∀ {p q} (X Y : MovieMap.BasedTangle p q), Isotopic X Y → P Y → P X)
    (stack : ∀ {p q r} (X : MovieMap.BasedTangle p q) (Y : MovieMap.BasedTangle q r)
        (Z : MovieMap.BasedTangle p r),
      Z.toTangle = X.toTangle.stack Y.toTangle (X.rhs.trans Y.lhs.symm) AdjacentIntervals.mid →
      P X → P Y → P Z)
    (pearl : ∀ {p q} (X : MovieMap.BasedTangle p q), BrickAtBothBases X → P X)
    (X : MovieMap.BasedTangle p q) : P X :=
  induction_on_steps P link (fun x y => stack x y _ rfl)
    (fun X x n l => pearl X (scalar_small X x n l)) X

end

end OAI.Geometry.Skein.SignedDisk.Generators
