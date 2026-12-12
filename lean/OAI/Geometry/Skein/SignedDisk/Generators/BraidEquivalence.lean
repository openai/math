import OAI.Geometry.Skein.SignedDisk.Generators.Braids
import OAI.Geometry.Skein.SignedDisk.Generators.MinimalMovie
import OAI.Geometry.Skein.SignedDisk.Generators.Winding

/-!
Stacking a braid transports planar representatives and their matrix calculations between web
sectors.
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

lemma face_strand (p : Boundary) :
    Nonempty (HomologyIso p.strand.formalComplex (unitComplex .formal _)) :=
  tangleValue_adapter (s := p.orderedEnds rfl) (t := p.orderedEnds rfl)
    (BoundaryConnector.strand p) .formal

lemma IsBraid.stackInvertible (H : GeneratorLayouts) {X : MovieMap.BasedTangle p q}
    (b : Generators.IsBraid X) :
    StackInvertible X.formalComplex :=
  ⟨(reverseTangle X).formalComplex,
    ⟨(H.stackIso ..).trans
      (b.right.some.isotopy.formalIso.trans (face_strand _).some)⟩,
    ⟨(H.stackIso ..).trans
      (b.left.some.isotopy.formalIso.trans (face_strand _).some)⟩⟩

lemma stackInvertible_braidWord (H : GeneratorLayouts) {x : Word A B} (k : BraidWord x) :
    StackInvertible (structureData.cube x) := by
  obtain ⟨s, _⟩ := planarFeet_orderedEnds A
  obtain ⟨t, _⟩ := planarFeet_orderedEnds B
  obtain ⟨X, n, b⟩ := realize_isBraid s t x k
  exact (b.stackInvertible H).turn n.diagramIso.symm

def array_flatBoundary
    (n : (ResolutionCube.rowModel.degree p.boundary).charge ≠
        (ResolutionCube.rowModel.degree q.boundary).charge) :
    GeneratingFamily p q where
  Index := Empty
  finite_index := inferInstance
  tangle i := i.elim
  formal i := i.elim
  special i := i.elim
  scalar i := i.elim
  gen := GeneratedByCones.line_complete (fun x => (n x.balanced).elim)
  gen_special := GeneratedByCones.line_complete (fun x => (n x.balanced).elim)
  span i := i.elim
  surj i := i.elim

namespace GeneratorLayouts

variable (H : GeneratorLayouts)
include H

lemma nonempty_generatingFamily_of_degree_eq
    (e : ResolutionCube.rowModel.degree p.boundary = ResolutionCube.rowModel.degree r.boundary)
    (f : ResolutionCube.rowModel.degree q.boundary = ResolutionCube.rowModel.degree s.boundary)
    (x : Nonempty (GeneratingFamily p q)) : Nonempty (GeneratingFamily r s) := by
  obtain ⟨_, w⟩ := exists_braid_of_degree_eq e.symm
  obtain ⟨_, m⟩ := exists_braid_of_degree_eq f
  exact H.east_array (m.stackInvertible H) (H.west_array (w.stackInvertible H) x)

theorem array_test
    (base : ∀ q : Boundary, PlanarFeet q → ConstantBoundaryColor true q.boundary →
      Nonempty (GeneratingFamily .empty q))
    (p q : Boundary) : Nonempty (GeneratingFamily p q) := by
  refine H.array_from_empty_left ?_ p q
  intro r s n
  have e :
      ResolutionCube.rowModel.degree r.boundary = ResolutionCube.rowModel.degree
        Boundary.empty.boundary := by
    have f : r.boundary = Boundary.empty.boundary := direction_injective
      (List.length_eq_zero_iff.mp ((direction_length _).trans n))
    rw [f]
  by_cases m : (ResolutionCube.rowModel.degree r.boundary).charge = (ResolutionCube.rowModel.degree s.boundary).charge
  · rw [e] at m
    obtain ⟨A, h, l⟩ := constantBoundaryColor_any _ m.symm true
    obtain ⟨t, k⟩ := planarFeet_orderedEnds A
    exact H.nonempty_generatingFamily_of_degree_eq e.symm (q := t.boundary) l (base _ k h)
  · exact ⟨array_flatBoundary m⟩

end GeneratorLayouts

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

abbrev OrderedBoundaryWeb (p q : Boundary) := BoundaryWeb p.boundary q.boundary

structure PlanarRepresentative (p q : Boundary) (x : OrderedBoundaryWeb p q) where
  rod : MovieMap.BasedTangle p q
  planarFramed : PlanarFramed rod.toTangle
  representsColorings : RepresentsColorings rod.toTangle x
  chart : HomologyIso (webObject .formal x) rod.formalComplex

section

variable {x y z : Web a b}

abbrev classOnWeb :
    (WebCategory .formal a b).homComplex x y ≃ₗ[ℂ] HomologyMap (webObject .formal x)
      (webObject .formal y) :=
  homologyEquiv (S := webModel a b)

def matrixClass {j : ℤ} {f : x.Matrix y} (m : IsPolynomialAt j f) :=
  classOnWeb (ResolutionCube.matrixClass .formal m)

lemma classOnWeb_holds (f : (WebCategory .formal a b).homComplex x y) :
    Represents (inclusionMap f) (classOnWeb f) :=
  ⟨d_web (S := webModel a b) _, rfl⟩

lemma matrixClass_one : Generators.matrixClass x.one_inDegree = identityMap (webObject .formal x) :=
  homologyEquiv_e (S := webModel a b) ..

lemma matrixClass_mul {i j : ℤ} {f : x.Matrix y} {g : y.Matrix z}
    (m : IsPolynomialAt i f) (n : IsPolynomialAt j g) :
    Generators.matrixClass (m.mul n) = Generators.matrixClass n ⋄ Generators.matrixClass m := by
  unfold Generators.matrixClass
  rw [← ResolutionCube.matrixClass_mul]
  exact homologyEquiv_mul (S := webModel a b) ..

lemma matrixClass_zero (j : ℤ) :
    Generators.matrixClass (x := x) (y := y) (isPolynomialAt_zero _ _ j) = 0 := by
  have h : ResolutionCube.matrixClass (x := x) (x' := y) .formal (isPolynomialAt_zero _ _ j) = 0 :=
    homClass_zero (S := webModel a b) ..
  rw [Generators.matrixClass, h, map_zero]

lemma matrixClass_smul {i} {f : x.Matrix y} (m : IsPolynomialAt i f) (c : ℂ) :
    Generators.matrixClass (m.smul c) = c • Generators.matrixClass m := by
  have h :
      ResolutionCube.matrixClass .formal (m.smul c) = c • ResolutionCube.matrixClass .formal m :=
    homClass_smul (S := webModel a b) ..
  rw [Generators.matrixClass, h, map_smul]; rfl

lemma matrixClass_exists {f : HomologyMap (webObject .formal x) (webObject .formal y)}
    {i} (g : CategoryTheory.BigradedDG.Morita.Homogeneous (qDegree i) f) :
    ∃ (F : x.Matrix y) (m : IsPolynomialAt i F), Generators.matrixClass m = f := by
  obtain ⟨u, l, h⟩ := rep_homogeneous g
  obtain ⟨v, rfl⟩ := inclusionMap_bij.surjective u
  obtain ⟨F, m, e⟩ :
      ∃ (F : x.Matrix y) (m : IsPolynomialAt i F), ResolutionCube.matrixClass .formal m = v :=
    homClass_of_qDegree (S := webModel a b) ((homogeneous_inclusionMap_iff _).mp l)
  exact ⟨F, m, by rw [Generators.matrixClass, e]; exact (classOnWeb_holds v).unique h⟩

end

private lemma square_smul {x x' y y' : S} {p : S.Iso x x'} {q : S.Iso y y'}
    {f g} (h : Square p q f g) (c : ℂ) :
    Square p q (c • f) (c • g) :=
  (OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.transportHom_eq ..).mp (by rw [map_smul, h.transportHom])

namespace PlanarRepresentative

variable {x y z : OrderedBoundaryWeb p q}

def RealizesMatrix (U : PlanarRepresentative p q x) (W : PlanarRepresentative p q y) (j : ℤ)
    (F : x.Matrix y) :
    Prop :=
  ∃ (m : IsPolynomialAt j F) (c : ℂ) (v : BasedMovie U.rod W.rod),
    Square U.chart W.chart (Generators.matrixClass m) (c • v.formalMap)

variable {U : PlanarRepresentative p q x} {W : PlanarRepresentative p q y}
  {Z : PlanarRepresentative p q z}

lemma realizesMatrix_boundaryDetermined (v : BasedMovie U.rod W.rod) (b : v.BoundaryDetermined) :
    ∃ F, F ≠ 0 ∧ U.RealizesMatrix W v.degree F := by
  obtain ⟨f, h⟩ := (U.chart.transportHom_bijective W.chart).surjective v.formalMap
  have k := (OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.transportHom_eq ..).mp h
  obtain ⟨F, m, rfl⟩ := matrixClass_exists (k.symm.degree v.gr)
  refine ⟨F, ?_, m, 1, v, by rw [one_smul]; exact k⟩
  rintro rfl
  have t := v.pivot b
  rw [← h, matrixClass_zero, map_zero, map_zero] at t
  exact zero_ne_one t

lemma realizesMatrix_one (U : PlanarRepresentative p q x) : U.RealizesMatrix U 0 1 :=
  ⟨x.one_inDegree, 1, U.rod.still, by rw [matrixClass_one, stationary_map, one_smul]; exact .one _⟩

variable {i j : ℤ} {F : x.Matrix y} {G : y.Matrix z}

lemma RealizesMatrix.smul (h : U.RealizesMatrix W i F) (c : ℂ) : U.RealizesMatrix W i (c • F) := by
  obtain ⟨m, d, v, h⟩ := h
  exact ⟨m.smul c, c*d, v, by rw [matrixClass_smul, mul_smul]; exact square_smul h c⟩

lemma RealizesMatrix.mul (g : W.RealizesMatrix Z j G) (f : U.RealizesMatrix W i F) :
    U.RealizesMatrix Z (j+i) (G * F) := by
  obtain ⟨m, c, v, h⟩ := f
  obtain ⟨n, d, w, k⟩ := g
  refine ⟨m.mul n, c*d, v.cat w .mid, ?_⟩
  have t := k.mul h
  rw [map_smul, map_smul, LinearMap.smul_apply] at t
  rw [Generators.matrixClass_mul, show (v.cat w .mid).formalMap =
      w.formalMap ⋄ v.formalMap from v.formalMap_cat _ _, mul_smul]
  exact t

lemma RealizesMatrix.shares (h : U.RealizesMatrix W i F) (m : IsPolynomialAt i F) :
    U.chart.transportHom W.chart (Generators.matrixClass m) ∈ movieSpan U.rod W.rod := by
  obtain ⟨_, _, _, h⟩ := h
  rw [h.transportHom]
  exact Submodule.smul_mem _ _ (map_mem_span _)

def via (U : PlanarRepresentative p q x) (e : WebIso x y) : PlanarRepresentative p q y where
  rod := U.rod
  planarFramed := U.planarFramed
  representsColorings := U.representsColorings.via e
  chart := (label .formal e).iso.symm.trans U.chart

lemma realizesMatrix_via (U : PlanarRepresentative p q x) (e : WebIso x y) :
    U.RealizesMatrix (U.via e) 0 e.mat ∧ (U.via e).RealizesMatrix U 0 e.symm.mat := by
  constructor
  · refine ⟨e.inDegree, 1, U.rod.still, ?_⟩
    rw [stationary_map, one_smul]
    change Square _ _ (label .formal e).iso.val _
    rw [Square]
    change (U.chart.val ⋄ (label .formal e).iso.inv) ⋄ _ =
      (OrderedBoundaryCategory _ p q).one _ ⋄ U.chart.val
    rw [CategoryTheory.BigradedDG.Morita.cohomComp_assoc, OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.inv_val,
        CategoryTheory.BigradedDG.Morita.cohomComp_id,
        CategoryTheory.BigradedDG.Morita.id_cohomComp]
  · refine ⟨e.symm.inDegree, 1, U.rod.still, ?_⟩
    rw [stationary_map, one_smul]
    change Square _ _ (label .formal e).iso.inv _
    rw [Square]
    exact (CategoryTheory.BigradedDG.Morita.id_cohomComp _).symm

private lemma pair_smul {U' : CategoryTheory.BigradedDG.Morita.BundledCategory}
    (D : S.tensorProduct T ⥤₀ U') {x y : S} {u v : T}
    (c d : ℂ) (f : S.cohomology x y) (g : T.cohomology u v) :
    StrictFunctor.mapCohomology₂ D (c • f) (d • g) = (c*d) • StrictFunctor.mapCohomology₂ D f
      g := by
  unfold StrictFunctor.mapCohomology₂
  simp only [map_smul, LinearMap.smul_apply, mul_smul, smul_comm c d]

def stack (U : PlanarRepresentative p q x) {w : OrderedBoundaryWeb q r} (V : PlanarRepresentative q r w)
    (H : GeneratorLayouts) : PlanarRepresentative p r (x.stack w) where
  rod := U.rod.stack V.rod .mid
  planarFramed := U.planarFramed.stack V.planarFramed (U.rod.meets V.rod) _
  representsColorings := U.representsColorings.stack V.representsColorings (U.rod.meets V.rod)
  chart := (componentIso₂ (stackBase .formal) x w).iso.trans
    ((stackIsos U.chart V.chart).trans (H.stackIso U.rod V.rod))

lemma RealizesMatrix.stack (H : GeneratorLayouts) {w w' : OrderedBoundaryWeb q r}
    {V : PlanarRepresentative q r w} {N : PlanarRepresentative q r w'} {G : w.Matrix w'}
    (f : U.RealizesMatrix W i F) (g : V.RealizesMatrix N j G) :
    (U.stack V H).RealizesMatrix (W.stack N H) (i+j) (stackMatrix F G) := by
  obtain ⟨m, c, u, h⟩ := f
  obtain ⟨n, d, v, k⟩ := g
  refine ⟨stackMatrix_inDegree m n, c*d, u.stack v .mid, ?_⟩
  have last := stackMaps_square h k
  unfold stackMaps at last
  rw [pair_smul] at last
  refine Square.trans ?_ (last.trans (square_smul (H.stackIso_sq u v) _))
  apply wire_square _ _ (classOnWeb_holds _) (stackMaps_holds (classOnWeb_holds _)
      (classOnWeb_holds _))
  rw [← stackBase_matrixClass]
  exact componentIso₂_map (stackBase .formal) _ _

lemma degree_join (p r : Boundary) :
    ResolutionCube.rowModel.degree (p.join r .mid).boundary =
      ResolutionCube.rowModel.degree p.boundary + ResolutionCube.rowModel.degree r.boundary :=
  degree_both ..

private def mixes (H : GeneratorLayouts) (u : MovieMap.BasedTangle p q)
    (v : MovieMap.BasedTangle r s) :
    HomologyIso (ResolutionCube.juxtapose (degree_join ..) (degree_join ..) u.formalComplex
        v.formalComplex) (u.join v .mid).formalComplex :=
  H.sideIso u v

private lemma mixes_sq (H : GeneratorLayouts) {u u' : MovieMap.BasedTangle p q}
    {v v' : MovieMap.BasedTangle r s}
    (m : BasedMovie u u') (n : BasedMovie v v') :
    Square (mixes H u v) (mixes H u' v')
      (sideMaps (degree_join ..) (degree_join ..) m.formalMap n.formalMap) (m.join n .mid).formalMap :=
  H.sideIso_sq m n

def juxtapose (U : PlanarRepresentative p q x) {w : OrderedBoundaryWeb r s} (V : PlanarRepresentative r s w)
    (H : GeneratorLayouts) : PlanarRepresentative (p.join r .mid) (q.join s .mid)
      (x.side w (degree_join ..) (degree_join ..)) where
  rod := U.rod.join V.rod .mid
  planarFramed := U.planarFramed.join V.planarFramed
  representsColorings := U.representsColorings.join V.representsColorings .mid _ _
  chart := (componentIso₂ (sideBase (degree_join ..) (degree_join ..) .formal) x w).iso.trans
    ((sideIsos _ _ U.chart V.chart).trans (mixes H U.rod V.rod))

private lemma y_matrixClass {a₁ b₁ a₂ b₂ a b : BoundaryDegree} {x y : Web a₁ b₁} {z w : Web a₂ b₂}
    {F : x.Matrix y} {G : z.Matrix w}
    (l : a = a₁+a₂) (r : b = b₁+b₂)
    (m : IsPolynomialAt i F) (n : IsPolynomialAt j G) :
    Square (componentIso₂ (sideBase l r .formal) x z).iso
      (componentIso₂ (sideBase l r .formal) y w).iso
      (Generators.matrixClass (sideMatrix_inDegree l r m n))
        (sideMaps l r (Generators.matrixClass m) (Generators.matrixClass n)) := by
  apply wire_square _ _ (classOnWeb_holds _) (sideMaps_holds _ _ (classOnWeb_holds _)
      (classOnWeb_holds _))
  rw [← sideBase_matrixClass]
  exact componentIso₂_map (sideBase ..) _ _

lemma RealizesMatrix.juxtapose (H : GeneratorLayouts) {w w' : OrderedBoundaryWeb r s}
    {V : PlanarRepresentative r s w} {N : PlanarRepresentative r s w'} {G : w.Matrix w'}
    (f : U.RealizesMatrix W i F) (g : V.RealizesMatrix N j G) :
    (U.juxtapose V H).RealizesMatrix (W.juxtapose N H) (i+j)
      (sideMatrix (degree_join ..) (degree_join ..) j F G) := by
  obtain ⟨m, c, u, h⟩ := f
  obtain ⟨n, d, v, k⟩ := g
  refine ⟨sideMatrix_inDegree _ _ m n, c*d, u.join v .mid, ?_⟩
  have last := sideMaps_square (degree_join ..) (degree_join ..) h k
  unfold sideMaps at last
  rw [pair_smul] at last
  exact (y_matrixClass _ _ m n).trans (last.trans (square_smul (mixes_sq H u v) _))

def throughTangle (l : PlanarFeet p) : PlanarRepresentative p p (WebSector.through _) where
  rod := p.strand
  planarFramed := by rw [← connector_self]; exact l.ad l _
  representsColorings := representsColorings_via (BoundaryConnector.strand _).via
  chart := (face_strand _).some.symm

lemma thin (l : PlanarFeet p) (r : PlanarFeet q) (h : CircleFree x) (t : AdmitsOrientation _ _ x) :
    Nonempty (PlanarRepresentative p q x) := by
  obtain ⟨X, f, g⟩ := draw p q l r x h t
  exact ⟨⟨X, f, g, ((planar _ f.injectiveProjection).2 _ g).some.symm⟩⟩

end PlanarRepresentative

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

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam
open scoped Matrix

variable {I : Type} [Fintype I]
variable {x y : Web a b}

lemma exists_circleBasis (x y : Web a b) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (CircleBasis x y I) :=
  ⟨_, inferInstance, ⟨orbitCoordinates ..⟩⟩

def dotMatrix (f : x.BinaryColoring → Bool) : x.Matrix x :=
  Matrix.diagonal (fun t => Lee.sign (f t))

lemma dotMatrix_mul_self (f : x.BinaryColoring → Bool) :
    dotMatrix f * dotMatrix f = 1 := by
  unfold dotMatrix
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  cases f i <;> simp [Lee.sign]

namespace CircleBasis

variable (D : CircleBasis x y I)

private def indicator (s : Finset I) : Colors I :=
  fun i => decide (i ∈ s)

private lemma indicator_surj : Surjective (indicator (I := I)) := by
  intro c
  exact ⟨Finset.univ.filter (fun i => c i), by funext i; simp [indicator]⟩

def cellMatrix (s : Finset I) : x.Matrix y :=
  DiskBasis.basisMatrix D (indicator s)

def qDegree (_D : CircleBasis x y I) (s : Finset I) (n : ℕ := 0) : ℤ :=
  minDegree a b I + 2 * s.card + 4*n

private lemma span (s : Finset I) :
    DiskBasis.degree D (indicator s) = minDegree a b I + 2 * s.card := by
  have e (i) : dotDegree (indicator s i) = -1 + (if i ∈ s then 2 else 0) := by
    by_cases h : i ∈ s <;> simp [indicator, dotDegree, h]

  rw [DiskBasis.degree, Lee.degree]
  simp only [e, Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [this, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  change _ + (Fintype.card (BoundaryEnds a b) : ℤ) = _
  unfold minDegree
  ring

private lemma qDegree_eq (s : Finset I) (n : ℕ) :
    DottedBasis.degree (S := webModel a b) (x := x) (y := y) D (indicator s) n = D.qDegree s n :=
  congrArg (· + (4 * n : ℤ)) (D.span s)

variable {j : ℤ} {f : x.Matrix y}

lemma only (hf : IsPolynomialAt j f) (s : Finset I)
    (h : ∀ s' n, j = D.qDegree s' n → s' = s) :
    ∃ c : ℂ, f = c • D.cellMatrix s := by
  refine ⟨DiskBasis.coeff D (indicator s) f, (DiskBasis.sum_coeff_smul D hf.1).symm.trans ?_⟩
  exact Fintype.sum_eq_single (indicator s) (by
    intro u hu
    obtain ⟨t, rfl⟩ := indicator_surj u
    have : DiskBasis.coeff D (indicator t) f = 0 := by
      by_contra a
      obtain ⟨n, e⟩ := hf.2 I D _ a
      rw [D.span] at e
      exact hu (congrArg indicator (h t n (by unfold CircleBasis.qDegree; omega)))
    rw [this, zero_smul])

lemma low (hf : IsPolynomialAt (minDegree a b I) f) :
    ∃ c : ℂ, f = c • D.cellMatrix ∅ :=

  D.only hf ∅ (by
    intro s n e
    unfold CircleBasis.qDegree at e
    exact Finset.card_eq_zero.mp (by omega))

include D in
lemma below (hf : IsPolynomialAt j f) (l : j < minDegree a b I) : f = 0 := by
  rw [← DiskBasis.sum_coeff_smul D hf.1]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  obtain ⟨s, rfl⟩ := indicator_surj c
  have : DiskBasis.coeff D (indicator s) f = 0 := by
    by_contra a
    obtain ⟨n, e⟩ := hf.2 I D _ a
    rw [D.span] at e
    omega
  rw [this, zero_smul]

abbrev alignedColors : (I → Bool) ≃ x.diagram.CompatiblePair y.diagram Bool :=
  D.equiv Bool

private lemma cellMatrix_eq (s : Finset I) (u : I → Bool) :
    D.cellMatrix s (D.alignedColors u).target (D.alignedColors u).source =
      boundaryFactor (D.alignedColors u).source.L * monomial (indicator s) u := by
  have k := DiskBasis.boundaryFactor_mul_normalizedEntries D (D.cellMatrix s) u
  rw [cellMatrix, DiskBasis.normalizedEntries_basisMatrix] at k
  exact k.symm

lemma cellMatrix_ne (s : Finset I) {i : x.BinaryColoring} {j : y.BinaryColoring} (h : SameEnds i j) :
    D.cellMatrix s j i ≠ 0 := by
  obtain ⟨u, e⟩ := D.alignedColors.surjective ⟨i, j, h.1, h.2⟩
  have k := D.cellMatrix_eq s u
  rw [e] at k
  change D.cellMatrix s j i = _ at k
  rw [k]
  refine mul_ne_zero (boundaryFactor_ne_zero _) (Finset.prod_ne_zero_iff.mpr ?_)
  intro l _
  cases indicator s l <;> cases u l <;>
    simp [factor, leeRoot, Lee.sign]

private lemma scale_insert (s : Finset I) {k} (h : k ∉ s) (u : I → Bool) :
    monomial (indicator (insert k s)) u = Lee.sign (u k) * monomial (indicator s) u := by
  unfold monomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ← mul_assoc]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl ?_)
  · simp [factor, indicator, h, div_eq_mul_inv]
  · intro i hi
    simp [indicator, (Finset.mem_erase.mp hi).1]

lemma insert_eq (s : Finset I) {k} (h : k ∉ s) (v : y.BinaryColoring → Bool)
    (r : ∀ u, v (D.alignedColors u).target = u k) :
    D.cellMatrix (insert k s) = dotMatrix v * D.cellMatrix s := by
  have hit (u : I → Bool) :
      D.cellMatrix (insert k s) (D.alignedColors u).target (D.alignedColors u).source =
      (dotMatrix v * D.cellMatrix s) (D.alignedColors u).target (D.alignedColors u).source := by
    rw [dotMatrix, Matrix.diagonal_mul, r, cellMatrix_eq, cellMatrix_eq, scale_insert s h]
    ring
  ext j i
  by_cases g : SameEnds i j
  · obtain ⟨u, e⟩ := D.alignedColors.surjective ⟨i, j, g.1, g.2⟩
    have k := hit u
    rw [e] at k
    exact k
  · rw [dotMatrix, Matrix.diagonal_mul, cellMatrix, cellMatrix,
      DiskBasis.basisMatrix_mem_weighted _ _ _ _ g, DiskBasis.basisMatrix_mem_weighted _ _ _ _ g, mul_zero]

end CircleBasis

def targetColor (x : Web a b) (l : ℕ) (s : x.BinaryColoring) : Bool :=
  (rightBoundary s)[l]?.getD false

lemma west_nil (e : a.size = 0) (s : x.BinaryColoring) : leftBoundary s = [] :=
  List.length_eq_zero_iff.mp ((leftBoundary_length _).trans e)

lemma east_nil (e : b.size = 0) (s : x.BinaryColoring) : rightBoundary s = [] :=
  List.length_eq_zero_iff.mp ((rightBoundary_length _).trans e)

namespace CircleBasis

variable (D : CircleBasis x y I)

omit [Fintype I] in
lemma slot {l : ℕ} (h : l < b.size) :
    ∃ k, ∀ u, targetColor y l (D.alignedColors u).target = u k := by
  have bnd : l < (rightBoundary (D.equiv I id).target).length := by rwa [rightBoundary_length]
  refine ⟨(rightBoundary (D.equiv I id).target)[l], fun u => ?_⟩
  have e : (D.alignedColors u).target = Coloring.recolor u (D.equiv I id).target :=
    congrArg CompatiblePair.target (Lee.ColoringSystem.NaturalEquiv.natural D u id)
  rw [targetColor, e, rightBoundary_colorMap, List.getElem?_map, List.getElem?_eq_getElem bnd]
  rfl

omit [Fintype I] in
lemma east_inj (e : a.size = 0) (hx : CircleFree x) (hy : CircleFree y) {u v : I → Bool}
    (h : ∀ l, l < b.size → targetColor y l (D.alignedColors u).target = targetColor y l
        (D.alignedColors v).target) :
    u = v := by
  have eq :
      rightBoundary (D.alignedColors u).target = rightBoundary (D.alignedColors v).target := by
    refine List.ext_getElem (by rw [rightBoundary_length, rightBoundary_length]) ?_
    intro i p q
    simpa [targetColor, List.getElem?_eq_getElem p, List.getElem?_eq_getElem q]
      using h i (by rwa [rightBoundary_length] at p)

  have t := hy ((WebSector.aligned_iff ..).mpr ⟨(west_nil e _).trans (west_nil e _).symm, eq⟩)
  refine D.alignedColors.injective (CompatiblePair.ext_of_eq (hx ⟨?_, ?_⟩) t)
  · rw [(D.alignedColors u).left_eq, (D.alignedColors v).left_eq, t]
  · rw [(D.alignedColors u).right_eq, (D.alignedColors v).right_eq, t]

omit [Fintype I] in
lemma slot_hit (e : a.size = 0) (hx : CircleFree x) (hy : CircleFree y) (k : I) :
    ∃ l, l < b.size ∧ ∀ u, targetColor y l (D.alignedColors u).target = u k := by
  by_contra g
  have t : (fun i => decide (i = k)) = (fun _ => false) := by
    apply D.east_inj e hx hy
    intro l h
    obtain ⟨j, eq⟩ := D.slot h
    rw [eq, eq]
    exact decide_eq_false (fun t => g ⟨l, h, t ▸ eq⟩)
  simpa using congrFun t k

end CircleBasis

namespace PlanarRepresentative

variable {x y : OrderedBoundaryWeb p q} (D : CircleBasis x y I)
variable (U : PlanarRepresentative p q x) (W : PlanarRepresentative p q y)

lemma realizesMatrix_disk (hp : p.boundary.n = 0) :
    U.RealizesMatrix W (minDegree (ResolutionCube.rowModel.degree p.boundary)
        (ResolutionCube.rowModel.degree q.boundary) I) (D.cellMatrix ∅) := by
  obtain ⟨m, b, e⟩ :=
    circleBasis hp U.planarFramed W.planarFramed U.representsColorings W.representsColorings D
  obtain ⟨f, n, h⟩ := realizesMatrix_boundaryDetermined (U := U) (W := W) m b
  rw [e] at h
  obtain ⟨c, rfl⟩ := D.low h.choose
  have k : c ≠ 0 := by rintro rfl; exact n (zero_smul ..)
  simpa [inv_smul_smul₀ k] using h.smul c⁻¹

def RealizesFootDots : Prop :=
  ∀ l, l < (ResolutionCube.rowModel.degree q.boundary).size → U.RealizesMatrix U 2
    (dotMatrix (targetColor x l))

def RealizesParameter : Prop :=
  U.RealizesMatrix U 4 1

lemma realizesMatrix_all (hp : p.boundary.n = 0)
    (hx : CircleFree x) (hy : CircleFree y) (hw : W.RealizesFootDots) (ht : W.RealizesParameter)
    (s : Finset I) (n : ℕ) :
    U.RealizesMatrix W (D.qDegree s n) (D.cellMatrix s) := by
  induction n with
  | zero =>
    induction s using Finset.induction_on with
    | empty => simpa [CircleBasis.qDegree] using realizesMatrix_disk D U W hp
    | @insert k s h ih =>
      obtain ⟨l, lt, w⟩ := D.slot_hit ((boundary_size ..).trans hp) hx hy k
      rw [D.insert_eq s h _ w, show D.qDegree (insert k s) 0 = 2 + D.qDegree s 0 by
        unfold CircleBasis.qDegree; rw [Finset.card_insert_of_notMem h]; omega]
      exact (hw _ lt).mul ih
  | succ n ih =>
    rw [show D.qDegree s (n+1) = 4 + D.qDegree s n by unfold CircleBasis.qDegree; omega]
    simpa using RealizesMatrix.mul ht ih

lemma top (hp : p.boundary.n = 0)
    (hx : CircleFree x) (hy : CircleFree y) (hw : W.RealizesFootDots) (ht : W.RealizesParameter) :
    movieSpan U.rod W.rod = ⊤ := by
  obtain ⟨I, _, ⟨D⟩⟩ := exists_circleBasis x y
  apply eq_top_iff.mpr
  intro f hf; clear hf
  obtain ⟨g, rfl⟩ := (U.chart.transportHom_bijective W.chart).surjective f
  obtain ⟨v, rfl⟩ := classOnWeb.surjective g

  have h :=
    (DottedBasis.span (S := webModel ..) (x := x) (y := y) D (DottedBasis.formal _)
        (show v ∈ (⊤ : Submodule ℂ _) from trivial))
  induction h using Submodule.span_induction with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih =>
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _ ih
  | mem v h =>
    obtain ⟨⟨c, n⟩, rfl⟩ := h
    obtain ⟨s, rfl⟩ := CircleBasis.indicator_surj c
    have k := realizesMatrix_all D U W hp hx hy hw ht s n
    rw [← D.qDegree_eq] at k
    exact k.shares (DottedBasis.inDegree_cell ..)

end PlanarRepresentative

end

end OAI.Geometry.Skein.SignedDisk.Generators
