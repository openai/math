import OAI.Geometry.Skein.SignedDisk.MovieMap.Homology
import OAI.Geometry.Skein.SignedDisk.MovieMap.Perturbation
import OAI.Geometry.Skein.SignedDisk.ResolutionCube

/-!
Comparison with regular end diagrams extends the signed movie map to arbitrary tangles.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square square_refl square_val)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C : OrientedBoundary} {x y z : Word A B} {X Y Z : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

lemma Tangle.degree_still (X : Tangle A B) : X.still.degree = 0 := by
  obtain ⟨Y, h, m, _⟩ := X.sharpen
  rw [← h.degree_still]
  exact congrArg Prod.fst <|
    m.degreeAndBoundary.symm.trans ((Deform.unit_r _ _).degreeAndBoundary.symm.trans (m.degreeAndBoundary_right _ .mid))

lemma Isotopy.degree_zero (m : MovieMap.Isotopy X Y) : m.toMovie.degree = 0 :=
  (congrArg Prod.fst m.degreeAndBoundary).trans X.degree_still

structure SharpPresentation (X : Tangle A B) where
  target : Tangle A B
  word : Word A B
  readsWord : ReadsWord target word
  isotopy : MovieMap.Isotopy X target
  fixesBoundary : FixesBoundary isotopy

lemma FixesBoundary.const (X : Tangle A B) : FixesBoundary (Isotopy.const X) := by
  intro t; rw [Isotopy.step_const]; exact ⟨rfl, rfl⟩

def ReadsWord.sharpPresentation (h : ReadsWord X x) : SharpPresentation X :=
  ⟨X, x, h, .const X, .const X⟩

def Tangle.sharpPresentation (X : Tangle A B) : SharpPresentation X :=
  if h : X.Sharp then h.readsWord.choose_spec.sharpPresentation
  else Classical.choice (by
    obtain ⟨Y, p, a, k⟩ := X.sharpen
    exact ⟨Y, _, p.readsWord.choose_spec, a, k⟩)

lemma ReadsWord.sharpPresentation_eq (h : ReadsWord X x) :
    X.sharpPresentation = h.sharpPresentation := by
  rw [Tangle.sharpPresentation, dite_eq_left h.sharp]
  have aux {y z} (a : ReadsWord X y) (b : ReadsWord X z) :
      a.sharpPresentation = b.sharpPresentation := by
    cases a.unique b; rfl
  exact aux ..

namespace SharpPresentation

variable (p : SharpPresentation X) (q : SharpPresentation Y) (r : SharpPresentation Z)

abbrev obj := structureData.cube p.word

local notation:65 a:66 " ;; " b:65 => Movie.cat a b AdjacentIntervals.mid

def run (m : Movie X Y) : Movie p.target q.target :=
  p.isotopy.rev.toMovie ;; m ;; q.isotopy.toMovie

lemma degreeAndBoundary (m : Movie X Y) : (p.run q m).degreeAndBoundary = m.degreeAndBoundary :=
  (p.isotopy.rev.degreeAndBoundary_right _ _).trans (q.isotopy.degreeAndBoundary_left _ _)

def eval (m : Movie X Y) : HomologyMap p.obj q.obj :=
  (RepresentsMap.some resolutionCubes p.readsWord q.readsWord (p.run q m)).choose

lemma representsMap (m : Movie X Y) : RepresentsMap resolutionCubes (p.run q m) (p.eval q m) :=
  (RepresentsMap.some resolutionCubes p.readsWord q.readsWord (p.run q m)).choose_spec

lemma eval_deform {m n} (h : Deform m n) : p.eval q m = p.eval q n :=
  ((p.representsMap q m).deform ((h.cat_const_right _ _).cat_const_left _ _)).unique
    (p.representsMap q n)

lemma eval_still : p.eval p X.still = identityMap p.obj :=
  let e : Deform (p.run p X.still) p.target.still :=
    ((Deform.unit_l p.isotopy.toMovie .mid).cat_const_left _ .mid).trans (.cancel_l p.isotopy .mid)
  ((p.representsMap p _).deform e).unique (.still p.readsWord)

private lemma assoc {W : Tangle A B}
    (m : Movie X Y) (n : Movie Y Z) (o : Movie Z W) :
    Deform ((m ;; n) ;; o) (m ;; n ;; o) := .assoc ..

lemma runs (m : Movie X Y) (n : Movie Y Z) :
    Deform (p.run q m ;; q.run r n) (p.run r (m ;; n)) := by
  have e : Deform (q.isotopy.toMovie ;; q.run r n) (n ;; r.isotopy.toMovie) :=
    (SharpPresentation.assoc ..).symm.trans
      (((Deform.cancel_r q.isotopy .mid).cat_const_right _ .mid).trans (.unit_l ..))
  exact (SharpPresentation.assoc ..).trans (((SharpPresentation.assoc ..).trans
    ((e.cat_const_left _ _).trans (SharpPresentation.assoc ..).symm)).cat_const_left _ _)

lemma eval_cat (m : Movie X Y) (n : Movie Y Z) (a : AdjacentIntervals) :
    p.eval r (m.cat n a) = q.eval r n ⋄ p.eval q m := by
  rw [p.eval_deform r (Deform.adjacentIntervals m n a .mid)]
  exact (p.representsMap r _).unique
    (((p.representsMap q m).cat (q.representsMap r n) .mid).deform (p.runs q r m n))

end SharpPresentation

lemma Isotopy.step_rev (m : MovieMap.Isotopy X Y) (t : ℝ) :
    m.rev.step t = m.step (mix 1 (-1) t) :=
  m.steps.step_segmentIsotopy 1 (-1) t

lemma Isotopy.rev_const (X : Tangle A B) : (const X).rev = const X :=
  Isotopy.unique (fun _ => by rw [step_rev, step_const, step_const])

lemma ReadsWord.representsMap (p : ReadsWord X x) (q : ReadsWord Y y) (m : Movie X Y) :
    RepresentsMap resolutionCubes m (p.sharpPresentation.eval q.sharpPresentation m) := by
  apply (p.sharpPresentation.representsMap q.sharpPresentation m).deform
  change Deform ((Isotopy.const X).rev.toMovie.cat (m.cat Y.still _) _) m
  rw [Isotopy.rev_const]
  exact (Deform.unit_l ..).trans (.unit_r ..)

abbrev Tangle.formalComplex (X : Tangle A B) := X.sharpPresentation.obj

def Movie.formalMap (m : Movie X Y) : HomologyMap X.formalComplex Y.formalComplex :=
  X.sharpPresentation.eval Y.sharpPresentation m

lemma Movie.gr (m : Movie X Y) : Morita.Homogeneous (0, m.degree) m.formalMap := by
  rw [← show (X.sharpPresentation.run Y.sharpPresentation m).degree = m.degree from
    congrArg Prod.fst (X.sharpPresentation.degreeAndBoundary Y.sharpPresentation m)]
  exact (X.sharpPresentation.representsMap Y.sharpPresentation m).representsLocalMap.homogeneous

lemma Movie.homogeneousInDegreeZero (m : Movie X Y) :
    HomogeneousInDegreeZero m.formalMap := ⟨_, m.gr⟩

lemma Movie.pivot (m : Movie X Y) (h : m.BoundaryDetermined) :
    structureData.read.pivot _ _ m.formalMap = 1 :=
  (X.sharpPresentation.representsMap Y.sharpPresentation m).representsLocalMap.pivot_one
    (show (X.sharpPresentation.run Y.sharpPresentation
          m).degreeAndBoundary.2 from (X.sharpPresentation.degreeAndBoundary Y.sharpPresentation
          m).symm ▸ h)

lemma Deform.formalMap {m n : Movie X Y} (h : Deform m n) : m.formalMap = n.formalMap :=
  X.sharpPresentation.eval_deform Y.sharpPresentation h

lemma Tangle.formalMap_still (X : Tangle A B) : X.still.formalMap = identityMap X.formalComplex :=
  X.sharpPresentation.eval_still

lemma Movie.formalMap_cat (m : Movie X Y) (n : Movie Y Z) (a : AdjacentIntervals) :
    (m.cat n a).formalMap = n.formalMap ⋄ m.formalMap :=
  X.sharpPresentation.eval_cat Y.sharpPresentation Z.sharpPresentation m n a

lemma Isotopy.gr_zero (m : MovieMap.Isotopy X Y) : Morita.Homogeneous 0 m.formalMap := by
  have h := m.gr; rw [m.degree_zero] at h; exact h

def Isotopy.formalIso (m : MovieMap.Isotopy X Y) : HomologyIso X.formalComplex Y.formalComplex where
  val := m.formalMap
  inv := m.rev.formalMap
  degree := m.gr_zero
  inv_degree := m.rev.gr_zero
  inverse_laws :=
    ⟨(Movie.formalMap_cat _ _ .mid).symm.trans
        ((Deform.cancel_l m .mid).formalMap.trans (Tangle.formalMap_still _)),
     (Movie.formalMap_cat _ _ .mid).symm.trans
        ((Deform.cancel_r m .mid).formalMap.trans (Tangle.formalMap_still _))⟩

lemma Isotopy.homologyIso_const (X : Tangle A B) :
    (const X).formalIso = identityIso X.formalComplex :=
  Morita.CohomologyIso.unique X.formalMap_still

lemma Isotopy.homologyIso_rev (m : MovieMap.Isotopy X Y) : m.rev.formalIso = m.formalIso.symm :=
  Morita.CohomologyIso.unique rfl

def isoOfEq {u v : S} (e : u = v) : S.Iso u v :=
  e ▸ Morita.CohomologyIso.refl S.underlying u

lemma ReadsWord.code (p : ReadsWord X x) : X.sharpPresentation.word = x :=
  congrArg SharpPresentation.word p.sharpPresentation_eq

/-- Identify sharp word cube to canonical face. Just transport. -/
def ReadsWord.diagramIso (p : ReadsWord X x) : HomologyIso (structureData.cube x) X.formalComplex :=
  isoOfEq (congrArg structureData.cube p.code.symm)

lemma ReadsWord.square (p : ReadsWord X x) (q : ReadsWord Y y) (m : Movie X Y)
    (f : HomologyMap (structureData.cube x) (structureData.cube y)) :
    RepresentsMap resolutionCubes m f ↔ Square p.diagramIso q.diagramIso f m.formalMap := by
  have aux (s : SharpPresentation X) (t : SharpPresentation Y) (e : p.sharpPresentation = s)
      (d : q.sharpPresentation = t) :
      RepresentsMap resolutionCubes m f ↔ Square
        (isoOfEq (congrArg SharpPresentation.obj e)) (isoOfEq (congrArg SharpPresentation.obj d)) f (s.eval t m) := by
    subst s t
    exact (show RepresentsMap resolutionCubes m f ↔ f = p.sharpPresentation.eval q.sharpPresentation
        m from
      ⟨fun h => h.unique (p.representsMap q m), fun e => e.symm ▸ p.representsMap q m⟩).trans
      (square_refl ..).symm
  exact aux _ _ p.sharpPresentation_eq.symm q.sharpPresentation_eq.symm

lemma ReadsWord.keep (p : ReadsWord X x) (q : ReadsWord Y x) (m : MovieMap.Isotopy X Y)
    (h : ∀ t, (m.step t).Sharp) :
    p.diagramIso.trans m.formalIso = q.diagramIso :=
  (square_val p.diagramIso q.diagramIso (identityIso _) m.formalIso |>.mp
    ((p.square ..).mp (RepresentsMap.isotopy m h p))).symm.trans
      (OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_trans _)

def Tangle.IsFamily.flow {X : J → Tangle A B} (p : Tangle.IsFamily X) (i j : J) :
    HomologyIso (X i).formalComplex (X j).formalComplex :=
  (p.segmentIsotopy i j).formalIso

lemma Tangle.IsFamily.flow_here {X : J → Tangle A B} (p : Tangle.IsFamily X) (i : J) :
    p.flow i i = identityIso (X i).formalComplex := by
  rw [flow, p.segmentIsotopy_self, Isotopy.homologyIso_const]

lemma Tangle.IsFamily.flow_trans {X : J → Tangle A B} (p : Tangle.IsFamily X) (i j k : J) :
    (p.flow i j).trans (p.flow j k) = p.flow i k :=
  Morita.CohomologyIso.unique ((Movie.formalMap_cat ..).symm.trans (Deform.deform_cat_segmentIsotopy p i j k .mid).formalMap)

lemma Movie.IsFamily.square {X Y : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)}
    (p : Movie.IsFamily m) (i j : J) :
    Square (p.bot.flow i j) (p.top.flow i j) (m i).formalMap (m j).formalMap :=
  (Movie.formalMap_cat ..).symm.trans
    ((Deform.square p i j .mid .mid).symm.formalMap.trans (Movie.formalMap_cat ..))

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
