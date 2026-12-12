import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.ExoticSphere.PageResolution.DiagramSlab

/-!
Evaluations of page generators specify the classes used in resolving a stack.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Skein.FramedCurve
open Pages.PlanarCurves Manifold.PlanarMulticurve

open Diagram Manifold.PlanarIsotopy Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
variable (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)

abbrev phasedPageColor (n : ℕ) := Skein.TangleOperad.Color.ofBoundary (phasedPage n)

open Classical in

def evaluateDiagram (n : ℕ) (a : SlabDiagram) :
    Skein.ResolutionCube.GradedFamily (pageCategory H R n) :=
  if h : a.s ⊆ region n
    then g.normalizedValues (phasedPageColor n) 0 ((diagramChart n).link a h)
    else fun _ => ∅

variable {n : ℕ}

lemma evaluateDiagram_eq {a : SlabDiagram} (h : a.s ⊆ region n) :
    evaluateDiagram F g n a = g.normalizedValues (phasedPageColor n) 0
      ((diagramChart n).link a h) :=
  dite_eq_left h

lemma evaluateDiagram_cut {a : Fin 3 → SlabDiagram}
    (t : CrossingIn (productOrientation Manifold.Orientation.complexOrientation) (region n) a) :
    Skein.ResolutionCube.CrossingTriangle (evaluateDiagram F g n (a 0))
      (evaluateDiagram F g n (a 1)) (evaluateDiagram F g n (a 2)) := by
  rw [evaluateDiagram_eq F g (t.in_set 0), evaluateDiagram_eq F g (t.in_set 1),
      evaluateDiagram_eq F g (t.in_set 2)]
  exact g.cross (phasedPageColor n) _ ((diagramChart n).cut t).cut

lemma evaluateDiagram_flux {a a' : SlabDiagram} (s : MotionIn (region n) a a') :
    evaluateDiagram F g n a = evaluateDiagram F g n a' := by
  rw [evaluateDiagram_eq F g s.start, evaluateDiagram_eq F g s.stop]
  exact g.move _ _ ((diagramChart n).move s).isotopic

variable {γ η : Set ℂ}

private local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
private local instance : T2Space (ComplexPlane.prod Skein.FramedFamily.R).X :=
  inferInstanceAs (T2Space (ℂ × ℝ))

def stackedLayers (p : Multicurve n γ) (q : Multicurve n η) : SlabDiagram :=
  ((contours p).layer (-1)).union ((contours q).layer 1) <|
    Set.disjoint_left.mpr fun _ a b => (by norm_num : (-1 : ℝ) ≠ 1)
      (Eq.trans (Eq.symm a.2) b.2)

lemma stackedLayers_in (p : Multicurve n γ) (q : Multicurve n η) :
    (stackedLayers p q).s ⊆ region n :=
  union_subset (fun _ hx => ⟨p.sub hx.1, trivial⟩) (fun _ hx => ⟨q.sub hx.1, trivial⟩)

structure PageEvaluations (n : ℕ) (b : CylinderOps) : Prop where
  generates : (pageCategory H R n).Generates (generator H R)
  face (i : MulticurveLabel n) : label n i.supportCurves = i.multiplicities
  evaluation_pageSummands {γ : Set ℂ} (p : Multicurve n γ) {k : ℤ} {x : pageCategory H R n} :
    x ∈ evaluateDiagram F g n (line p) k →
    ∃ i : MulticurveLabel n, label n γ = i.multiplicities ∧
      (pageCategory H R n).Thick ({generator H R i} : Set (pageCategory H R n)) x ∧
      (EssentialMulticurve n γ → ∃ d : ℤ, k = 2*d ∧
        Nonempty ((pageCategory H R n).ShiftedIso (generator H R i) x (AnnularWords.writheShift d)))
  evaluation_generator {γ : Set ℂ} (p : EssentialMulticurve n γ) (i : MulticurveLabel n) :
    label n γ = i.multiplicities → generator H R i ∈ evaluateDiagram F g n (line p.toMulticurve) 0
  evaluation_stack {γ η : Set ℂ} (p : EssentialMulticurve n γ) (q : EssentialMulticurve n η) (i j : MulticurveLabel n) :
    label n γ = i.multiplicities → label n η = j.multiplicities →
    stack H R b i j ∈ evaluateDiagram F g n (stackedLayers p.toMulticurve q.toMulticurve) 0

end PageResolution

end

end OAI.Geometry.ExoticSphere
