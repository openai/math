import OAI.Geometry.Skein.BallGerm.ReplacementRelations
import OAI.Geometry.Skein.CylinderMovie.Generation
import OAI.Geometry.Skein.CylinderMovie.TraceSquares
import OAI.Geometry.Skein.PhaseExtension.StraighteningEnds

/-!
Local evaluations compatible on overlaps extend to the cylinder skein module and respect its
relations.
-/

namespace OAI.Geometry.Skein.CylinderMovie

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Manifold.TransverseHeight
  BallGerm CylinderAlgebra CylinderAlgebra.TotalArrow

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {x y z : DecoratedTangle b} {p q : DecoratedTangle c} {l m u : OpenUnit}
variable {A : CylinderAlgebra h} {S : Domain h}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable [HasMovieOperations]

lemma FiberEvaluation.transport_naturality (C : FiberEvaluation K A b)
    {x y : ℝ → DecoratedTangle b} {a : ∀ t, Movie K (x t) (y t)}
    (ha : PictureFamily R unitIntervalSet a) :
    A.pathArrow y * C.toArrow (a 0) = C.toArrow (a 1) * A.pathArrow x := by
  have m := C.motion ha.whisker
  rw [C.join, C.join, C.toArrow_trace, C.toArrow_trace, ← A.pathArrow_eq, ← A.pathArrow_eq] at m
  exact m

def CompatibleEvaluations.extend (D : CompatibleEvaluations K S A) (h : LocallyCovered S) :
    LocalExtension K S A where
  toCompatibleEvaluations := D
  shelter := h
  transport := D.evaluate_placeAlong
  transport_in_family hb _ _ _ ha := (D.fiber hb).transport_naturality ha

/-- Induction on H by generation. Only products of homogeneous arrows are needed in the
multiplication step. -/
@[elab_as_elim]
theorem induction_on_generators (d : SkeinPresentation K A) (hc : Centers S)
    (P : ∀ (x y : DecoratedTangle b), A.Hom x y → Prop)
    (a : A.Hom x y)
    (zero : ∀ x y, P x y 0)
    (add : ∀ x y a g, P x y a → P x y g → P x y (a + g))
    (smul : ∀ x y (t : ℂ) a, P x y a → P x y (t • a))
    (mul : ∀ x y z i j a g, Morita.Homogeneous i a → Morita.Homogeneous j g →
      P y z a → P x y g → P x z (a ⋄ g))
    (trace : ∀ x y (j : ObjectPath x y), P x y (A.trace j))
    (send : ∀ N (c : Background h N), S c → ∀ (F : Unary c b) p q (a : A.Hom p q),
      P _ _ (A.send F a)) :
    P x y a := by
  refine d.induction a ?_ (zero _ _) (add _ _) (smul _ _)
  intro v
  clear a
  induction hc.locallyGenerated v with
  | trace => rw [d.trace]; exact trace ..
  | localize h _ _ => rw [d.placeUnary]; exact send _ _ h ..
  | join _ _ i j => rw [d.splice]; exact mul _ _ _ _ _ _ _ (d.gr _) (d.gr _) i j
  | via m _ i => rw [d.respectsRelations.motion m]; exact i
  | order e _ i => rw [d.respectsRelations.toIsotopyAndSwapInvariant.signedPermutation e]; exact smul _ _ _ _ i

namespace CompatibleEvaluations
variable (D : CompatibleEvaluations K anywhere A)

abbrev read (a : Movie K x y) := (D.fiber trivial).value a

lemma read_placeUnary (F : Unary b c) (a : Movie K x y) :
    D.read (placeUnary F a) = A.send F (D.read a) :=
  D.tone_placeUnary trivial trivial F a

lemma read_splice (a : Movie K y z) (g : Movie K x y) :
    D.read (splice a g) = D.read a ⋄ D.read g :=
  (D.fiber trivial).value_join a g

lemma steady : IsotopyAndSwapInvariant (D.read (x := x) (y := y)) :=
  (D.fiber trivial).steady

section
variable [IsotopyAndCompression]

lemma tested_placeUnary (F : Unary b c) {a : Movie K x y}
    (t : RespectsEdits D.read a) : RespectsEdits D.read (placeUnary F a) := by
  refine respectsEdits_of ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [(placeUnary_spec F a).pins] at hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  rw [LabeledGerm.center_map]
  apply ((placeUnary_lays F K x y).respectsEditsAt_iff D.steady).mp
  rw [show D.read ∘ placeUnary F = (A.send F).toLinearMap ∘ D.read from
    funext fun a : Movie K x y => D.read_placeUnary F a]
  exact (t j.center).linear _

lemma tested_splice {a : Movie K y z} {g : Movie K x y}
    (t : RespectsEdits D.read a) (s : RespectsEdits D.read g) :
    RespectsEdits D.read (splice a g) := by
  refine respectsEdits_of ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [(splice_spec a g).pins] at hi
  rcases List.mem_append.mp hi with m|m
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp m
    rw [LabeledGerm.center_map]
    apply ((splice_laysL z g).respectsEditsAt_iff D.steady).mp
    rw [show D.read ∘ (fun a => splice a g) =
      (A.cat b).mul.flip (D.read g) ∘ D.read from
      funext fun a : Movie K y z => D.read_splice a g]
    exact (t _).linear _
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp m
    rw [LabeledGerm.center_map]
    apply ((splice_laysR a x).respectsEditsAt_iff D.steady).mp
    rw [show D.read ∘ splice a =
      (A.cat b).mul (D.read a) ∘ D.read from
      funext fun g : Movie K x y => D.read_splice a g]
    exact (s _).linear _

theorem respectsRelations (hc : Centers S)
    (base : ∀ {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}, S c →
      ∀ {x y : DecoratedTangle c}, RespectsRelations (D.read (x := x) (y := y))) :
    RespectsRelations (D.read (x := x) (y := y)) := by
  refine D.steady.respectsRelations (fun a => ?_)
  induction hc.locallyGenerated a with
  | trace j => exact respectsEdits_nil _ (j.flattenEnds.run_spec K j.flattenEnds_constantNearEnds).pins
  | localize h _ _ => exact D.tested_placeUnary _ ((base h).respectsEdits _)
  | join _ _ i j => exact D.tested_splice i j
  | via m _ i => exact i.motion D.steady m.symm
  | order e _ i => exact i.signedPermutation D.steady e.symm

end

lemma read_trace (j : ObjectPath x y) :
    D.read (j.trace K) = A.trace j :=
  (D.fiber trivial).value_trace _

variable {B : CylinderAlgebra h}

private lemma share_evaluate (d : SkeinPresentation K B) (hc : Centers S)
    (base : ∀ {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}, S c →
      ∀ {x y : DecoratedTangle c} (a : Movie K x y), Morita.Homogeneous (CylinderMovie.degree a) (D.read a))
    (a : Movie K x y) :
    ∃ i, Morita.Homogeneous i (d.movieClass a) ∧ Morita.Homogeneous i (D.read a) := by
  induction hc.locallyGenerated a with
  | trace =>
    rw [d.trace, D.read_trace]
    exact ⟨_, B.trace_gr _, A.trace_gr _⟩
  | localize h _ _ =>
    rw [d.placeUnary, D.read_placeUnary]
    exact ⟨_, (B.send _).map_degree (d.gr _), (A.send _).map_degree (base h _)⟩
  | join _ _ i j =>
    rw [d.splice, D.read_splice]
    obtain ⟨_, u, v⟩ := i
    obtain ⟨_, s, t⟩ := j
    exact ⟨_, u.mul s, v.mul t⟩
  | via m _ i =>
    rw [d.respectsRelations.motion m, D.steady.motion m]
    exact i
  | order e _ i =>
    rw [d.respectsRelations.toIsotopyAndSwapInvariant.signedPermutation e,
        D.steady.signedPermutation e]
    obtain ⟨_, u, v⟩ := i
    exact ⟨_, u.smul _, v.smul _⟩

theorem graded (d : SkeinPresentation K B) (hc : Centers S)
    (base : ∀ {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}, S c →
      ∀ {x y : DecoratedTangle c} (a : Movie K x y), Morita.Homogeneous (CylinderMovie.degree a) (D.read a))
    (hon : RespectsRelations (D.read (x := x) (y := y)))
    (a : Movie K x y) : Morita.Homogeneous (CylinderMovie.degree a) (D.read a) := by
  obtain ⟨i, r, v⟩ := D.share_evaluate d hc base a
  by_cases e : i = CylinderMovie.degree a
  · rwa [← e]
  let C := ((B.cat b).homComplex x y).coh.cx
  have h := C.proj_orthogonal i (CylinderMovie.degree a) (d.movieClass a) e
  rw [C.mem_component.mp (d.gr a), C.mem_component.mp r] at h
  have w : classOf a = 0 := d.homologyEquiv.injective (by rw [map_zero, d.class_eq, h])
  rw [← hon.lift_classOf, w, map_zero]
  exact .zero

end CompatibleEvaluations

structure HasDiskCenters (S : Domain h) : Prop where
  centers : Centers S
  connected : ∀ {M : Manifold.Collars.CollaredPiece 2} (b : Background h M), S b → PreconnectedSpace M.inside.X

variable {B : CylinderAlgebra h}

theorem admitted [IsotopyAndCompression] (f : HasDiskCenters S) (d : SkeinPresentation K A)
    (v : Evaluation K S B) :
    ∃ w : Evaluation K anywhere B,
      ∀ {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (hb : S b)
        {x y : DecoratedTangle b} (a : Movie K x y), w.value trivial a = v.value hb a := by
  obtain ⟨R, e⟩ := v.records f.connected
  let C := R.extend (Centers.locallyCovered f.centers)
  let D := C.globalEvaluations
  have t {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (hb : S b)
      {x y : DecoratedTangle b} :
      D.read (x := x) (y := y) = v.value hb := by
    funext a
    apply B.pack_inj
    rw [CompatibleEvaluations.read, FiberEvaluation.pack, C.globalEvaluations_localDiffeo
        (.basic hb)]
    exact e hb a
  have k {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b} :
      RespectsRelations (D.read (x := x) (y := y)) :=
    D.respectsRelations f.centers (by intro _ _ hb _ _; rw [t hb]; exact v.respectsRelations hb)

  refine ⟨{
    value := fun _ => D.read
    respectsRelations := fun _ => k
    gr := fun _ => D.graded d f.centers
      (by intro _ _ hb _ _ _; rw [t hb]; exact v.gr hb _) k
    splice := fun _ => D.read_splice
    trace := fun _ => D.read_trace
    placeUnary := fun _ _ => D.read_placeUnary
  }, fun hb _ _ a => congrFun (t hb) a⟩

theorem existsUnique_extension [IsotopyAndCompression] (f : HasDiskCenters S)
    (d : SkeinPresentation K A)
    (g : AlgebraMap S A B) :
    ∃! G : AlgebraMap anywhere A B, G.on S = g := by
  obtain ⟨w, e⟩ := admitted f d (g.pushEvaluation d)
  let G := w.asMap d
  have k : G.on S = g := d.map_ext (fun hb a => by
    change (w.asMap d).map trivial _ = _
    rw [w.asMap_release]
    exact e hb a)
  refine ⟨G, k, fun H h => AlgebraMap.ext ?_⟩
  intro M b x y _ a
  refine induction_on_generators d f.centers _ a ?_ ?_ ?_ ?_ ?_ ?_

  · intros; rw [map_zero, map_zero]
  · intro _ _ _ _ i j; rw [map_add, map_add, i, j]
  · intro _ _ _ _ i; rw [map_smul, map_smul, i]
  · intro _ _ _ _ _ _ _ _ _ i j; rw [H.mul, G.mul, i, j]
  · intros; rw [H.trace, G.trace]
  · intro N c hc F p q a
    rw [H.send trivial, G.send trivial]
    exact congrArg (B.send F)
      (congrArg (fun R : AlgebraMap S A B => R.map hc a) (h.trans k.symm))

namespace AlgebraMap
variable (G : AlgebraMap anywhere A B)

abbrev pass (a : A.Hom x y) : B.Hom x y := G.map trivial a

theorem forgetPhaseMovie_natural {U V : CylinderAlgebra .bare}
    (d : SkeinPresentation K A) (hc : Centers S)
    (r : PhaseForgetful A U) (s : PhaseForgetful B V)
    (F : AlgebraMap anywhere U V)
    (base : ∀ {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}, S b →
      ∀ {x y : DecoratedTangle b} (a : A.Hom x y), F.pass (r.map a) = s.map (G.pass a))
    (a : A.Hom x y) :
    F.pass (r.map a) = s.map (G.pass a) := by
  unfold pass at *
  refine induction_on_generators d hc _ a ?_ ?_ ?_ ?_ ?_ ?_
  · intros; simp only [map_zero]
  · intro _ _ _ _ i j; simp only [map_add, i, j]
  · intro _ _ _ _ i; simp only [map_smul, i]
  · intro _ _ _ _ _ _ _ _ _ i j; rw [r.mul, F.mul, G.mul, s.mul, i, j]
  · intros; rw [r.trace, F.trace, G.trace, s.trace]
  · intro N c t H x y a
    rw [r.send, G.send trivial, s.send, F.castHom_map, F.send trivial, base t]

end AlgebraMap

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.PhaseExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle
open Cone Cylinder CylinderMovie

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}

theorem diskCylinder_focus (h : PhaseMode) :
    HasDiskCenters (h := h) (fun {M} _ => M = diskCylinder) where
  centers := diskCylinder_centers h
  connected := by
    rintro M _ rfl
    exact diskCylinder_preconnected

end

end OAI.Geometry.Skein.PhaseExtension
