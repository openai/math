import OAI.Geometry.ExoticSphere.VertexCharge.PhaseShift
import OAI.Geometry.Manifold.Collars.OrientedCuts
import OAI.Geometry.Skein.GaugeShifts
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
Smooth compression of spatial placements compares the corresponding actions and gives a
decomposition by phase shifts.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle CylinderMovie FramedFamily
  OAI.CategoryTheory.BigradedDG
open Function _root_.CategoryTheory

attribute [local instance] DGCat.relativeDK

variable {S : PhasePair} (l : S.PhaseDecomposition) (R : S.Reflection)

include l in
lemma PhasePair.PhaseDecomposition.orbit_wire (s : PhasedSite .lifted)
    (v : NoCompactInteriorComponent s.piece) :
    EnhancedSewing.PhaseDecomposition (R.drop s) := by
  intro x y I _ u hu
  let r (i : I) := delta (decoratedTangle y) (decoratedTangle (u i).toTangle) rfl
  let p i := (r i).cohomologyClass
  have h (i : I) : ExoticSphere.VertexCharge.PhaseShift y (u i).toTangle (p i) :=
    ⟨rfl, (r i).cohomologyClass_rep⟩
  have b : Bijective p := by
    refine ⟨fun i j e => (hu (u i)).unique
      (((h i).drifts_compare (h i)).mpr rfl)
      (((h i).drifts_compare (h j)).mpr e), fun a => ?_⟩
    obtain ⟨w, hw⟩ := ExoticSphere.VertexCharge.PhaseShift.dipping y a
    obtain ⟨i, hi⟩ := (hu w).exists
    exact ⟨i, ((hw.drifts_compare (h i)).mp hi).symm⟩
  apply LinearAlgebra.DirectSumPresentation.bijective
  have e (i : I) :
      ((R.drop s).mapCohomology (i := x) (i' := (u i).toTangle)).toLinearMap =
        S.forgetPhaseH (decoratedTangle x) (decoratedTangle (u i).toTangle) := by
    exact DFunLike.ext _ _ (Morita.toQuasiFunctor_cohomology (toFun (S.lower s)) x (u i).toTangle)
  simp_rw [e]
  exact l.lifts_orbit v (decoratedTangle x) (decoratedTangle y) (fun i => decoratedTangle
      (u i).toTangle) (fun i => rfl) b

variable {h : PhaseMode} {F : GlobalDiagram h} {M N L : Manifold.Collars.CollaredPiece 2}
variable {P : Topology.Prism} {b : Background h M} {c : Background h N} (s : IsLocal F)

include s in
lemma IsLocal.ho_sample_constant (b : Background h M) (p q : P) :
    ho (SpatialAlgebra.sample F (constantFamily P b) p) = ho (SpatialAlgebra.sample F (constantFamily P b) q) := by
  have := ((DGCat.weakEq_dk _).mpr (s.extendConstant b P)).isIso
  erw [← cancel_epi (ho (SpatialAlgebra.extendConstant F b P)), ← ho_comp, ← ho_comp,
    extendConstant_sample, extendConstant_sample]

include s in
lemma IsLocal.ho_push_constant {f : P → PhasedTangle.Unary b c}
    (w : InsertionPlot f) (p q : P) :
    ho (push F (f p)) = ho (push F (f q)) := by
  have := ((DGCat.weakEq_dk _).mpr (s.sample (constantFamily P b) p)).isIso
  let g : SpatialAlgebra.Unary (constantFamily P b) (constantFamily P c) := plainOperationFamily f w
  have e (t : P) : ho (SpatialAlgebra.sample F (constantFamily P b) t) ≫ ho (push F (f t)) =
      ho (fiberUnary F g) ≫ ho (SpatialAlgebra.sample F (constantFamily P c) t) := by
    rw [← ho_comp, ← ho_comp]
    exact congrArg ho (sample_push F g t)
  erw [← cancel_epi (ho (SpatialAlgebra.sample F (constantFamily P b) p)), e,
    s.ho_sample_constant b p q, e, s.ho_sample_constant c p q]

namespace Compress

abbrev background (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) := site (nil h M)

def embedEmpty (h : PhaseMode) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    PhasedTangle.Unary (background h M) (background h N) :=
  PhasedTangle.phasedUnary (emptyInsertions.one h M N e)

abbrev vacuum (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :
    DecoratedTangle (background h M) :=
  decoratedTangle emptyTangle

lemma placement_vacuum (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    applyUnary (embedEmpty h e) (vacuum h M) = vacuum h N :=
  congrArg decoratedTangle (emptyInsertions.unary_empty h M N e)

lemma lay_refl (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :
    embedEmpty h (.refl M.inside) = selfOp (background h M) :=
  Insertion.insertionSample_ext rfl (fun _ => vacuum h M) (placement_vacuum _)

lemma lay_thenP (h : PhaseMode) (e : Manifold.Collars.OrientedEmbedding L.inside M.inside)
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    embedEmpty h (e.comp f) = nest (embedEmpty h f) (embedEmpty h e) := by
  refine Insertion.insertionSample_ext ?_ (fun _ => vacuum h L) ?_
  · funext ⟨⟩; rw [nest_e]; rfl
  change applyUnary _ _ = applyUnary _ _
  rw [nest_applyUnary, placement_vacuum, placement_vacuum, placement_vacuum]

open Manifold.Gluing Manifold.Cutting

def SmoothFamily (k : ℝ → Manifold.Collars.OrientedEmbedding M.inside N.inside) : Prop :=
  ((vec ℝ).prod M.inside.toOpenManifold).atlas.SmoothMap N.inside.atlas
    (fun z => (k z.1).f z.2)

lemma path_wide {k : ℝ → Manifold.Collars.OrientedEmbedding M.inside N.inside}
    (hk : SmoothFamily k) :
    InsertionPlot (fun t : Topology.Prism.interval => embedEmpty h (k t)) := by
  have w : PlacesFamilyOn (vec ℝ) unitInterval k :=
    fun z _ => (smoothAt_of_global hk z).smoothGermWithin
  exact (emptyUnary_family h w).family.plot

include s in
lemma path_id {k : ℝ → Manifold.Collars.OrientedEmbedding M.inside M.inside} (hk : SmoothFamily k)
    (e : (k 0).f = id) :
    ho (push F (embedEmpty h (k 1))) = 𝟙 _ := by
  have := s.ho_push_constant (path_wide hk)
    (1 : unitInterval) (0 : unitInterval)

  refine this.trans ?_
  change ho (push F (embedEmpty h (k 0))) = _
  rw [show k 0 = .refl M.inside from Manifold.Collars.OrientedEmbedding.ext_fun e, lay_refl,
      push_self, ho_id]

lemma restrict_soft (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    {k : ℝ → Manifold.Collars.OrientedEmbedding N.inside N.inside} (hk : SmoothFamily k)
    (g : ℝ → Manifold.Collars.OrientedEmbedding M.inside M.inside)
    (w : ∀ t x, e.f ((g t).f x) = (k t).f (e.f x)) :
    SmoothFamily g := by
  intro z
  refine SmoothStructure.contMDiffAt_cancel_left (e.preservesOrientation.regular _) e.inj ?_
  erw [show e.f ∘ (fun z : ℝ × _ => (g z.1).f z.2) =
    (fun z => (k z.1).f z.2) ∘ (fun z => (z.1, e.f z.2)) from funext fun _ => w _ _]
  have a : SmoothAt ((vec ℝ).prod M.inside.toOpenManifold) ((vec ℝ).prod N.inside.toOpenManifold)
      (fun z => (z.1, e.f z.2)) z :=
    smoothAt_fst.pair ((LocalDiffeoAt.smoothAt (e.preservesOrientation.regular _)).comp smoothAt_snd)
  exact (hk _).comp z a.atPoint

include s in
lemma compress (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) (he : e.Compresses) :
    DGCat.DKEquivalence (push F (embedEmpty h e)) := by
  obtain ⟨k, k0, hk, hke, last⟩ := he
  change SmoothFamily k at hk
  let f := e.factorIn (k 1) last
  let g t := e.factorIn (e.comp (k t)) (by
    rintro _ ⟨x, rfl⟩
    exact hke t ⟨x, rfl⟩)

  have gf (t) (x) : e.f ((g t).f x) = (k t).f (e.f x) :=
    e.factorIn_f (e.comp (k t)) _ x
  have fe : f.comp e = k 1 :=
    Manifold.Collars.OrientedEmbedding.ext_fun (funext (e.factorIn_f _ _))
  have ef : e.comp f = g 1 :=
    Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => e.inj
      ((e.factorIn_f (k 1) last _).trans (gf 1 x).symm))
  have g0 : (g 0).f = id :=
    funext fun x => e.inj ((gf 0 x).trans (congrFun k0 _))
  have : IsIso (ho (push F (embedEmpty h e))) := by
    refine ⟨ho (push F (embedEmpty h f)), ?_, ?_⟩
    · rw [← ho_comp, ← push_nest, ← lay_thenP, ef]
      exact path_id s (restrict_soft e hk g gf) g0
    · rw [← ho_comp, ← push_nest, ← lay_thenP, fe]
      exact path_id s hk k0
  exact DGCat.dk_sat _

end Compress

include l in
lemma PhasePair.PhaseDecomposition.gaugeDecomposition : R.GaugeDecomposition where
  orbit a := l.orbit_wire R a
  compress h M N e he := by
    let p := emptyInsertions.one h M N e
    let u := SpatialAlgebra.phasedUnary (S.globalDiagram h) p
    have w : WeakEq u := by
      rw [← WeakEq.left (WeakEq.iso (enterPhasedFiber _ _)), phasedUnary_enter]
      exact WeakEq.comp (WeakEq.iso _) (Compress.compress (S.isLocal h) e he)
    exact (DGCat.qff_iff_quasiFunctor _).mp (((DGCat.weakEq_dk _).mp w).1)

end

end OAI.Geometry.Skein.SpatialAlgebra
