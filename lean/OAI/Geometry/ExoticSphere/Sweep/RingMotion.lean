import OAI.Geometry.DifferentialTopology.PositiveDeterminant
import OAI.Geometry.ExoticSphere.Sweep.FramedRings
import OAI.Geometry.Skein.WeightedSamples
import OAI.Geometry.Skein.WeightedTangle.Plots

/-!
Connect constant framed rings of the same handedness through a smooth family.
-/

/-! Motion of `FramedRing` wires. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin)

open Skein.PhasedTangle Skein.WeightedTangle
namespace FramedRing

/-! ## Connection -/

private lemma smooth_join {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (o : IsOpen U) {x y : E} (j : JoinedIn U x y) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ f 0 = x ∧ f 1 = y ∧ ∀ t, f t ∈ U := by
  obtain ⟨p, hp⟩ := j
  obtain ⟨δ, hδ, d⟩ := (isCompact_range p.continuous).exists_thickening_subset_open o
    (by rintro _ ⟨t, rfl⟩; exact hp t)
  let K (t : ℝ) := Metric.ball (p.extend t) δ ∩
    {z | t = 0 → z = x} ∩ {z | t = 1 → z = y}
  have cv (a : Prop) (u : E) : Convex ℝ {z | a → z = u} := by
    by_cases h : a
    · simp [h]
    · simpa [h] using (convex_univ : Convex ℝ (univ : Set E))
  have hK t : Convex ℝ (K t) :=
    ((convex_ball _ _).inter (cv ..)).inter (cv ..)
  have ev (t a : ℝ) : ∀ᶠ b in 𝓝 t, b = a → t = a := by
    by_cases h : t = a
    · exact .of_forall fun _ _ => h
    exact (eventually_ne_nhds h).mono fun _ g e => (g e).elim
  have loc t : ∃ c, ∀ᶠ b in 𝓝 t, c ∈ K b := by
    refine ⟨p.extend t, ?_⟩
    filter_upwards [p.continuous_extend.continuousAt (Metric.ball_mem_nhds (p.extend t) hδ),
        ev t 0, ev t 1] with b db e f
    exact ⟨⟨Metric.mem_ball'.mpr db, fun h => by rw [e h, p.extend_zero]⟩,
      fun h => by rw [f h, p.extend_one]⟩
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ)
    (n := ⊤) hK loc
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, (hf 0).1.2 rfl, (hf 1).2 rfl, fun t => ?_⟩
  exact d (Metric.mem_thickening_iff.mpr
    ⟨_, by rw [← p.extend_range]; exact mem_range_self t, (hf t).1.1⟩)

/-- Smooth frame-matrix path. -/
structure Arc (g h : FramedRing) where
  p : ℝ → Skein.Euclidean 2
  q : ℝ → Skein.Euclidean 2
  p_smooth : ContDiff ℝ ∞ p
  q_smooth : ContDiff ℝ ∞ q
  p_zero : p 0 = g.p
  p_one : p 1 = h.p
  q_zero : q 0 = g.q
  q_one : q 1 = h.q
  valid : ∀ t, p t 0 * q t 1 - p t 1 * q t 0 ≠ 0

variable {g h : FramedRing}

private lemma positive_arc (a : 0 < g.det) (b : 0 < h.det) : Nonempty (Arc g h) := by
  obtain ⟨f, d, x, y, v⟩ :=
    smooth_join (isOpen_lt continuous_const ContinuousLinearMap.continuous_det)
    ((DifferentialTopology.PositiveDeterminant.posDetJoinedToOne _ g.mat (mat_det g ▸ a)).trans
      (DifferentialTopology.PositiveDeterminant.posDetJoinedToOne _ h.mat (mat_det h ▸ b)).symm)
  refine ⟨⟨fun t => f t (e 0), fun t => f t (e 1), d.clm_apply contDiff_const,
        d.clm_apply contDiff_const,
    by rw [x,mat_zero], by rw [y,mat_zero], by rw [x,mat_one], by rw [y,mat_one], fun t => ?_⟩⟩
  rw [← det_cols]
  exact (show 0 < (f t).det from v t).ne'

lemma arc (s : 0 < g.det * h.det) : Nonempty (Arc g h) := by
  rcases mul_pos_iff.mp s with ⟨a,b⟩|⟨a,b⟩
  · exact positive_arc a b
  let v (g : FramedRing) := {g with p := g.q, q := g.p}
  have d (g : FramedRing) (a : g.det < 0) : 0 < (v g).det := by
    dsimp [det, v] at *
    linarith
  obtain ⟨c⟩ := positive_arc (d _ a) (d _ b)
  refine ⟨⟨c.q, c.p, c.q_smooth, c.p_smooth, c.q_zero, c.q_one, c.p_zero, c.p_one,
        fun t e => c.valid t ?_⟩⟩
  linarith

structure SmoothFamily {P : Topology.Prism} (k : P → FramedRing) : Prop where
  x : PlotVal R (fun i => (k i).x)
  s : PlotVal R (fun i => (k i).s)
  p : PlotVal (TangleCategory.Euclidean 2) (fun i => (k i).p)
  q : PlotVal (TangleCategory.Euclidean 2) (fun i => (k i).q)

variable {P : Topology.Prism} {k : P → FramedRing}

lemma SmoothFamily.of_smooth {g : P.E → FramedRing}
    (x : ContDiff ℝ ∞ (fun i => (g i).x)) (s : ContDiff ℝ ∞ (fun i => (g i).s))
    (p : ContDiff ℝ ∞ (fun i => (g i).p)) (q : ContDiff ℝ ∞ (fun i => (g i).q)) :
    SmoothFamily (fun i : P => g i.val) :=
  ⟨PlotVal.of_coord _ (fun _ => smoothAt_id.post _ x _),
   PlotVal.of_coord _ (fun _ => smoothAt_id.post _ s _),
   PlotVal.of_coord _ (fun _ => smoothAt_id.post _ p _),
   PlotVal.of_coord _ (fun _ => smoothAt_id.post _ q _)⟩

lemma val_movingExterior {n : ℕ} {N : OpenManifold n} {f : P → N.X} (a : PlotVal N f) :
    ∀ᶠ s in Topology.AffinePlot.cover P.s, ∀ ρ : P.E → s.v, Retracts ρ → ∀ i ∈ s.v,
      SmoothGermWithin (vec P.E) N (fun i => f (s.i (ρ i))) s.v i := by
  let K : Set (P × R.X) := univ ×ˢ {0}
  have : CompactSpace P.Points := isCompact_iff_compactSpace.mp P.cell.compact
  have cp : IsCompact K := isCompact_univ.prod isCompact_singleton
  have patch := PlotAt.assembled (A := R) (B := N) (f := fun i _ => f i) cp
    (fun _ _ => a.use)
  filter_upwards [patch] with s d ρ r i hi
  have h := (d (s.i ⟨i, hi⟩, 0) ⟨trivial, rfl⟩).smoothGermOn hi ρ r
  exact h.comp (A := vec P.E) (B := (vec P.E).prod R) (t := Prod.fst ⁻¹' s.v)
    (f := fun y => (y, (0 : ℝ))) (x := i) (s := s.v)
    (smoothAt_id.pair (smoothAt_const (B := R) (0 : ℝ))).smoothGermWithin hi self_mem_nhdsWithin

lemma SmoothFamily.movingExterior (w : SmoothFamily k) :
    ∀ᶠ s in Topology.AffinePlot.cover P.s, ∀ ρ : P.E → s.v, Retracts ρ →
      FramedRing.RegularFamily (vec P.E) s.v (fun i => k (s.i (ρ i))) := by
  filter_upwards [val_movingExterior w.x, val_movingExterior w.s, val_movingExterior w.p,
      val_movingExterior w.q]
    with _ x s p q ρ r using ⟨x ρ r, s ρ r, p ρ r, q ρ r⟩

variable {n : ℕ} {B : OpenManifold n} {S : Set B.X} {N : Manifold.Collars.CollaredPiece 2}

/-- Compact families make proper families with empty boundary. -/
lemma properFamily_emptyBoundary {w : B.X → Frame N.inside.toOpenManifold}
    (a : CompactFamily B N.inside.toOpenManifold S w) :
    ProperFamily B N S (fun _ => BoundaryFrame (emptyBoundary N)) w := by
  obtain ⟨f, K, c, h⟩ := a
  obtain ⟨d, hd⟩ := N.avoid c
  have : T2Space N.bd.X := N.orientedBoundary.hausdorff
  refine ⟨constant_spot _, f, ⟨_, c.image N.interiorInclusion_embedding.continuous,
    fun _ hp => image_mono (h _ hp)⟩, d, ?_⟩
  rintro p hp ⟨x, t⟩ ht
  have e : w p (N.body.innerCollar (x, t)) = 0 :=
    by_contradiction fun ne => (hd _ (h p hp ne)).not_ge
      ((N.interiorDepth_innerCollar x t).trans_le ht.le)
  rw [emptyTangle_boundaryFrame]
  exact pullFrame_mono (b' := 0) e

def objectOfRegularFrame {w : Frame N.inside.toOpenManifold}
    (h : Skein.FramedCurve.CompactFraming N.inside.toOpenManifold w) :
    DecoratedTangle (emptyBoundary N) :=
  let a := properFamily_emptyBoundary (N := N) (B := R) (S := univ) (w := fun _ => w)
    ⟨fun _ _ => (h.frameRegularity _).family, _, h.compact, fun _ _ => Subset.rfl⟩
  unphasedDecoratedTangle _ (ofRegularFrameAt h.frameRegularity
    (by obtain ⟨d, k⟩ := a.collar; exact ⟨d, k 0 trivial⟩)
    (by obtain ⟨K,c,k⟩ := a.compact; exact ⟨K,c,k 0 trivial⟩))

lemma Annular.regular (a : g.Annular) : Skein.FramedCurve.CompactFraming A g.annularFrame :=
  ⟨fun z => (((RegularFamily.const (P := R) (K := univ) g).annularFamily (fun _ _ => a))
        (0, z) trivial).slice trivial,
    a.supp.symm ▸ isCompact_range ((continuous_id.prodMk continuous_const).prodMk continuous_const)⟩

def Annular.act (a : g.Annular) : DecoratedTangle (emptyBoundary ann.cylinder) :=
  objectOfRegularFrame a.regular

lemma SmoothFamily.annularWire (w : SmoothFamily k) (a : ∀ i, (k i).Annular) :
    DecoratedTanglePlot (fun i => (a i).act) := by
  unfold DecoratedTanglePlot
  filter_upwards [w.movingExterior] with s h ρ r
  exact DecoratedTangleFamilyOn.of_unphased (properFamily_emptyBoundary
      ((h ρ r).annularCompact s.cell.compact (fun _ _ => a _)))

/-! ## Straight travel with frame adjustment -/

namespace Arc

variable (l : Arc g h)

def run (t : ℝ) : FramedRing :=
  ⟨(1-t)*g.x + t*h.x, (1-t)*g.s + t*h.s, l.p t, l.q t⟩

lemma run_zero : l.run 0 = g := by
  simp [run, l.p_zero, l.q_zero]

lemma run_one : l.run 1 = h := by
  simp [run, l.p_one, l.q_one]

private lemma in_band {x y t : ℝ} (a : x ∈ Band) (b : y ∈ Band) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1-t)*x + t*y ∈ Band :=
  convex_Ioo _ _ a b (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

lemma annular (a : g.Annular) (b : h.Annular) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (l.run t).Annular :=
  ⟨in_band a.x b.x ht, in_band a.s b.s ht, l.valid t⟩

lemma smoothFamily : SmoothFamily (fun t : Topology.Prism.interval => l.run t.val) := by
  have r (x y : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => (1-t)*x + t*y) := by fun_prop
  exact SmoothFamily.of_smooth (P := Topology.Prism.interval) (g := l.run) (r ..)
    (r ..) l.p_smooth l.q_smooth

end Arc

end FramedRing
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
