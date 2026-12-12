import OAI.Geometry.ExoticSphere.SlotFraming

/-!
Two parallel cores in a framed tube determine a filling. Its skein class agrees with the image of
the marked cylinder under inclusion.
-/

namespace OAI.Geometry.Skein.ParallelCorePair

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function
open Skein SeparatingCut
open ExoticSphere.Cap Isotopy.ParallelTori
open ExoticSphere.WesternCollar
open AnnularTrace
open Sector Sector.Region

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {W : Ambient} {a : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube W.X}

private def ofTube (T : FramedTube W.X) : FramedPair T.chart :=
  ⟨ExoticSphere.SlotChart.Framing.track T, fun eq => parallelPoint_ne Bool.false_ne_true
      (Subtype.ext eq)⟩

lemma combined_congr {b : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube W.X}
    (p : FramedPair a) (q : FramedPair b)
    (h : ∀ i, (p.slice i).sheet = (q.slice i).sheet) : p.sheet = q.sheet := by
  have same : p.sheet.support = q.sheet.support := by
    rw [FramedPair.support_eq_iUnion, FramedPair.support_eq_iUnion]
    exact iUnion_congr fun i => congrArg (fun s : FramedSubmanifold AmbientSpace W.X 2 => s.support)
      (h i)
  apply FramedSubmanifold.ext same
  intro x hx
  rw [FramedPair.support_eq_iUnion] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hj : x ∈ (q.slice i).sheet.support := h i ▸ hi
  exact (FramedSubmanifold.union_frame (fun i => (p.slice i).sheet) _ _ hi).trans
    ((congrArg (fun s : FramedSubmanifold AmbientSpace W.X 2 => s.frame x) (h i)).trans
      (FramedSubmanifold.union_frame (fun i => (q.slice i).sheet) _ _ hj).symm)

lemma marked_sheet_eq_combined (T : FramedTube W.X) (p : FramedPair a)
    (h : ∀ i, (p.slice i).sheet = (ExoticSphere.SlotChart.Framing.track T i).sheet) :
    (Tube.cylinder (W := W) T Tube.marked).sheet = p.sheet := by
  have e : p.sheet = (ofTube (W := W) T).sheet := combined_congr p _ h
  exact (Tube.cylinder_marked_sheet T _ (Tube.Filling.closedPair_framed T)).trans e.symm

lemma combined_support_subset (T : FramedTube W.X) (p : FramedPair a)
    (h : ∀ i, (p.slice i).sheet = (ExoticSphere.SlotChart.Framing.track T i).sheet) :
    p.sheet.support ⊆ (Tube.zone (W := W) T).freeRegion := by
  rw [FramedPair.support_eq_iUnion]
  rintro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [h i, ExoticSphere.SlotChart.Framing.track_eq_actual] at hi
  change x ∈ (T.parallelTorus (parallelPoint i)).support at hi
  rw [T.parallelTorus_support] at hi
  obtain ⟨z, rfl⟩ := hi
  refine ⟨(z, (parallelPoint i).val), ⟨trivial, Metric.mem_ball.mpr ?_⟩, rfl⟩
  rw [dist_zero_right, parallelPoint_norm]
  norm_num [Tube.radius]

def filling {A : Region W} (p : FramedPair a) (e : A.TrivialBoundary)
    (hp : p.sheet.support ⊆ A.freeRegion) :
    Region.Filling A where
  slots := []
  sheet := p.sheet
  apart := .nil
  bodies := by simp
  matchSlots := by simp
  bound := by
    rw [holes_nil, sdiff_empty, inter_eq_left.mpr (hp.trans A.freeRegion_subset)]
    exact p.isCompact_support
  collar x hx := EventuallyEq.trans (by
    filter_upwards [p.isCompact_support.isClosed.isOpen_compl.mem_nhds (show x ∉
          p.sheet.support from fun q => hx.2 (hp q))]
      with y hy using p.sheet.frame_zero_off_support y hy) (e.frame x hx).symm

lemma include_marked_eq {A : Region W} (parent : A.TrivialBoundary) (T : FramedTube W.X)
    (u : Tube.region (W := W) T ⊆ A.freeRegion) (p : FramedPair a)
    (h : ∀ i, (p.slice i).sheet = (ExoticSphere.SlotChart.Framing.track T i).sheet) :
    ExoticSphere.WesternCollar.includeFilling (W := W) TrivialBoundary.idle parent u
      (Tube.cylinder (W := W) T Tube.marked).cls =
      (filling p parent ((combined_support_subset T p h).trans
            ((Tube.zone T).freeRegion_subset.trans u))).cls := by
  let C := Tube.cylinder (W := W) T Tube.marked
  let J :=
    filling p parent ((combined_support_subset T p h).trans
        ((Tube.zone T).freeRegion_subset.trans u))
  let P := Tube.zone (W := W) T
  have z : C.sheet = p.sheet := marked_sheet_eq_combined T p h
  have inside : C.sheet.support ⊆ P.freeRegion := z.symm ▸ combined_support_subset T p h
  let K := Region.gluing_with_complement (P := P) TrivialBoundary.idle parent u
  let G := (TrivialBoundary.empty (P := A.complement P) .idle).underlying
  change K.sewUnphased C.cls G.cls = J.cls
  rw [Region.Gluing.sewUnphased_cls]
  apply Filling.respects.reparametrization (F := K.glueFilling C G) (G := J)
  refine .of_agree rfl (fun x hx => ?_)
  rcases (K.cover ▸ hx : x ∈ P.carrier ∪ (A.complement P).carrier) with hP | hA
  · rw [(K.glueFilling_left _ _ _ hP).self_of_nhds]
    exact congrArg (fun s : FramedSubmanifold AmbientSpace W.X 2 => s.frame x) z
  rw [(K.glueFilling_right _ _ _ hA).self_of_nhds]
  change 0 = p.sheet.frame x
  rw [← z, C.sheet.frame_zero_off_support x (fun q => hA.2 (inside q))]

end

end OAI.Geometry.Skein.ParallelCorePair
