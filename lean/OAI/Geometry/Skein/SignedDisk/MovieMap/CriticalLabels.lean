import OAI.Geometry.Skein.SignedDisk.MovieMap.Endpoints
import OAI.Geometry.Skein.SignedDisk.MovieMap.Naturality

/-!
Critical abscissae label the complex of a regular diagram compatibly with rescaling and
juxtaposition.
-/

open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

structure SharpTangle (A B : OrientedBoundary) where
  tangle : Tangle A B
  word : Word A B
  reads : ReadsWord tangle word

section
variable (a : Subinterval)

lemma Isotopy.step_fit (m : MovieMap.Isotopy u v) (t) :
    (m.fit a).step t = (m.step t).fit a :=
  Tangle.ext rfl

lemma Isotopy.rev_fit (m : MovieMap.Isotopy u v) : (m.fit a).rev = m.rev.fit a :=
  Isotopy.unique fun _ => by rw [step_rev,step_fit,step_fit,step_rev]

private def rescaleExtension : LayoutExtension (Tangle A B) (SharpTangle A B)
    (fun u => u.formalComplex) (fun u => (u.fit a).formalComplex) where
  forgetData i := i.tangle
  map i := i.reads.diagramIso.symm.trans (i.reads.fit resolutionCubes a).diagramIso
  Compatible {u v} f g := ∃ m : Movie u v, f = m.formalMap ∧ g = (m.fit a).formalMap
  naturality := by
    rintro i j _ _ ⟨m, rfl, rfl⟩
    obtain ⟨_, k⟩ := RepresentsMap.some resolutionCubes i.reads j.reads m
    exact ((i.reads.square j.reads ..).mp k).symm.trans
      (((i.reads.fit resolutionCubes a).square (j.reads.fit resolutionCubes a) ..).mp (k.fit a))
  composition := by
    rintro _ _ _ _ _ _ _ ⟨m, rfl, rfl⟩ ⟨n, rfl, rfl⟩
    exact ⟨m.cat n .mid, (m.formalMap_cat ..).symm,
      ((m.fit a).formalMap_cat (n.fit a) .mid).symm⟩
  fill u := by
    let m := u.sharpPresentation.isotopy
    exact ⟨⟨_, _, u.sharpPresentation.readsWord⟩, m.formalIso, (m.fit a).formalIso,
        ⟨m.toMovie, rfl, rfl⟩,

      m.rev.toMovie, rfl, congrArg (fun n => n.toMovie.formalMap) (m.rev_fit a)⟩

def rescaleIso (u : Tangle A B) (a : Subinterval) :
    HomologyIso u.formalComplex (u.fit a).formalComplex :=
  (rescaleExtension a).extend u

lemma Movie.formalMap_fit (m : Movie u v) :
    Square (rescaleIso u a) (rescaleIso v a) m.formalMap (m.fit a).formalMap :=
  (rescaleExtension a).natural ⟨m, rfl, rfl⟩

lemma Isotopy.homologyIso_fit (m : MovieMap.Isotopy u v) :
    Commutes (rescaleIso u a) (rescaleIso v a) m.formalIso (m.fit a).formalIso :=
  Commutes.via (m.formalMap_fit a)

lemma ReadsWord.diagramIso_fit (h : ReadsWord u x) :
    h.diagramIso.trans (rescaleIso u a) = (h.fit resolutionCubes a).diagramIso :=
  (congrArg h.diagramIso.trans ((rescaleExtension a).site_map ⟨_, _, h⟩)).trans
    (trans_symm_trans ..)

namespace Tangle.IsFamily

private lemma identification_fit_sharp (h : ReadsWord u x)
    {p : J → Subinterval} (d : Subinterval.plot p) (r s : J) :
    (rescaleIso u (p r)).trans
      ((u.plot_const.fit d).flow r s)
      = rescaleIso u (p s) := by
  apply (h.diagramIso.cancel_left ..).mp
  rw [← assoc, h.diagramIso_fit (p r), h.diagramIso_fit (p s)]
  exact (h.fit resolutionCubes _).keep (h.fit resolutionCubes _) ((u.plot_const.fit d).segmentIsotopy r s)
    (fun _ => by rw [step_segmentIsotopy]; exact (h.fit resolutionCubes _).sharp)

lemma identification_fit (u : Tangle A B) {p : J → Subinterval} (d : Subinterval.plot p) (r s : J) :
    (rescaleIso u (p r)).trans
      ((u.plot_const.fit d).flow r s)
      = rescaleIso u (p s) := by
  let m := u.sharpPresentation.isotopy

  have W : Commutes
      ((u.plot_const.fit d).flow r s)
      ((u.sharpPresentation.target.plot_const.fit d).flow r s)
      (m.fit (p r)).formalIso (m.fit (p s)).formalIso :=
    .via ((m.plot_const.fit d).square r s)
  apply ((m.fit (p s)).formalIso.cancel_right ..).mp
  rw [assoc, ← W.eqn, ← assoc, ← (m.homologyIso_fit (p r)).eqn,
    ← (m.homologyIso_fit (p s)).eqn, assoc,
    identification_fit_sharp u.sharpPresentation.readsWord d r s]

lemma flow_fit {u : J → Tangle A B} (h : Tangle.IsFamily u)
    {p : J → Subinterval} (d : Subinterval.plot p) (r s : J) :
    Commutes (rescaleIso (u r) (p r)) (rescaleIso (u s) (p s))
      (h.flow r s) ((h.fit d).flow r s) := by
  have G : (h.fit d).flow r s =
      ((h.segmentIsotopy r s).fit (p r)).formalIso.trans
        (((u s).plot_const.fit d).flow r s) := by
    have N : ((h.segmentIsotopy r s).fit (p r)) =
        (h.fit (Subinterval.plot_const (p r))).segmentIsotopy r s :=
      Isotopy.unique fun _ => by rw [step_segmentIsotopy,Isotopy.step_fit,step_segmentIsotopy]
    rw [N]
    exact flow_diag ((h.comp contDiff_fst).fit (d.comp contDiff_snd)) r s
  have W := ((h.segmentIsotopy r s).homologyIso_fit (p r))
  unfold Commutes flow
  change _ = (rescaleIso _ _).trans ((h.fit d).flow r s)
  rw [G, ← assoc, ← W.eqn, assoc, identification_fit (u s) d r s]

end Tangle.IsFamily
end

section
variable (a : PlanarRescaling)

lemma Isotopy.step_place (m : MovieMap.Isotopy u v) (t) :
    (m.place a).step t = (m.step t).place a :=
  Tangle.ext rfl

lemma Isotopy.rev_place (m : MovieMap.Isotopy u v) : (m.place a).rev = m.rev.place a :=
  Isotopy.unique fun _ => by rw [step_rev,step_place,step_place,step_rev]

private def placementExtension : LayoutExtension (Tangle A B) (SharpTangle A B)
    (fun u => u.formalComplex) (fun u => (u.place a).formalComplex) where
  forgetData i := i.tangle
  map i := i.reads.diagramIso.symm.trans (i.reads.place resolutionCubes a).diagramIso
  Compatible {u v} f g := ∃ m : Movie u v, f = m.formalMap ∧ g = (m.place a).formalMap
  naturality := by
    rintro i j _ _ ⟨m, rfl, rfl⟩
    obtain ⟨_, k⟩ := RepresentsMap.some resolutionCubes i.reads j.reads m
    exact ((i.reads.square j.reads ..).mp k).symm.trans
      (((i.reads.place resolutionCubes a).square (j.reads.place resolutionCubes a) ..).mp (k.place a))
  composition := by
    rintro _ _ _ _ _ _ _ ⟨m, rfl, rfl⟩ ⟨n, rfl, rfl⟩
    exact ⟨m.cat n .mid, (m.formalMap_cat ..).symm,
      ((m.place a).formalMap_cat (n.place a) .mid).symm⟩
  fill u := by
    let m := u.sharpPresentation.isotopy
    exact ⟨⟨_, _, u.sharpPresentation.readsWord⟩, m.formalIso, (m.place a).formalIso,
        ⟨m.toMovie, rfl, rfl⟩,

      m.rev.toMovie, rfl, congrArg (fun n => n.toMovie.formalMap) (m.rev_place a)⟩

def placementIso (u : Tangle A B) (a : PlanarRescaling) :
    HomologyIso u.formalComplex (u.place a).formalComplex :=
  (placementExtension a).extend u

lemma Movie.formalMap_place (m : Movie u v) :
    Square (placementIso u a) (placementIso v a) m.formalMap (m.place a).formalMap :=
  (placementExtension a).natural ⟨m, rfl, rfl⟩

lemma Isotopy.homologyIso_place (m : MovieMap.Isotopy u v) :
    Commutes (placementIso u a) (placementIso v a) m.formalIso (m.place a).formalIso :=
  Commutes.via (m.formalMap_place a)

lemma ReadsWord.diagramIso_place (h : ReadsWord u x) :
    h.diagramIso.trans (placementIso u a) = (h.place resolutionCubes a).diagramIso :=
  (congrArg h.diagramIso.trans ((placementExtension a).site_map ⟨_, _, h⟩)).trans
    (trans_symm_trans ..)

namespace Tangle.IsFamily

private lemma identification_place_sharp (h : ReadsWord u x)
    {p : J → PlanarRescaling} (d : PlanarRescaling.plot p) (r s : J) :
    (placementIso u (p r)).trans
      ((u.plot_const.place d).flow r s)
      = placementIso u (p s) := by
  apply (h.diagramIso.cancel_left ..).mp
  rw [← assoc, h.diagramIso_place (p r), h.diagramIso_place (p s)]
  exact (h.place resolutionCubes _).keep (h.place resolutionCubes _)
    ((u.plot_const.place d).segmentIsotopy r s)
    (fun _ => by rw [step_segmentIsotopy]; exact (h.place resolutionCubes _).sharp)

lemma identification_place (u : Tangle A B) {p : J → PlanarRescaling} (d : PlanarRescaling.plot p)
    (r s : J) :
    (placementIso u (p r)).trans
      ((u.plot_const.place d).flow r s)
      = placementIso u (p s) := by
  let m := u.sharpPresentation.isotopy

  have W : Commutes
      ((u.plot_const.place d).flow r s)
      ((u.sharpPresentation.target.plot_const.place d).flow r s)
      (m.place (p r)).formalIso (m.place (p s)).formalIso :=
    .via ((m.plot_const.place d).square r s)
  apply ((m.place (p s)).formalIso.cancel_right ..).mp
  rw [assoc, ← W.eqn, ← assoc, ← (m.homologyIso_place (p r)).eqn,
    ← (m.homologyIso_place (p s)).eqn, assoc,
    identification_place_sharp u.sharpPresentation.readsWord d r s]

lemma flow_place {u : J → Tangle A B} (h : Tangle.IsFamily u)
    {p : J → PlanarRescaling} (d : PlanarRescaling.plot p) (r s : J) :
    Commutes (placementIso (u r) (p r)) (placementIso (u s) (p s))
      (h.flow r s) ((h.place d).flow r s) := by
  have G : (h.place d).flow r s =
      ((h.segmentIsotopy r s).place (p r)).formalIso.trans
        (((u s).plot_const.place d).flow r s) := by
    have N : ((h.segmentIsotopy r s).place (p r)) =
        (h.place (PlanarRescaling.plot_const (p r))).segmentIsotopy r s :=
      Isotopy.unique fun _ => by rw [step_segmentIsotopy,Isotopy.step_place,step_segmentIsotopy]
    rw [N]
    exact flow_diag ((h.comp contDiff_fst).place (d.comp contDiff_snd)) r s
  have W := ((h.segmentIsotopy r s).homologyIso_place (p r))
  unfold Commutes flow
  change _ = (placementIso _ _).trans ((h.place d).flow r s)
  rw [G, ← assoc, ← W.eqn, assoc, identification_place (u s) d r s]

end Tangle.IsFamily
end

lemma via_readsWord (u : Tangle A A) (h : PreservesOrder u.field A) : ReadsWord u (.nil A) := by
  let v (t) : Ends A := ⟨_, (h t).1⟩
  have p : Ends.plot v :=
    u.tangleFamily.toBoundedFamily.restrict (view := id) contDiff_id h.transverseSlice
  have z (t) : OrderedFiber u.leaf.curve t A (v t).pts := by
    obtain ⟨f, k⟩ := (h t).1.cutSorted (h.transverseSlice t)
    rw [(v t).identify k.strictMono_y (fun i =>
      (h.transverseSlice t).mem.mp
        (show f i ∈ (curveData u.field).curve.fiber t from k.range_eq_fiber.symm ▸ mem_range_self _))]
    exact k
  constructor
  · intro t
    have g := regularFiber_params (L := u.leaf) ⟨_, _, z t⟩
    exact FramedCurve.generic_of_regular _ _ g.1 g.2
  · have b : (-1:ℝ) < 1 := by norm_num
    refine (ElementaryStrip.regularStrip ⟨⟨fun t => (v t).pts, b.ne,
      fun i => (Ends.plot.pts p i).continuous.continuousOn, fun i => ?_,
      fun t _ _ => z t⟩, b, z 1⟩).reads
    exact (z 1).range_eq_fiber.symm ▸ mem_range_self i

def unitIso (u : Tangle A A) (h : PreservesOrder u.field A) :
    HomologyIso (unitComplex .formal (boundaryDegree A)) u.formalComplex :=
  (structureData.unitIso A).iso.trans (via_readsWord u h).diagramIso

lemma Isotopy.homologyIso_wire {u v : Tangle A A} (m : MovieMap.Isotopy u v)
    (h : ∀ t, PreservesOrder (m.step t).field A) (i : PreservesOrder u.field A)
      (j : PreservesOrder v.field A) :
    (unitIso u i).trans m.formalIso = unitIso v j :=
  (assoc ..).trans (congrArg (structureData.unitIso A).iso.trans
    ((via_readsWord u i).keep (via_readsWord v j) m (fun t => (via_readsWord _ (h t)).sharp)))

lemma Tangle.IsFamily.flow_wire {u : J → Tangle A A} (h : Tangle.IsFamily u)
    (k : ∀ i, PreservesOrder (u i).field A) (r s : J) :
    (unitIso _ (k r)).trans (h.flow r s) = unitIso _ (k s) :=
  (h.segmentIsotopy r s).homologyIso_wire (fun t => by rw [step_segmentIsotopy]; exact k _) _ _

def strandIso (p : Ends A) :
    HomologyIso (unitComplex .formal (boundaryDegree A)) p.strand.formalComplex :=
  unitIso _ p.edge.via

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

lemma scan_union {U V : Set ℝ} (s : U.Finite) (t : V.Finite)
    (d : ∀ i ∈ U, ∀ j ∈ V, i < j) :
    scanOrder (U ∪ V) = scanOrder U ++ scanOrder V :=
  have p := scan_order s
  have q := scan_order t
  SortedSet.eq ⟨List.pairwise_append.mpr ⟨p.order, q.order, fun _ a _ b =>
    d _ ((p.mem _).mp a) _ ((q.mem _).mp b)⟩, by simp [p.mem,q.mem]⟩

lemma scan_length {X : FramedCurve} {g w l r} (p : ReadsStates X.curve g l r x w) :
    (scanOrder (eventSet X l r)).length = ResolutionCube.width x := by
  induction p with
  | box p =>
    cases p with
    | regularStrip f => rw [eventSet_wire f, scan_empty]; rfl
    | box f => rw [eventSet_center f, scan_singleton]; rfl
  | chain p q i j =>
    rw [eventSet_join p.ends.1 q.ends.1, scan_union (eventSet_finite p) (eventSet_finite q),
      List.length_append, i, j, width_cat]
    exact fun _ a _ b => (event_before p a).trans_le b.1.1

lemma scan_image {U : Set ℝ} (s : U.Finite) {f : ℝ → ℝ} (m : StrictMono f) :
    scanOrder (f '' U) = (scanOrder U).map f :=
  have p := scan_order s
  SortedSet.eq ⟨List.pairwise_map.mpr (p.order.imp fun h => m h), by simp [p.mem]⟩

abbrev EventLabels := ℝ → ℕ

def Subinterval.pull (a : Subinterval) (f : EventLabels) : EventLabels :=
  f ∘ a.atX

lemma Subinterval.pull_comp (a b : Subinterval) (f) :
    (a.comp b).pull f = b.pull (a.pull f) :=
  funext fun _ => congrArg f (a.comp_at _ _)

lemma Subinterval.pull_one (f) : one.pull f = f :=
  funext fun _ => congrArg f (Scale.one_at _)

def Tangle.eventLabels (u : Tangle A B) : EventLabels :=
  fun x => (scanOrder u.criticalLevels).idxOf x

abbrev Tangle.labels (u : Tangle A B) (f : EventLabels) := (scanOrder u.criticalLevels).map f

lemma ReadsWord.length (h : ReadsWord u x) (f) : (u.labels f).length = ResolutionCube.width x := by
  rw [Tangle.labels, List.length_map]; exact scan_length h.reads

lemma Tangle.Sharp.nodup (s : u.Sharp) : (u.labels u.eventLabels).Nodup :=
  List.Nodup.map_on (fun _ h _ _ => (List.idxOf_inj h).mp)
    (scan_order s.finite).order.nodup

lemma Tangle.labels_place (u : Tangle A B) (b f) :
    (u.place b).labels f = u.labels f := by rw [labels,criticalLevels_place]

lemma Tangle.Sharp.labels_fit (s : u.Sharp) (a f) :
    (u.fit a).labels f = u.labels (a.pull f) := by
  rw [labels, criticalLevels_fit, scan_image s.finite a.mono, List.map_map]
  rfl

lemma Tangle.Sharp.labels_stack {p : Tangle B C}
    (s : u.Sharp) (t : p.Sharp) (e a f) :
    (u.stack p e a).labels f = u.labels (a.left.pull f) ++ p.labels (a.right.pull f) := by
  rw [← s.labels_fit, ← t.labels_fit, labels, criticalLevels_stack,
    scan_union (s.fit _).finite (t.fit _).finite, List.map_append]
  exact fun _ i _ j =>
    (width_fit i).2.trans_le (a.gap.trans (width_fit j).1.le)

private lemma filter_select (l : List ℝ) (c : ℝ → Bool) (f : EventLabels) :
    Select (l.map c) ((l.filter c).map f) ((l.filter (!c ·)).map f) (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l h =>
    cases e : c a <;>
      simp [e]
    · exact .upperEmbedding _ h
    · exact .lowerEmbedding _ h

lemma Tangle.Sharp.labels_pair {p : Tangle C D}
    (s : u.Sharp) (t : p.Sharp) (d : u.lower p)
    (k : Disjoint u.criticalLevels p.criticalLevels) (f) :
    Select (shuffleOrder u p) (u.labels f) (p.labels f) ((u.pair p d).labels f) := by
  have h := scan_order (s.finite.union t.finite)
  have i : scanOrder u.criticalLevels =
      (scanOrder (u.criticalLevels ∪ p.criticalLevels)).filter (colorOf u.criticalLevels) :=
    SortedSet.eq ⟨h.order.filter _, fun _ => by
      simp only [List.mem_filter, h.mem, colorOf, decide_eq_true_eq, mem_union]; tauto⟩
  have j : scanOrder p.criticalLevels =
      (scanOrder (u.criticalLevels ∪ p.criticalLevels)).filter (!colorOf u.criticalLevels ·) :=
    SortedSet.eq ⟨h.order.filter _, fun _ => by
      simp only [List.mem_filter, h.mem, colorOf, Bool.not_eq_true', decide_eq_false_iff_not,
          mem_union]
      exact ⟨fun ⟨o, n⟩ => o.resolve_left n, fun m => ⟨.inr m, fun n =>
        Set.disjoint_left.mp k n m⟩⟩⟩
  unfold labels
  rw [i, j, criticalLevels_pair s t]
  exact filter_select _ _ _

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
