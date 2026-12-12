import OAI.Geometry.Skein.ArityExtension.BallInsertion
import OAI.Geometry.Skein.ArityExtension.BinaryExtension

/-!
Restrict a filling to the two sides of a wall disjoint from its surface and combine their
evaluations by a graded Künneth product.
-/

/-! ## Patching enclose only, keeping all geometric data -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

structure EvaluationChange (H : BallOperations) where
  eval : ∀ {m : ℕ} {l : Fin m → FramedLink} {L} (D : BallDiagram l L) (j : Fin m → Bidegree),
    MultilinearMap ℂ (fun i => H.Label (l i) (j i)) (H.Label L (outputDegree j (H.qShift D)))

namespace EvaluationChange
variable {H : BallOperations} {L : FramedLink} (r : EvaluationChange H)

def ballOperations : BallOperations := {H with enclose := r.eval}

def originalSlot (t : DiskReading.Slot r.ballOperations) : DiskReading.Slot H :=
  ⟨t.port, t.link, t.deg, t.label⟩

def originalOperation (u : DiskReading.IndexedFilling r.ballOperations L) :
    DiskReading.IndexedFilling H L :=
  ⟨u.n, u.link, u.deg, u.ball, u.labels⟩

def originalFilling (p : DiskReading.Filling r.ballOperations L) : DiskReading.Filling H L :=
  (r.originalOperation p.toIndexed).list

@[simp] lemma originalFilling_list (u : DiskReading.IndexedFilling r.ballOperations L) :
    originalFilling r u.list = (originalOperation r u).list :=
  by rw [originalFilling,Filling.list_toIndexed]

@[simp] lemma holes_originalFilling (p : DiskReading.Filling r.ballOperations L) :
    (r.originalFilling p).holes = p.holes.map r.originalSlot := by
  rw [←p.toIndexed_list, originalFilling_list]
  change List.ofFn _ = (List.ofFn _).map _
  rw[List.map_ofFn];rfl

lemma holes_map_originalSlot (m : List (DiskReading.Slot r.ballOperations)) :
    DiskReading.slotInteriors (m.map r.originalSlot) = DiskReading.slotInteriors m := by
  ext x
  simp [slotInteriors_mem, originalSlot]

lemma same_originalSlot {s t : DiskReading.Slot r.ballOperations} (i : s.Same t) :
    (r.originalSlot s).Same (r.originalSlot t) := ⟨congrArg r.originalSlot i.1, i.2⟩

lemma forall₂_same_originalSlot {l m : List (DiskReading.Slot r.ballOperations)}
    (i : List.Forall₂ Slot.Same l m) :
    List.Forall₂ Slot.Same (l.map r.originalSlot) (m.map r.originalSlot) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (i.imp (fun _ _ h => r.same_originalSlot h)))

variable {p g : DiskReading.Filling r.ballOperations L}

lemma reparam_originalFilling (t : p.Reparam g) :
    (r.originalFilling p).Reparam (r.originalFilling g) := by
  unfold Filling.Reparam
  rw [holes_originalFilling, holes_originalFilling, r.holes_map_originalSlot]
  refine ⟨List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (t.1.imp ?_)), t.2⟩
  intro a b e
  obtain ⟨⟨c, h, i⟩⟩ := e
  exact ⟨c, h, congrArg _ i⟩

lemma insertion_originalFilling (w : p.Substitution g) :
    BallInsertion (r.originalFilling p) (r.originalFilling g) (r.originalOperation w.u) w.t
      (w.l.map r.originalSlot) (w.r.map r.originalSlot) (r.eval w.u.ball w.u.deg w.u.labels) where
  collapsed_slots := by rw [holes_originalFilling,w.first,List.map_append,List.map_cons];rfl
  expanded_slots := by
    rw [holes_originalFilling, List.append_assoc]
    have h := r.forall₂_same_originalSlot w.second
    rw [List.map_append, List.map_append, IndexedFilling.children, List.map_ofFn] at h
    exact h
  frame_outside := w.unchange
  frame_inside := w.within

def AgreesUpTo (N : ℕ) : Prop :=
  ∀ {m : ℕ} {l : Fin m→FramedLink} {L} (D : BallDiagram l L) j, m ≤ N →
      r.eval D j = H.enclose D j

theorem eval_originalFilling {N} (h : r.AgreesUpTo N) (p : DiskReading.Filling r.ballOperations L)
    (m : p.holes.length ≤ N) :
    p.evaluation = (r.originalFilling p).evaluation := by
  rw[←p.toIndexed_list]
  rw [Filling.evaluation_list, originalFilling_list, Filling.evaluation_list]
  change includeLabel H L _ (r.eval _ _ _) = _
  exact congrArg (fun x => includeLabel _ _ _ (x (originalOperation r p.toIndexed).labels))
    (h (originalOperation r p.toIndexed).ball (originalOperation r p.toIndexed).deg m)

end EvaluationChange

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace EvaluationChange
variable {H : BallOperations} (r : EvaluationChange H) {N : ℕ}

def inverse : EvaluationChange r.ballOperations where
  eval := H.enclose

end EvaluationChange

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open EulerShift
variable {H : BallOperations} {n : ℕ} {l : Fin n→FramedLink} {L : FramedLink} {D : BallDiagram l L}
    {j : Fin n→Bidegree}

abbrev labeledFilling (H : BallOperations) (D : BallDiagram l L) (j : Fin n→Bidegree)
    (v : H.Labels l j) := (IndexedFilling.mk n l j D v).list

lemma holes_update_label (H : BallOperations) (D : BallDiagram l L) (j : Fin n→Bidegree)
    [DecidableEq (Fin n)] (v : H.Labels l j)
    (i : Fin n) (x : H.Label (l i) (j i)) :
    (labeledFilling H D j (update v i x)).holes = (labeledFilling H D j v).holes.take i ++
      Slot.mk (D.ball i) (l i) (j i) x :: (labeledFilling H D j v).holes.drop (i.val+1) := by
  rw [←List.set_eq_take_cons_drop _ (by simp[labeledFilling, IndexedFilling.list])]
  apply List.ext_getElem
  · simp [labeledFilling, IndexedFilling.list]

  intro k p q
  by_cases e : k = i
  · subst k; simp [labeledFilling, IndexedFilling.list, IndexedFilling.slot]
  simp only [labeledFilling, IndexedFilling.list, List.getElem_set, List.getElem_ofFn,
      IndexedFilling.slot]
  rw [ite_eq_right (Ne.symm e)]
  congr 1
  apply update_of_ne; exact fun w => e (congrArg Fin.val w)

def linearAt_update_label (H : BallOperations) (D : BallDiagram l L) (j : Fin n→Bidegree)
    [DecidableEq (Fin n)] (v : H.Labels l j)
    (i : Fin n) (x y : H.Label (l i) (j i)) (c d : ℂ) :
    Filling.LinearAt c d (labeledFilling H D j (update v i (c • x+d • y)))
      (labeledFilling H D j (update v i x))
      (labeledFilling H D j (update v i y)) :=
  ⟨_, _, D.ball i, l i, j i, x, y, holes_update_label _ _ _ _ _ _, holes_update_label _ _ _ _ _ _,
      holes_update_label _ _ _ _ _ _, rfl, rfl⟩

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Reconstruction given weights from products of unary disks -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open EulerShift

def PreservesDegreeOnPairs (R : LinearEvaluation S) :=
  ∀ {f L} {F : BallFilling f L} {s t : SeparatingCut.Slot S} {q : Normal}, SeparatedPair F s t q →
    R.eval F ∈ LinearMap.range (includeLabel S.ballData L (degree F))

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Hemisphere restriction -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open Classical
variable {q t : Normal} {L : FramedLink}

def AvoidsEquator (q : Normal) (L : FramedLink) := ∀ x ∈ L.sheet.support, q x.val ≠ 0

def boundaryHeight (q : Normal) (x : ThreeSphere) := q x.val

lemma avoidsEquator_neg (p : AvoidsEquator q L) : AvoidsEquator (-q) L :=
  fun x i => neg_ne_zero.mpr (p x i)

def negativeLink (q : Normal) (L : FramedLink) := by
  let g := boundaryHeight q
  have c : Continuous g := q.continuous.comp continuous_subtype_val
  let H:={x|g x<0}
  have k : IsOpen H := isOpen_Iio.preimage c
  exact if s : AvoidsEquator q L then
    (⟨L.sheet.onOpen H k, by
      rw [FramedSubmanifold.onOpen_support,show H∩L.sheet.support={x|g x≤0}∩L.sheet.support by
        ext x; exact ⟨fun h => ⟨(le_of_lt h.1 : g x ≤ 0), h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 (s x h.2), h.2⟩⟩]
      exact (isClosed_Iic.preimage c).inter L.closed⟩ : FramedLink) else L

lemma frame_negativeLink (h : AvoidsEquator q L) (x : ThreeSphere) :
    (negativeLink q L).sheet.frame x = if boundaryHeight q x < 0 then L.sheet.frame x else 0 := by
  unfold negativeLink; rw[dite_eq_left h]; split_ifs with i
  · exact FramedSubmanifold.onOpen_frame _ _ _ i
  · exact FramedSubmanifold.onOpen_frame_not _ _ _ i

set_option backward.isDefEq.respectTransparency false in
lemma support_negativeLink_subset (h : AvoidsEquator q L) :
    (negativeLink q L).sheet.support ⊆ L.sheet.support := by
  intro _ e; unfold negativeLink at e; rw[dite_eq_left h] at e
  simp only [FramedSubmanifold.onOpen_support] at e; exact e.2

lemma avoidsEquator_negativeLink (h : AvoidsEquator q L) (k : AvoidsEquator t L) :
    AvoidsEquator t (negativeLink q L) :=
  fun x i => k x (support_negativeLink_subset h i)

lemma negativeLink_comm (h : AvoidsEquator q L) (k : AvoidsEquator t L) :
    negativeLink q (negativeLink t L) = negativeLink t (negativeLink q L) := by
  apply FramedLink.ext;apply FramedSubmanifold.ext_frame;funext
  rw[frame_negativeLink (avoidsEquator_negativeLink k h), frame_negativeLink
      (avoidsEquator_negativeLink h k), frame_negativeLink h, frame_negativeLink k]
  split_ifs<;>rfl

variable {a : AmbientBall S}

lemma avoidsEquator_of_disjoint (E : FramedSubmanifold AmbientSpace S.X 2) (b : AmbientBall S)
    (e : ∀ x ∈ b.boundary, E.frame=ᶠ[𝓝 x] (L.cone.pushforward b.chart).frame)
    (d : Disjoint (wall b q) E.support) : AvoidsEquator q L := by
  rintro x k g
  have m : x.val ∈ unitSphere 4 := x.property
  have i : x.val ∈ closedDisk 4 := Metric.sphere_subset_closedBall m
  have u : b.chart x.val ∈ b.boundary := ⟨_, m, rfl⟩
  have p : b.chart x.val ∈ wall b q :=
    ⟨⟨_, i, rfl⟩, by exact (congrArg q (b.chart.symm_apply_apply (b.disk_subset_source i))).trans g⟩
  apply disjoint_left.mp d p
  rw [←E.frame_ne, (e _ u).self_of_nhds, FramedSubmanifold.frame_ne,
      FramedSubmanifold.mem_pushforward_apply _ _ (b.disk_subset_source i), ←(RadialCoordinates.radial_apply 0 x : _ = _) |>.trans
      (show Real.exp 0 • x.val=x.val by simp)]
  exact (L.cone_radial 0 x).mpr k

/-- Open mark domain includes negative cut. -/
def negativeRegion (a:AmbientBall S) (q:Normal):=a.chart.target∩{x|height a q x<0}

lemma isOpen_negativeRegion : IsOpen (negativeRegion a q) :=
  a.chart.symm.continuousOn.isOpen_inter_preimage a.chart.open_target
    (isOpen_Iio.preimage q.continuous)

lemma negativeHalf_subset_region : negativeHalf a q ⊆ negativeRegion a q :=
  fun _ e => ⟨body_subset_target _ (a.inside_sub e.1), e.2⟩

abbrev negativeSheet (E : FramedSubmanifold AmbientSpace S.X 2) (a : AmbientBall S) (q : Normal) :=
  E.onOpen (negativeRegion a q) isOpen_negativeRegion

lemma frame_negativeSheet {y} (E : FramedSubmanifold AmbientSpace S.X 2) (g : y ∈ a.chart.target) :
    (negativeSheet E a q).frame y =
      if height a q y < 0 then E.frame y else 0 := by
  split_ifs with i
  · exact E.onOpen_frame _ _ ⟨g, i⟩
  · exact E.onOpen_frame_not _ _ fun p => i p.2

set_option backward.isDefEq.respectTransparency false in
lemma frame_negativeLink_cone (h : AvoidsEquator q L) (a : AmbientBall S) {x : S.X}
    (g : x ∈ a.chart.target) :
    ((negativeLink q L).cone.pushforward a.chart).frame x =
    if height a q x < 0 then (L.cone.pushforward a.chart).frame x else 0 := by
  rw [FramedSubmanifold.pushforward_frame _ _ g, FramedSubmanifold.pushforward_frame _ _ g]
  generalize ey : a.chart.symm x = y
  simp only [height, Function.comp_apply, ey]
  by_cases v : y = 0
  · rw[v, map_zero, FramedSubmanifold.frame_zero_off_support _ _ (FramedLink.zero_not_mem_cone _),
        ite_eq_right (lt_irrefl _)]
    rfl
  obtain ⟨⟨r, z⟩, f⟩ : ∃p, RadialCoordinates.radial p = y :=
    ⟨_, RadialCoordinates.radial.apply_symm_apply v⟩
  have k : (negativeLink q L).cone.frame y =
           if q y < 0 then L.cone.frame y else 0 := by
    ext u : 1
    obtain ⟨b, hb⟩ := (RadialCoordinates.radial.tangentIso (x := (r, z)) (by trivial)).surjective u
    simp only [← f, ←hb, tangentIso_apply, FramedLink.cone_frame, frame_negativeLink h]
    simp only [show q (RadialCoordinates.radial (r, z)) < 0 ↔ boundaryHeight q z < 0 by
      simpa [RadialCoordinates.radial_apply, boundaryHeight] using (mul_lt_mul_iff_right₀ (Real.exp_pos r) (b := q z.val) (c := 0))]
    split_ifs
    · exact (FramedLink.cone_frame ..).symm
    · rfl
  rw [k]; split_ifs <;>rfl

lemma collar_negativeSheet
    (E : FramedSubmanifold AmbientSpace S.X 2) (b : AmbientBall S)
    (e : ∀ x ∈ b.boundary, E.frame=ᶠ[𝓝 x] (L.cone.pushforward b.chart).frame)
    (d : Disjoint (wall b q) E.support) (x : S.X) (g : x ∈ b.boundary) :
    (negativeSheet E b q).frame=ᶠ[𝓝 x] ((negativeLink q L).cone.pushforward b.chart).frame := by
  filter_upwards [e x g, b.chart.open_target.mem_nhds (body_subset_target _
        (b.boundary_sub g))] with y m k
  rw [frame_negativeLink_cone (avoidsEquator_of_disjoint E b e d) b k, frame_negativeSheet _ k, m]

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Canonical negative part of a split -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {q t : Normal} {f : AmbientBall S} {L : FramedLink} {F : BallFilling f L}
  {r l : List (SeparatingCut.Slot S)}

structure HalfSplit (F : BallFilling f L) (q : Normal) (r l : List (SeparatingCut.Slot S)) :
    Prop where
  slots_perm : F.slots.Perm (r++l)
  negative_subset : bodies r ⊆ negativeHalf f q
  positive_subset : bodies l ⊆ negativeHalf f (-q)
  wall_disjoint : Disjoint (wall f q) F.sheet.support

namespace HalfSplit

lemma neg (d : HalfSplit F q r l) : HalfSplit F (-q) l r :=
  ⟨d.slots_perm.trans (List.perm_append_comm),d.positive_subset, by rw [neg_neg];exact d.negative_subset,
    by rw[wall_neg]; exact d.wall_disjoint⟩

variable (d : HalfSplit F q r l)

lemma collar_germ (F : BallFilling f L) :
    ∀ x ∈ f.boundary, F.sheet.frame=ᶠ[𝓝 x] (L.cone.pushforward f.chart).frame :=
 fun x i => F.collar x ((boundary_ballPiece _ _).symm ▸ i)

include d in
lemma avoidsEquator : AvoidsEquator q L :=
  avoidsEquator_of_disjoint _ _ (collar_germ F) d.wall_disjoint

include d in
lemma holes_eq_union : holes F.slots = holes r∪holes l := by
  conv_rhs => rw[← holes_append]
  simp only [holes, d.slots_perm.mem_iff]

def closedHalf (f:AmbientBall S) (q:Normal) := f.body∩{x|height f q x≤0}

lemma isClosed_closedHalf : IsClosed (closedHalf f q) :=
  continuousOn_height.preimage_isClosed_of_isClosed f.body_closed isClosed_Iic

include d in
lemma negative_surface_eq :
    (negativeSheet F.sheet f q).support ∩ (f.body\holes r) =
    (F.sheet.support ∩ F.puncturedRegion)∩closedHalf f q := by
  rw [FramedSubmanifold.onOpen_support, Filling.puncturedRegion, d.holes_eq_union]
  ext x
  exact
    ⟨fun ⟨⟨⟨_, h⟩, s⟩, p, z⟩ =>
       ⟨⟨s, p, fun k => k.elim z fun i => (show height f q x < 0 from h).not_gt
               (mem_negativeHalf_neg.mp (d.positive_subset (holes_subset _ i))).2⟩, p, (le_of_lt h : height f q x ≤ 0)⟩,
     fun ⟨⟨s, p, z⟩, _, h⟩ => ⟨⟨⟨body_subset_target _ p, lt_of_le_of_ne h
       (fun e => disjoint_left.mp d.wall_disjoint ⟨p, e⟩ s)⟩, s⟩, p, fun i => z (.inl i)⟩⟩

def negativeFilling : BallFilling f (negativeLink q L) where
  slots := r
  sheet := negativeSheet F.sheet f q
  apart := (List.pairwise_append.mp ((d.slots_perm.pairwise_iff SeparatingCut.Slot.Apart.symm).mp F.apart)).1
  bodies := d.negative_subset.trans inter_subset_left
  bound:=show IsCompact ((negativeSheet _ _ _).support ∩ (f.body\_)) by rw [d.negative_surface_eq]; exact F.bound.inter_right isClosed_closedHalf
  collar x h := collar_negativeSheet _ _ (collar_germ F) d.wall_disjoint x ((boundary_ballPiece ..) ▸ h)

  matchSlots s k := (F.matchSlots s (d.slots_perm.mem_iff.mpr (List.mem_append_left _ k))).congr
    fun x i => Eventually.mono (isOpen_negativeRegion.mem_nhds (negativeHalf_subset_region (d.negative_subset ((mem_bodies _).mpr ⟨s, k, i⟩))))
      fun _ h => (FramedSubmanifold.onOpen_frame _ _ _ h).symm

lemma frame_negativeFilling {y} (h : y ∈ negativeHalf f q) :
    d.negativeFilling.frame=ᶠ[𝓝 y] F.frame :=
 Eventually.mono (isOpen_negativeRegion.mem_nhds (negativeHalf_subset_region h)) fun _
   i => FramedSubmanifold.onOpen_frame _ _ _ i

lemma wall_disjoint_negativeFilling {t} (e : Disjoint (wall f t) F.sheet.support) :
    Disjoint (wall f t) d.negativeFilling.sheet.support :=
  e.mono_right (by rw [negativeFilling, FramedSubmanifold.onOpen_support];exact inter_subset_right)

end HalfSplit

lemma SeparatedPair.halfSplit {s u} (h : SeparatedPair F s u q) : HalfSplit F q [s] [u] :=
  ⟨List.Perm.of_eq
      h.slots_eq, by simpa using h.first_negative, by simpa using h.second_positive, h.wall_disjoint⟩

theorem sheet_negativeFilling_comm {M : FramedLink}
   {r l r' l' u v w : List (SeparatingCut.Slot S)}
   {P : BallFilling f M}
   (e : F.sheet = P.sheet)
   (d : HalfSplit F q r l)
   (g : HalfSplit P t r' l')
   (s : HalfSplit d.negativeFilling t u v)
   (i : HalfSplit g.negativeFilling q u w) :
   s.negativeFilling.sheet = i.negativeFilling.sheet := by
  apply FramedSubmanifold.ext
  · simp only [HalfSplit.negativeFilling, negativeSheet, FramedSubmanifold.onOpen_support, e]
    exact inter_left_comm ..

  simp only [HalfSplit.negativeFilling, negativeSheet, FramedSubmanifold.onOpen_support, e]
  intro x h; rw [FramedSubmanifold.onOpen_frame _ _ _ h.1, FramedSubmanifold.onOpen_frame _ _ _ h.2.1,
    FramedSubmanifold.onOpen_frame _ _ _ h.2.1, FramedSubmanifold.onOpen_frame _ _ _ h.1]

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Split link products -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open EulerShift
variable {q t : Normal} {f a : AmbientBall S} {L A B : FramedLink} {F : BallFilling f L}
  {r l : List (SeparatingCut.Slot S)}

def castFiber (S : Ambient) {A B : FramedLink} (e : A = B) (x : Fiber S.ballData A) :
    Fiber S.ballData B := e ▸ x

def HasHomologicalDegree (S : Ambient) (L : FramedLink) (x : Fiber S.ballData L) (i : ℤ) :=
  ∃ j : ℤ, x ∈ LinearMap.range (includeLabel _ L (i, j))

structure KunnethProduct (S : Ambient) where
  product (q : Normal) (L : FramedLink) : Fiber S.ballData (negativeLink q L) →ₗ[ℂ] Fiber S.ballData (negativeLink (-q) L) →ₗ[ℂ] Fiber S.ballData L
  graded {q L i j} (h : AvoidsEquator q L) (h' : q ≠ 0)
    {x : Fiber S.ballData (negativeLink q L)} {y : Fiber S.ballData (negativeLink (-q) L)} :
    x ∈ LinearMap.range (includeLabel _ _ i) → y ∈ LinearMap.range (includeLabel _ _ j) →
    product q L x y ∈ LinearMap.range (includeLabel _ _ (i+j))
  graded_comm {q L i j} (h : AvoidsEquator q L) (h' : q ≠ 0)
    {x : Fiber S.ballData (negativeLink q L)} {y : Fiber S.ballData (negativeLink (-q) L)} :
    HasHomologicalDegree S _ x i → HasHomologicalDegree S _ y j →
    product q L x y = koszulSign i j • product (-q) L y (castFiber S (by rw [neg_neg]) x)
  interchange {q t L i j} (h : AvoidsEquator q L) (s : AvoidsEquator t L) (h' : q ≠ 0) (s' : t ≠ 0)

    (x : Fiber S.ballData (negativeLink t (negativeLink q L))) {y : Fiber S.ballData (negativeLink (-t) (negativeLink q L))}
    {z : Fiber S.ballData (negativeLink t (negativeLink (-q) L))} (w : Fiber S.ballData (negativeLink (-t) (negativeLink (-q) L))) :
    HasHomologicalDegree S _ y i → HasHomologicalDegree S _ z j →
    product q L (product t _ x y) (product t _ z w) =
    koszulSign i j • product t L (product q _ (castFiber S (negativeLink_comm s h) x) (castFiber S (negativeLink_comm s (avoidsEquator_neg h)) z))
      (product q _ (castFiber S (negativeLink_comm (avoidsEquator_neg s) h) y) (castFiber S (negativeLink_comm (avoidsEquator_neg s) (avoidsEquator_neg h)) w))

structure ProductCompatibility (b : BallLawsUpTo S.ballData 1) (K : KunnethProduct S) : Prop where
  unary_product {f L : _} {F : BallFilling f L} {q : Normal} {r l : _} :
    q ≠ 0 → (d : HalfSplit F q r l) → F.slots.length ≤ 1 →
      b.truncatedEvaluation.eval F = K.product q L (b.truncatedEvaluation.eval d.negativeFilling) (b.truncatedEvaluation.eval d.neg.negativeFilling)
  cutMap_product {f L a A : _} {q : Normal} {r l : _} {F : BallFilling f L} :
    q ≠ 0 → (d : HalfSplit F q r l) → (v : SubballCut F (r++l) [] a A) →
    Aligned q a f → (w : SubballCut d.negativeFilling r [] a (negativeLink q A)) →
    (s : SubballCut d.neg.negativeFilling l [] a (negativeLink (-q) A)) →
    ∀ x y, b.truncatedEvaluation.cutMap v (K.product q A x y) = K.product q L (b.truncatedEvaluation.cutMap w x) (b.truncatedEvaluation.cutMap s y)

variable (b : BallLawsUpTo S.ballData 1) (K : KunnethProduct S) (e : HasEulerShift S.ballData)
  (n : ProductCompatibility b K)

include e in
lemma unaryEval_graded (h : F.slots.length ≤ 1) :
    b.truncatedEvaluation.eval F ∈ LinearMap.range (includeLabel _ _ (degree F)) := by
  rw[b.eval_eq _ (BallPullback.corresponds_filling F) (by rw [(BallPullback.corresponds_filling F).slots_match.length_eq];exact h), degree_eq_pullback e]
  exact LinearMap.mem_range_self _ _

include e in
lemma homologicalDegree_negativeEval (d : HalfSplit F q r l) (h : r.length ≤ 1) :
    HasHomologicalDegree S _ (b.truncatedEvaluation.eval d.negativeFilling)
      (r.map SeparatingCut.Slot.deg).sum.1 :=
 ⟨(degree d.negativeFilling).2, by rw [← show (degree d.negativeFilling).1 = (r.map SeparatingCut.Slot.deg).sum.1 by simp [degree, HalfSplit.negativeFilling]];simpa using unaryEval_graded b e (F := d.negativeFilling) h⟩

def productEval (d : HalfSplit F q r l) :=
  K.product q _ (b.truncatedEvaluation.eval d.negativeFilling)
    (b.truncatedEvaluation.eval d.neg.negativeFilling)

lemma castFiber_eval {A B : FramedLink} (e : A = B) {F : BallFilling f A} {G : BallFilling f B}
   (k : F.slots = G.slots) (r : F.sheet = G.sheet) :
   castFiber S e (b.truncatedEvaluation.eval F) = b.truncatedEvaluation.eval G := by
  cases e; rw [show F = G from Filling.ext k r]; rfl

include e in

lemma productEval_interchange
    {G : BallFilling f L}
    {j k u v p h : List (SeparatingCut.Slot S)}
    (s : F.sheet = G.sheet)

    (h₁ : q ≠ 0) (h₂ : t ≠ 0)
    (d : HalfSplit F q r l) (g : HalfSplit G t j k)
    (m₀ : HalfSplit d.negativeFilling t u v) (m₁ : HalfSplit d.neg.negativeFilling t p h)
    (n₀ : HalfSplit g.negativeFilling q u p) (n₁ : HalfSplit g.neg.negativeFilling q v h)
    (y : v.length ≤ 1) (z : p.length ≤ 1) :
    K.product q _ (productEval b K m₀) (productEval b K m₁) =
    koszulSign (v.map SeparatingCut.Slot.deg).sum.1 (p.map SeparatingCut.Slot.deg).sum.1 • K.product t _
       (productEval b K n₀) (productEval b K n₁) := by
  unfold productEval
  rw [K.interchange d.avoidsEquator g.avoidsEquator h₁ h₂ _ _
      (homologicalDegree_negativeEval b e m₀.neg y) (homologicalDegree_negativeEval b e m₁ z),
    castFiber_eval b (F := m₀.negativeFilling) (G := n₀.negativeFilling) _ rfl (sheet_negativeFilling_comm s d g m₀ n₀),
    castFiber_eval b (F := m₁.negativeFilling) (G := n₀.neg.negativeFilling) _ rfl (sheet_negativeFilling_comm s d.neg g m₁ n₀.neg),
    castFiber_eval b (F := m₀.neg.negativeFilling) (G := n₁.negativeFilling) _ rfl (sheet_negativeFilling_comm s d g.neg m₀.neg n₁),
    castFiber_eval b (F := m₁.neg.negativeFilling) (G := n₁.neg.negativeFilling) _ rfl (sheet_negativeFilling_comm s d.neg g.neg m₁.neg n₁.neg)]

end

end OAI.Geometry.Skein.ArityExtension
