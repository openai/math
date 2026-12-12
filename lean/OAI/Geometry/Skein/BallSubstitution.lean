import OAI.Geometry.Skein.LasagnaModule

/-!
Substituting a ball diagram at an input glues the frames along the common sphere and replaces the
input by the balls of the inserted diagram.
-/

/-!
## `BallDiagram` substitution

Here `PuncturedSurface` avoids compactness of the outer outgoing cylinder at infinity.
-/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace AmbientSpace M] [T2Space M]
  {o : Manifold.ChartOrientation AmbientSpace M} {n m : ℕ} {outer : Fin (n+1) → FramedLink}
    {inner : Fin m → FramedLink}
  (s : PuncturedSurface o outer) (D : BallDiagram inner (outer 0))
-- General cut agreement from rim collars.
namespace PuncturedSurface

omit [T2Space M] in
lemma collar_eq {z : AmbientSpace} (hz : z ∈ unitSphere 4) :
    (D.surface.pushforward (s.ball 0).chart).frame =ᶠ[𝓝 ((s.ball 0).chart z)] s.surface.frame := by
  have hq : z ∉ disk 4 := by rw [disk, Metric.mem_ball]; exact not_lt.mpr (Eq.ge hz)
  have hs := Metric.sphere_subset_closedBall hz
  have hg : z ≠ 0 := by rintro rfl; simp [unitSphere] at hz
  have hb := (s.ball 0).disk_subset_source hs
  unfold Filter.EventuallyEq
  rw [(s.ball 0).chart.eventually_iff_comp hb]
  filter_upwards [(s.ball 0).chart.open_source.mem_nhds hb, s.collar 0 z hs hg,
    D.outer_collar z hq] with w hw he hd
  ext v : 1
  obtain ⟨u, rfl⟩ := ((s.ball 0).chart.tangentIso hw).surjective v
  exact ((D.surface.pushforward_frame_apply (s.ball 0).chart hw u).trans
      (DFunLike.congr_fun hd u)).trans
    (DFunLike.congr_fun he u).symm

open Classical in
def joinFrame (x : M) : AmbientSpace →L[ℝ] Euclidean 2 :=
  if x ∈ (s.ball 0).inside then (D.surface.pushforward (s.ball 0).chart).frame x else
    s.surface.frame x

lemma merge_outside {x : M} (hx : x ∉ (s.ball 0).inside) :
    joinFrame s D =ᶠ[𝓝 x] s.surface.frame := by
  by_cases he : x ∈ (s.ball 0).body
  · rw [(s.ball 0).body_eq] at he
    obtain ⟨z, hz, rfl⟩ := he.resolve_left hx
    filter_upwards [collar_eq s D hz] with w hw
    unfold joinFrame; split <;> simp_all only
  filter_upwards [(s.ball 0).body_closed.isOpen_compl.mem_nhds he] with y hy
  exact ite_eq_right (fun hg => hy ((s.ball 0).inside_sub hg))

omit [T2Space M] in
lemma merge_inside {x : M} (hx : x ∈ (s.ball 0).body) :
    joinFrame s D =ᶠ[𝓝 x] (D.surface.pushforward (s.ball 0).chart).frame := by
  rw [(s.ball 0).body_eq] at hx
  rcases hx with hi|⟨z,hz,rfl⟩
  · filter_upwards [(s.ball 0).inside_open.mem_nhds hi] with y hy
    exact ite_eq_left hy
  filter_upwards [collar_eq s D hz] with w hw
  unfold joinFrame; split <;> simp_all only

def graftSurface : FramedSubmanifold AmbientSpace M 2 :=
  FramedSubmanifold.ofLocalFrames (joinFrame s D) fun x _ => by
  by_cases he : x ∈ (s.ball 0).body
  · exact ⟨_, merge_inside s D he⟩
  exact ⟨_, merge_outside s D (fun hi => he ((s.ball 0).inside_sub hi))⟩

lemma graftSurface_frame : (s.graftSurface D).frame = joinFrame s D := rfl

lemma graftSurface_support_in {z : AmbientSpace} (hz : z ∈ closedDisk 4) :
    (s.ball 0).chart z ∈ (s.graftSurface D).support ↔ z ∈ D.surface.support := by
  rw [← FramedSubmanifold.frame_ne, graftSurface_frame,
    (s.merge_inside D (x := (s.ball 0).chart z) (⟨_, hz, rfl⟩ : _ ∈ (s.ball 0).body)).self_of_nhds, FramedSubmanifold.frame_ne,
    FramedSubmanifold.mem_pushforward_apply _ (s.ball 0).chart ((s.ball 0).disk_subset_source hz)]

lemma graftSurface_support_out {x : M} (hx : x ∉ (s.ball 0).inside) :
    x ∈ (s.graftSurface D).support ↔ x ∈ s.surface.support := by
  rw [← FramedSubmanifold.frame_ne, graftSurface_frame, (s.merge_outside D hx).self_of_nhds,
      FramedSubmanifold.frame_ne]

variable {k : ℕ} (w : Fin m ⊕ Fin n ≃ Fin k)

def plugBall : Fin k → EmbeddedBall o := fun j =>
  Sum.elim (fun i => (s.ball 0).nested (D.ball i) (D.interior i))
    (fun i => s.ball i.succ) (w.symm j)

omit [T2Space M] in
@[simp] lemma plugBall_inl (i) :
    plugBall s D w (w (Sum.inl i)) = (s.ball 0).nested (D.ball i) (D.interior i) := by
  simp [plugBall]

omit [T2Space M] in
@[simp] lemma plugBall_inr (i) : plugBall s D w (w (Sum.inr i)) = s.ball i.succ := by
  simp [plugBall]

omit [T2Space M] in
lemma graft_disjoint : Pairwise (Disjoint on fun j => (plugBall s D w j).body) := by
  intro j j' hj
  obtain ⟨a, rfl⟩ := w.surjective j
  obtain ⟨b, rfl⟩ := w.surjective j'
  have hf : a ≠ b := fun h => hj (congrArg _ h)
  cases a with
  | inl i =>
    cases b with
    | inl i' =>
      simp only [onFun, plugBall_inl, EmbeddedBall.nested_body, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have hi :=
        (s.ball 0).chart.injOn_source ((s.ball 0).disk_subset_source
            (Metric.ball_subset_closedBall (D.interior i' hy)))
        ((s.ball 0).disk_subset_source (Metric.ball_subset_closedBall (D.interior i hx))) hxy
      subst x
      exact Set.disjoint_left.mp (D.disjoint_balls (fun hh => hf (congrArg _ hh))) hx hy
    | inr i' =>
      simp only [onFun, plugBall_inl, plugBall_inr]
      exact (s.disjoint_balls (Ne.symm i'.succ_ne_zero)).mono_left
        (((s.ball 0).nested_sub _ _).trans (s.ball 0).inside_sub)
  | inr i =>
    cases b with
    | inl i' =>
      simp only [onFun, plugBall_inl, plugBall_inr]
      exact (s.disjoint_balls i.succ_ne_zero).mono_right (((s.ball 0).nested_sub _ _).trans
          (s.ball 0).inside_sub)
    | inr i' =>
      simp only [onFun, plugBall_inr]
      exact s.disjoint_balls (fun h => hf (congrArg _ (Fin.succ_injective _ h)))

def graftPunctured : PuncturedSurface o (Diagram.plugLinks outer inner w) where
  ball := plugBall s D w
  disjoint_balls := graft_disjoint s D w
  surface := graftSurface s D
  center_not_mem i := by
    obtain ⟨j, rfl⟩ := w.surjective i
    cases j with
    | inl j =>
      have hq := Metric.ball_subset_closedBall (D.interior j (EmbeddedBall.center_body _ _))
      simp only [plugBall_inl]
      change (s.ball 0).chart (EmbeddedBall.center (Manifold.ChartOrientation.standard AmbientSpace)
          _) ∉ _
      rw [s.graftSurface_support_in D hq]
      exact D.center_not_mem j
    | inr j =>
      have hx : EmbeddedBall.center o (s.ball j.succ) ∉ (s.ball 0).body :=
        Set.disjoint_left.mp (s.disjoint_balls j.succ_ne_zero) (EmbeddedBall.center_body _ _)
      simp only [plugBall_inr]
      rw [s.graftSurface_support_out D fun h => hx ((s.ball 0).inside_sub h)]
      exact s.center_not_mem _
  collar i x hx hn := by
    obtain ⟨j, rfl⟩ := w.surjective i
    cases j with
    | inl j =>
      simp only [plugBall_inl, Diagram.plugLinks_inl, graftSurface_frame]
      let C := (s.ball 0).nested (D.ball j) (D.interior j)
      have hc := C.disk_subset_source hx
      have hi :=
        (s.ball 0).nested_sub (D.ball j) (D.interior j) (show C.chart x ∈ C.body from ⟨_, hx, rfl⟩)
      filter_upwards [C.chart.open_source.mem_nhds hc,
        C.chart.continuousAt hc ((s.ball 0).inside_open.mem_nhds hi), D.collar j x hx hn] with z hz hy he
      change (joinFrame s D (C.chart z)).comp (C.chart.tangent z) = _
      change C.chart z ∈ (s.ball 0).inside at hy
      unfold joinFrame; rw [ite_eq_left hy]
      exact (PuncturedSurface.ball_comp (s.ball 0).chart (D.ball j).chart D.surface hz).trans he
    | inr j =>
      simp only [plugBall_inr, Diagram.plugLinks_inr, graftSurface_frame]
      have hm := (s.ball j.succ).disk_subset_source hx
      have hy :=
        Set.disjoint_left.mp (s.disjoint_balls j.succ_ne_zero) (show (s.ball j.succ).chart x ∈
        (s.ball j.succ).body from ⟨_, hx, rfl⟩)
      have hg :=
        s.merge_outside D (x := (s.ball j.succ).chart x) (fun h => hy ((s.ball 0).inside_sub h))
      filter_upwards [(s.ball j.succ).chart.continuousAt hm hg, s.collar _ x hx hn] with z hz he
      rw [show joinFrame s D _ = _ from hz, he]

lemma graft_ballInteriors : (s.graftPunctured D w).ballInteriors =
    (s.ball 0).chart '' D.ballInteriors ∪ ⋃ i : Fin n, (s.ball i.succ).inside := by
  ext x; rw [PuncturedSurface.ballInteriors, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := w.surjective i
    change x ∈ (s.plugBall _ _ _).inside at hi
    cases j with
    | inl j =>
      rw [plugBall_inl, EmbeddedBall.nested, EmbeddedBall.place_inside] at hi
      exact Or.inl (image_mono (subset_iUnion _ j) hi)
    | inr j =>
      rw [plugBall_inr] at hi
      exact Or.inr ((subset_iUnion _ _) hi)
  · rintro (⟨z,hz,rfl⟩|hg)
    · obtain ⟨i, h⟩ := mem_iUnion.mp hz
      use w (.inl i)
      change _ ∈ (s.plugBall _ _ _).inside
      rw [plugBall_inl, EmbeddedBall.nested, EmbeddedBall.place_inside]
      exact ⟨z, h, rfl⟩
    · obtain ⟨i, h⟩ := mem_iUnion.mp hg
      refine ⟨w (.inr i), ?_⟩
      change _ ∈ (s.plugBall _ _ _).inside
      simpa only [plugBall_inr] using h

private def otherInteriors : Set M := ⋃ i : Fin n, (s.ball i.succ).inside

omit [T2Space M] in
private lemma disjoint_otherInteriors : Disjoint (s.ball 0).body (otherInteriors s) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact Set.disjoint_left.mp (s.disjoint_balls (Ne.symm i.succ_ne_zero)) hx
    ((s.ball i.succ).inside_sub hi)

omit [T2Space M] in
private lemma ballInteriors_eq_union : s.ballInteriors = (s.ball 0).inside ∪ otherInteriors s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
  exact (fun h => Or.elim h (fun hi => mem_iUnion.mpr ⟨0, hi⟩)
    (fun hi => by obtain ⟨i,hh⟩ := mem_iUnion.mp hi; exact mem_iUnion.mpr ⟨i.succ,hh⟩))

lemma graft_exteriorSurface : (s.graftPunctured D w).exteriorSurface = s.exteriorSurface ∪
    (s.ball 0).chart '' (D.exteriorSurface ∩ closedDisk 4) := by
  let c := s.ball 0
  have hV : D.ballInteriors ⊆ disk 4 :=
    iUnion_subset fun i => (D.ball i).inside_sub.trans (D.interior i)
  have hg := s.graft_ballInteriors D w
  ext x; unfold PuncturedSurface.exteriorSurface PuncturedSurface.outside
  simp only [hg, s.ballInteriors_eq_union]
  constructor
  · intro ⟨hx, hv⟩
    by_cases h : x ∈ c.inside
    · right
      obtain ⟨z, hz, rfl⟩ := h
      have hp := Metric.ball_subset_closedBall hz
      refine ⟨z, ⟨⟨(s.graftSurface_support_in D hp).mp hx, ?_⟩, hp⟩, rfl⟩
      exact fun hz => hv (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inl ⟨(s.graftSurface_support_out D h).mp hx,
        fun hk => hk.elim h (fun hv' => hv (Or.inr hv'))⟩
  · rintro (⟨hx,hv⟩|⟨z,⟨⟨hz,hv⟩,hp⟩,rfl⟩)
    · have hn : x ∉ c.inside := fun hh => hv (Or.inl hh)
      refine ⟨(s.graftSurface_support_out D hn).mpr hx, ?_⟩
      intro h
      rcases h with ⟨z,hz,rfl⟩|h
      · exact hn ⟨_, hV hz, rfl⟩
      exact hv (Or.inr h)
    · refine ⟨(s.graftSurface_support_in D hp).mpr hz, ?_⟩
      intro h
      rcases h with ⟨y,hy,he⟩|hi
      · have hh :=
          c.chart.injOn_source (c.disk_subset_source (Metric.ball_subset_closedBall (hV hy)))
            (c.disk_subset_source hp) he
        exact hv (hh ▸ hy)
      exact Set.disjoint_left.mp s.disjoint_otherInteriors ⟨_, hp, rfl⟩ hi

end PuncturedSurface

namespace BallDiagram
variable {L : FramedLink} {k : ℕ}

def graft (F : BallDiagram outer L) (D : BallDiagram inner (outer 0)) (w : Fin m ⊕ Fin n ≃ Fin k) :
    BallDiagram (Diagram.plugLinks outer inner w) L where
  toPuncturedSurface := F.toPuncturedSurface.graftPunctured D w
  interior j := by
    change (F.toPuncturedSurface.plugBall D w j).body ⊆ disk 4
    obtain ⟨a, rfl⟩ := w.surjective j
    cases a with
    | inl i => rw [PuncturedSurface.plugBall_inl]; exact
        ((F.ball 0).nested_sub _ _).trans ((F.ball 0).inside_sub.trans (F.interior 0))
    | inr i => rw [PuncturedSurface.plugBall_inr]; exact F.interior _
  outer_collar z hz :=
    (F.toPuncturedSurface.merge_outside D fun i => hz ((F.interior _) ((F.ball _).inside_sub i))).trans
      (F.outer_collar z hz)
  compact_exterior := by
    rw [PuncturedSurface.graft_exteriorSurface F.toPuncturedSurface D, union_inter_distrib_right]
    refine F.compact_exterior.union ?_
    have sub : (F.ball 0).chart '' (D.exteriorSurface ∩ closedDisk 4) ⊆ closedDisk 4 := by
      rintro x ⟨b, i, rfl⟩
      exact Metric.ball_subset_closedBall ((F.interior 0) ⟨_, i.2, rfl⟩)
    rw [show (F.ball 0).chart '' _ ∩ closedDisk 4 = _ from inter_eq_left.mpr sub]
    exact D.compact_exterior.image_of_continuousOn
      ((continuousOn (F.ball 0).chart).mono (inter_subset_right.trans (F.ball 0).disk_subset_source))

end BallDiagram

end

end OAI.Geometry.Skein
