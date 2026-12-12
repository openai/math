import OAI.Geometry.Skein.StrandChart

/-!
A skein diagram consists of disjoint input balls and a framed surface conical along their
boundaries. Matching collars allow one diagram to be substituted into another.
-/

/-! ## Geometric presentation of skeins by ports and collared sheets -/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph RadialCoordinates
noncomputable section

universe u v
variable {M : Type u} {N : Type v} [TopologicalSpace M] [ChartedSpace AmbientSpace M]
  [TopologicalSpace N] [ChartedSpace AmbientSpace N]

variable (o : Manifold.ChartOrientation AmbientSpace M) {n : ℕ} (link : Fin n → FramedLink)

namespace EmbeddedBall

def center (B : EmbeddedBall o) : M := B.chart 0

lemma center_body (B : EmbeddedBall o) : center o B ∈ B.body := ⟨0, by simp [closedDisk], rfl⟩

lemma center_inside (B : EmbeddedBall o) : center o B ∈ B.inside := ⟨0, by simp [disk], rfl⟩

end EmbeddedBall

/-- Smoothly collared sheet presented all the way into the ports, and defined at all ambient
points except that the centre of a port is to be omitted from its support. -/
structure PuncturedSurface where
  ball : Fin n → EmbeddedBall o
  disjoint_balls : Pairwise (Disjoint on fun i => (ball i).body)
  surface : FramedSubmanifold AmbientSpace M 2
  center_not_mem (i : Fin n) : EmbeddedBall.center o (ball i) ∉ surface.support
  collar (i : Fin n) (z : AmbientSpace) (hz : z ∈ closedDisk 4) (h : z ≠ 0) :
    ∀ᶠ w in 𝓝 z, (surface.frame ((ball i).chart w)).comp ((ball i).chart.tangent w) =
      (link i).cone.frame w

namespace PuncturedSurface
variable {o link} (s : PuncturedSurface o link)

def ballInteriors : Set M := ⋃ i, (s.ball i).inside

def outside : Set M := s.ballInteriorsᶜ

def exteriorSurface : Set M := s.surface.support ∩ s.outside

def ballUnion : Set M := ⋃ i, (s.ball i).body

lemma ballUnion_compact : IsCompact s.ballUnion := isCompact_iUnion fun i => (s.ball i).body_compact

end PuncturedSurface

/-- A collared skein with empty outgoing boundary in the smooth ambient `M`. -/
structure Diagram extends PuncturedSurface o link where
  compact_exterior : IsCompact toPuncturedSurface.exteriorSurface

namespace Diagram
variable {o link} (s : Diagram o link)

/-- Sufficient support for enclosings, including entire ports. -/
def totalSupport : Set M := s.toPuncturedSurface.exteriorSurface ∪ s.toPuncturedSurface.ballUnion

lemma totalSupport_compact : IsCompact s.totalSupport :=
  s.compact_exterior.union s.toPuncturedSurface.ballUnion_compact

lemma ball_subset (i : Fin n) : (s.ball i).body ⊆ s.totalSupport :=
  Set.Subset.trans (subset_iUnion (fun j => (s.ball j).body) i) subset_union_right

variable (o)

def closedSheet (c : FramedSubmanifold AmbientSpace M 2) (h : IsCompact c.support)
    (l : Fin 0 → FramedLink) :
    Diagram o l where
  ball := Fin.elim0
  disjoint_balls {i} := Fin.elim0 i
  surface := c
  center_not_mem i := Fin.elim0 i
  collar i := Fin.elim0 i
  compact_exterior := by simpa [PuncturedSurface.exteriorSurface,PuncturedSurface.outside,PuncturedSurface.ballInteriors] using h

def empty (l : Fin 0 → FramedLink) : Diagram o l :=
  closedSheet o (FramedSubmanifold.empty AmbientSpace M 2) isCompact_empty l

end Diagram

/-- A ball filling as a skein in `AmbientSpace` collared at unit sphere. -/
structure BallDiagram (out : FramedLink) extends PuncturedSurface
    (Manifold.ChartOrientation.standard AmbientSpace) link where
  interior (i : Fin n) : (ball i).body ⊆ disk 4
  outer_collar (z : AmbientSpace) (hz : z ∉ disk 4) : surface.frame =ᶠ[𝓝 z] out.cone.frame
  compact_exterior : IsCompact (toPuncturedSurface.exteriorSurface ∩ closedDisk 4)

namespace PuncturedSurface
variable {o link} {o' : Manifold.ChartOrientation AmbientSpace N}
variable (s : PuncturedSurface o link) (φ : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace M
    N) (hφ : o.PreservesOrientation o' φ)
  (h : s.ballUnion ⊆ φ.source)

lemma ballSub (i : Fin n) : (s.ball i).body ⊆ s.ballUnion :=
  subset_iUnion (fun j : Fin n => (s.ball j).body) i

-- Auxiliary commutation for frames (at every point including exterior-of-sheet).
lemma ball_comp (c : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace M)
    (t : FramedSubmanifold AmbientSpace M 2) {w : AmbientSpace}
    (hw : w ∈ (c.trans φ).source) :
    ((t.pushforward φ).frame (c.trans φ w)).comp ((c.trans φ).tangent w) =
      (t.frame (c w)).comp (c.tangent w) := by
  rw [tangent_trans _ _ hw, trans_apply]
  ext v : 1
  exact t.pushforward_frame_apply φ hw.2 _

def push : PuncturedSurface o' link where
  ball i := (s.ball i).place φ hφ ((s.ballSub i).trans h)
  disjoint_balls := by
    intro i j hij
    simp only [onFun, EmbeddedBall.place_body]

    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    cases φ.injOn_source (h (s.ballSub j hy)) (h (s.ballSub i hx)) hxy
    exact Set.disjoint_left.mp (s.disjoint_balls hij) hx hy
  surface := s.surface.pushforward φ
  center_not_mem := by
    intro i hc
    apply s.center_not_mem i
    exact (s.surface.mem_pushforward_apply φ (h <| s.ballSub i (EmbeddedBall.center_body o _))).mp hc
  collar := by
    intro i z hz hg
    let C := ((s.ball i).place φ hφ ((s.ballSub i).trans h))
    have hU := C.chart.open_source.mem_nhds (C.disk_subset_source hz)
    filter_upwards [hU, s.collar i z hz hg] with w hw he
    exact (ball_comp φ (s.ball i).chart s.surface hw).trans he

lemma push_ballInteriors : (s.push φ hφ h).ballInteriors = φ '' s.ballInteriors := by
  simp [push, ballInteriors, image_iUnion]

lemma ballInteriors_sub_ballUnion : s.ballInteriors ⊆ s.ballUnion :=
  iUnion_mono fun i => (s.ball i).inside_sub

lemma push_exteriorSurface :
    (s.push φ hφ h).exteriorSurface = φ '' (φ.source ∩ s.exteriorSurface) := by
  rw [exteriorSurface, exteriorSurface, outside, s.push_ballInteriors]
  ext y
  constructor
  · rintro ⟨⟨x, ⟨hx, hs⟩, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, hs, fun hh => hn ⟨x, hh, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, ht, hn⟩, rfl⟩
    refine ⟨⟨x, ⟨hx, ht⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, he⟩
    apply hn
    have he' := φ.injOn_source (h (s.ballInteriors_sub_ballUnion hz)) hx he
    exact he' ▸ hz

end PuncturedSurface

namespace Diagram
variable {o link} {o' : Manifold.ChartOrientation AmbientSpace N}
variable (s : Diagram o link) (φ : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace M N)
  (hφ : o.PreservesOrientation o' φ)
  (h : s.totalSupport ⊆ φ.source)

def push : Diagram o' link where
  toPuncturedSurface := s.toPuncturedSurface.push φ hφ (Set.Subset.trans subset_union_right h)
  compact_exterior := by
    rw [PuncturedSurface.push_exteriorSurface, inter_eq_right.mpr
        (Set.Subset.trans subset_union_left h)]
    exact s.compact_exterior.image_of_continuousOn ((continuousOn φ).mono
        (Set.Subset.trans subset_union_left h))

end Diagram

namespace Diagram

instance : ConnectedSpace FourSphere :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
        (by simp [Euclidean])) 0 zero_le_one)

end Diagram

end

end OAI.Geometry.Skein

/-!
## Substitution of geometric diagrams into ports

These definitions work with ordered ports and use the first port as substitution slot.
-/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace AmbientSpace M] [T2Space M]
  {o : Manifold.ChartOrientation AmbientSpace M} {n m : ℕ} {outer : Fin (n+1) → FramedLink}
    {inner : Fin m → FramedLink}
  (s : Diagram o outer) (D : BallDiagram inner (outer 0))

namespace EmbeddedBall
variable (B : EmbeddedBall o)

omit [T2Space M] in
lemma pre_inside {z : AmbientSpace} (hz : z ∈ B.chart.source) :
    B.chart z ∈ B.inside ↔ z ∈ disk 4 := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← B.chart.injOn_source (B.disk_subset_source (Metric.ball_subset_closedBall hw)) hz he]; exact hw
  · exact fun h => ⟨_, h, rfl⟩

/-- Add the assumption hφ is orienting automatically from good. -/
def nested (C : EmbeddedBall (Manifold.ChartOrientation.standard AmbientSpace))
    (h : C.body ⊆ disk 4) :
    EmbeddedBall o :=
  C.place B.chart B.preserves_orientation (h.trans (Metric.ball_subset_closedBall.trans
        B.disk_subset_source))

omit [T2Space M] in
lemma nested_body (C : EmbeddedBall (Manifold.ChartOrientation.standard AmbientSpace))
    (h : C.body ⊆ disk 4) :
    (B.nested C h).body = B.chart '' C.body := EmbeddedBall.place_body _ _ _ _

omit [T2Space M] in
lemma nested_sub (C : EmbeddedBall (Manifold.ChartOrientation.standard AmbientSpace))
    (h : C.body ⊆ disk 4) :
    (B.nested C h).body ⊆ B.inside := by rw [B.nested_body]; exact image_mono h

end EmbeddedBall

-- General cut agreement from rim collars.
namespace Diagram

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
def mergeFrame (x : M) : AmbientSpace →L[ℝ] Euclidean 2 :=
  if x ∈ (s.ball 0).inside then (D.surface.pushforward (s.ball 0).chart).frame x else
    s.surface.frame x

lemma merge_outside {x : M} (hx : x ∉ (s.ball 0).inside) :
    mergeFrame s D =ᶠ[𝓝 x] s.surface.frame := by
  by_cases he : x ∈ (s.ball 0).body
  · rw [(s.ball 0).body_eq] at he
    obtain ⟨z, hz, rfl⟩ := he.resolve_left hx
    filter_upwards [collar_eq s D hz] with w hw
    unfold mergeFrame; split <;> simp_all only
  filter_upwards [(s.ball 0).body_closed.isOpen_compl.mem_nhds he] with y hy
  exact ite_eq_right (fun hg => hy ((s.ball 0).inside_sub hg))

omit [T2Space M] in
lemma merge_inside {x : M} (hx : x ∈ (s.ball 0).body) :
    mergeFrame s D =ᶠ[𝓝 x] (D.surface.pushforward (s.ball 0).chart).frame := by
  rw [(s.ball 0).body_eq] at hx
  rcases hx with hi|⟨z,hz,rfl⟩
  · filter_upwards [(s.ball 0).inside_open.mem_nhds hi] with y hy
    exact ite_eq_left hy
  filter_upwards [collar_eq s D hz] with w hw
  unfold mergeFrame; split <;> simp_all only

def graftSurface : FramedSubmanifold AmbientSpace M 2 :=
  FramedSubmanifold.ofLocalFrames (mergeFrame s D) fun x _ => by
  by_cases he : x ∈ (s.ball 0).body
  · exact ⟨_, merge_inside s D he⟩
  exact ⟨_, merge_outside s D (fun hi => he ((s.ball 0).inside_sub hi))⟩

lemma graftSurface_frame : (s.graftSurface D).frame = mergeFrame s D := rfl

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

variable (inner outer) in
def plugLinks : Fin k → FramedLink :=
  fun j => Sum.elim inner (fun i : Fin n => outer i.succ) (w.symm j)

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

@[simp] lemma plugLinks_inl (i : Fin m) : plugLinks outer inner w (w (Sum.inl i)) = inner i := by
  simp [plugLinks]

@[simp] lemma plugLinks_inr (i : Fin n) :
    plugLinks outer inner w (w (Sum.inr i)) = outer i.succ := by
  simp [plugLinks]

def graftPunctured : PuncturedSurface o (plugLinks outer inner w) where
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
      simp only [plugBall_inl, plugLinks_inl, graftSurface_frame]
      let C := (s.ball 0).nested (D.ball j) (D.interior j)
      have hc := C.disk_subset_source hx
      have hi :=
        (s.ball 0).nested_sub (D.ball j) (D.interior j) (show C.chart x ∈ C.body from ⟨_, hx, rfl⟩)
      filter_upwards [C.chart.open_source.mem_nhds hc,
        C.chart.continuousAt hc ((s.ball 0).inside_open.mem_nhds hi), D.collar j x hx hn] with z hz hy he
      change (mergeFrame s D (C.chart z)).comp (C.chart.tangent z) = _
      change C.chart z ∈ (s.ball 0).inside at hy
      unfold mergeFrame; rw [ite_eq_left hy]
      exact (PuncturedSurface.ball_comp (s.ball 0).chart (D.ball j).chart D.surface hz).trans he
    | inr j =>
      simp only [plugBall_inr, plugLinks_inr, graftSurface_frame]
      have hm := (s.ball j.succ).disk_subset_source hx
      have hy :=
        Set.disjoint_left.mp (s.disjoint_balls j.succ_ne_zero) (show (s.ball j.succ).chart x ∈
        (s.ball j.succ).body from ⟨_, hx, rfl⟩)
      have hg :=
        s.merge_outside D (x := (s.ball j.succ).chart x) (fun h => hy ((s.ball 0).inside_sub h))
      filter_upwards [(s.ball j.succ).chart.continuousAt hm hg, s.collar _ x hx hn] with z hz he
      rw [show mergeFrame s D _ = _ from hz, he]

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
private lemma ballInteriors_eq_union :
    s.toPuncturedSurface.ballInteriors = (s.ball 0).inside ∪ otherInteriors s := by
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

def graft : Diagram o (plugLinks outer inner w) where
  toPuncturedSurface := graftPunctured s D w
  compact_exterior := by
    rw [graft_exteriorSurface]
    exact s.compact_exterior.union (D.compact_exterior.image_of_continuousOn
      ((continuousOn (s.ball 0).chart).mono (inter_subset_right.trans (s.ball 0).disk_subset_source)))

end Diagram

end

end OAI.Geometry.Skein

/-!
## Change of parametrisations and diffeotopies for geometric skeins

Maps on `FramedLink` used below are supplied as smooth diffeos of the standard sphere.
-/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph FramedLink
noncomputable section

universe u v u'
variable {M : Type u} {N : Type v} {P : Type u'}
  [TopologicalSpace M] [ChartedSpace AmbientSpace M]
  [TopologicalSpace N] [ChartedSpace AmbientSpace N]
  [TopologicalSpace P] [ChartedSpace AmbientSpace P]
  {o : Manifold.ChartOrientation AmbientSpace M} {o' : Manifold.ChartOrientation AmbientSpace N}
    {o'' : Manifold.ChartOrientation AmbientSpace P}

abbrev SphereDiffeomorph := ThreeSphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ ThreeSphere

structure LinkEquiv (L L' : FramedLink) where
  map : SphereDiffeomorph
  carries : L.sheet.pushforward map.toPartialDiffeomorph = L'.sheet

namespace LinkEquiv
variable {L L' : FramedLink}

def refl (L : FramedLink) : LinkEquiv L L where
  map := Diffeomorph.refl _ _ _
  carries := FramedSubmanifold.pushforward_refl _

end LinkEquiv

-- Require the reparametrization change only when the map on the rim is induced by compatible
-- parametrizations of the underlying ball. The input link group is really over such an
-- unoriented-coordinate-free sphere with orientation as the boundary of a ball.
namespace EmbeddedBall

def SameGerm (B C : EmbeddedBall o) :=
  ∀ x ∈ closedDisk 4, (B.chart : AmbientSpace → M) =ᶠ[𝓝 x] C.chart

variable {B C : EmbeddedBall o}
namespace SameGerm

lemma refl (B : EmbeddedBall o) : SameGerm B B := fun _ _ => EventuallyEq.refl _ _

lemma symm (h : B.SameGerm C) : C.SameGerm B := fun x hx => (h x hx).symm

lemma trans {D : EmbeddedBall o} (ha : B.SameGerm C) (hb : C.SameGerm D) : SameGerm B D :=
  fun x hx => (ha x hx).trans (hb x hx)

lemma eq (h : B.SameGerm C) {x : AmbientSpace} (hx : x ∈ closedDisk 4) : B.chart x = C.chart x :=
  (h x hx).self_of_nhds

lemma body (h : B.SameGerm C) : B.body = C.body := EqOn.image_eq (fun _ hx => h.eq hx)

lemma inside (h : B.SameGerm C) : B.inside = C.inside :=
  EqOn.image_eq (fun _ hx => h.eq (Metric.ball_subset_closedBall hx))

lemma place (h : B.SameGerm C) (φ : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace M N)
    (hφ : o.PreservesOrientation o' φ)
    (ha : B.body ⊆ φ.source) (hb : C.body ⊆ φ.source) :
    (B.place φ hφ ha).SameGerm (C.place φ hφ hb) := by
  intro x hx; filter_upwards [h x hx] with w hw
  exact congrArg _ hw

end SameGerm

structure Reparametrization (B C : EmbeddedBall o) (f : SphereDiffeomorph) : Prop where
  body : B.body = C.body
  inside : B.inside = C.inside
  boundary_eq (x : ThreeSphere) : B.chart (x : AmbientSpace) = C.chart (f x : AmbientSpace)

namespace Reparametrization
variable {f : SphereDiffeomorph}

lemma of_same (h : B.SameGerm C) : Reparametrization B C (Diffeomorph.refl _ _ _) :=
  ⟨h.body, h.inside, fun x => h.eq (Metric.sphere_subset_closedBall x.2)⟩

lemma place (h : Reparametrization B C f) (φ : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace
      M N) (hφ : o.PreservesOrientation o' φ)
    (ha : B.body ⊆ φ.source) (hb : C.body ⊆ φ.source) :
    Reparametrization (B.place φ hφ ha) (C.place φ hφ hb) f :=
  ⟨by simp [h.body], by simp [h.inside], fun x => congrArg _ (h.boundary_eq x)⟩

end Reparametrization
end EmbeddedBall
namespace Diagram
variable {n : ℕ} {l k : Fin n → FramedLink}

/-- Ignore differences away from closed ports (`SameGerm` port data), and no changes of surfaces
or port order. -/
structure Agrees (s t : Diagram o l) : Prop where
  balls (i : Fin n) : (s.ball i).SameGerm (t.ball i)
  surface : s.surface = t.surface

/-- Pure change of parametrizations on occupied or empty balls. -/
structure Reparametrizes (F : (i : Fin n) → LinkEquiv (l i) (k i)) (s : Diagram o l)
    (t : Diagram o k) :
    Prop where
  balls (i : Fin n) : EmbeddedBall.Reparametrization (s.ball i) (t.ball i) (F i).map
  exterior : EqOn s.surface.frame t.surface.frame s.outside

abbrev pushDiff (s : Diagram o l) (f : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N)
    (p : o.PreservesOrientation o' f.toPartialDiffeomorph) :=
  s.push f.toPartialDiffeomorph p (fun _ _ => trivial)

-- Recognize that consecutive diffeos produce literally composed frame transport.
lemma surface_move_diff_comp (c : FramedSubmanifold AmbientSpace M 2) (f : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N)
    (g : N ≃ₘ⟮𝓡 4, 𝓡 4⟯ P) :
    (c.pushforward f.toPartialDiffeomorph).pushforward g.toPartialDiffeomorph =
      c.pushforward (f.trans g).toPartialDiffeomorph := by
  rw [FramedSubmanifold.pushforward_pushforward]
  apply FramedSubmanifold.ext
  · simp only [FramedSubmanifold.pushforward, trans_source, ofDiffeomorph_source, preimage_univ,
        univ_inter]
    rfl
  · intro x _
    rw [FramedSubmanifold.pushforward_frame _ _ (by simp), FramedSubmanifold.pushforward_frame _ _
        (by simp)]
    rfl

def permute (s : Diagram o l) (w : Equiv.Perm (Fin n)) : Diagram o (l ∘ w.symm) where
  ball j := s.ball (w.symm j)
  disjoint_balls {i j} hij := s.disjoint_balls fun h => hij (w.symm.injective h)
  surface := s.surface
  center_not_mem j := s.center_not_mem _
  collar j z hz hg := s.collar _ _ hz hg
  compact_exterior := by
    convert s.compact_exterior using 1
    unfold PuncturedSurface.exteriorSurface PuncturedSurface.outside PuncturedSurface.ballInteriors
    dsimp
    have he : (⋃ i, (s.ball (w.symm i)).inside) = ⋃ i, (s.ball i).inside := by
      ext x; simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
      · rintro ⟨i, hi⟩; exact ⟨w i, by simpa⟩
    rw [he]

end Diagram

lemma preservesOrientation_trans (f : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) (g : N ≃ₘ⟮𝓡 4, 𝓡 4⟯ P)
    (pf : o.PreservesOrientation o' f.toPartialDiffeomorph)
      (pg : o'.PreservesOrientation o'' g.toPartialDiffeomorph) :
    o.PreservesOrientation o'' (f.trans g).toPartialDiffeomorph := by
  intro b x hx hy
  have hh := o.preservesOrientation_comp pf pg b x (by simp) hy
  refine Iff.trans ?_ hh
  exact o.positive_congr ⟨hx, hy⟩ ⟨⟨hx, by trivial⟩, hy⟩ (EventuallyEq.refl _ _)

lemma preservesOrientation_symm (f : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N)
    (pf : o.PreservesOrientation o' f.toPartialDiffeomorph) :
    o'.PreservesOrientation o f.symm.toPartialDiffeomorph := o.preservesOrientation_symm pf

structure Isotopy (f : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) where
  step : ℝ → (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M)
  starts : step 0 = Diffeomorph.refl _ _ _
  ends : step 1 = f
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun x : ℝ × M => step x.1 x.2)
  smooth_inv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun x : ℝ × M => (step x.1).symm x.2)

namespace Isotopy
variable (f : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (γ : Isotopy f) (g : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N)

def conj : Isotopy ((g.symm.trans f).trans g) where
  step t := (g.symm.trans (γ.step t)).trans g
  starts := by rw [γ.starts]; simp
  ends := by rw [γ.ends]
  smooth := g.contMDiff.comp (γ.smooth.comp (contMDiff_fst.prodMk
    (g.symm.contMDiff.comp contMDiff_snd)))
  smooth_inv := g.contMDiff.comp (γ.smooth_inv.comp (contMDiff_fst.prodMk
    (g.symm.contMDiff.comp contMDiff_snd)))

end Isotopy

end

end OAI.Geometry.Skein
