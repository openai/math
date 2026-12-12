import OAI.Geometry.Skein.LasagnaModule

/-!
A collared separating hypersurface defines slabs in a four-manifold. Relative fillings are framed
sheets with labeled input balls and prescribed links at the ends of a slab.
-/

/-! ## Collared separating cut -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

/-- Heights available for cuts. -/
def levels : Set ℝ := Ioo (-1) 1

/-- Open heights for the splitting data. -/
def collarInterval : Set ℝ := Ioo (-2) 2

local instance (Y : Type) [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y] :
    ChartedSpace (ℝ × Euclidean 3) (ℝ × Y) :=
  prodChartedSpace ℝ ℝ (Euclidean 3) Y

structure Ambient where
  X : Type
  [topX : TopologicalSpace X]
  [chartsX : ChartedSpace AmbientSpace X]
  [smoothX : IsManifold (𝓡 4) ∞ X]
  [t2X : T2Space X]
  [compactX : CompactSpace X]
  orientation : Manifold.ChartOrientation AmbientSpace X
  Y : Type
  [topY : TopologicalSpace Y]
  [chartsY : ChartedSpace (Euclidean 3) Y]
  [smoothY : IsManifold (𝓡 3) ∞ Y]
  [t2Y : T2Space Y]
  [compactY : CompactSpace Y]
  height : X → ℝ
  height_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height
  bounds (x : X) : height x ∈ Ioo (-3) 3
  collar : Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) AmbientSpace (ℝ × Y) X
  collar_source : collar.source = Prod.fst ⁻¹' collarInterval
  collar_target : collar.target = height ⁻¹' collarInterval
  collar_height : ∀ z ∈ collar.source, height (collar z) = z.1
  ballData : BallOperations
  reparam_id : ∀ L j, ballData.reparam (LinkEquiv.refl L) j = LinearMap.id

namespace Ambient

attribute [instance] topX chartsX smoothX t2X compactX topY chartsY smoothY t2Y compactY
variable (S : Ambient)

instance chartedCollar : ChartedSpace (ℝ × Euclidean 3) (ℝ × S.Y) :=
  prodChartedSpace ℝ ℝ (Euclidean 3) S.Y

instance smoothCollar : IsManifold 𝓘(ℝ, ℝ × Euclidean 3) ∞ (ℝ × S.Y) := by
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × S.Y) := inferInstance
  rwa [← modelWithCornersSelf_prod] at this

lemma height_cont : Continuous S.height := S.height_smooth.continuous

def slab (u v : ℝ) : Set S.X := S.height ⁻¹' Icc u v

def gap (u v : ℝ) : Set S.X := S.height ⁻¹' Ioo u v

def negativeHalf : Set S.X := S.slab (-3) 0

variable {u u' v v' t : ℝ}

lemma mem_slab {x} : x ∈ S.slab u v ↔ u ≤ S.height x ∧ S.height x ≤ v := Iff.rfl

lemma mem_gap {x} : x ∈ S.gap u v ↔ u < S.height x ∧ S.height x < v := Iff.rfl

lemma slab_closed : IsClosed (S.slab u v) := isClosed_Icc.preimage S.height_cont

lemma gap_open : IsOpen (S.gap u v) := isOpen_Ioo.preimage S.height_cont

lemma gap_subset_slab : S.gap u v ⊆ S.slab u v := preimage_mono Ioo_subset_Icc_self

lemma slab_mono (hu : u ≤ u') (hv : v' ≤ v) : S.slab u' v' ⊆ S.slab u v :=
  preimage_mono (Icc_subset_Icc hu hv)

lemma gap_mono (hu : u ≤ u') (hv : v' ≤ v) : S.gap u' v' ⊆ S.gap u v :=
  preimage_mono (Ioo_subset_Ioo hu hv)

@[simp] lemma gap_all : S.gap (-3) 3 = univ :=
  eq_univ_of_forall S.bounds

@[simp] lemma slab_all : S.slab (-3) 3 = univ :=
  eq_univ_of_forall fun x => S.gap_subset_slab (S.bounds x)

lemma slab_union (hu : u ≤ t) (hv : t ≤ v) :
    S.slab u t ∪ S.slab t v = S.slab u v := by
  simp [slab, ← preimage_union, Icc_union_Icc_eq_Icc hu hv]

lemma height_symm {x} (h : x ∈ S.collar.target) :
    (S.collar.symm x).1 = S.height x := by
  simpa [h] using (S.collar_height _ (S.collar.mem_source h)).symm

end Ambient

lemma levels_subset_collarInterval : levels ⊆ collarInterval :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

variable (S : Ambient)

/-- Actual link in Y, with normal frame. -/
@[ext] structure Link where
  sheet : FramedSubmanifold (Euclidean 3) S.Y 1
  closed : IsClosed sheet.support

def Ambient.nilLink : Link S where
  sheet := FramedSubmanifold.empty _ _ 1
  closed := isClosed_empty

@[ext] structure Boundary where
  time : ℝ
  link : Link S
  levels_or_end : time ∈ levels ∨ (time = -3 ∨ time = 3) ∧ link = S.nilLink

@[ext] structure Cut where
  time : ℝ
  link : Link S
  level : time ∈ levels

def Ambient.lo : Boundary S := ⟨-3, S.nilLink, Or.inr ⟨Or.inl rfl, rfl⟩⟩

def Ambient.hi : Boundary S := ⟨3, S.nilLink, Or.inr ⟨Or.inr rfl, rfl⟩⟩

@[simp] lemma Ambient.lo_time : S.lo.time = -3 := rfl

@[simp] lemma Ambient.hi_time : S.hi.time = 3 := rfl

variable {S}

def Cut.face (c : Cut S) : Boundary S := ⟨c.time, c.link, Or.inl c.level⟩

@[simp] lemma Cut.face_time (c : Cut S) : c.face.time = c.time := rfl

lemma Cut.wide (c : Cut S) : c.time ∈ collarInterval := levels_subset_collarInterval c.level

lemma Cut.lo_lt (c : Cut S) : S.lo.time < c.time :=
  (show (-3 : ℝ) < -1 by norm_num).trans c.level.1

lemma Cut.lt_hi (c : Cut S) : c.time < S.hi.time :=
  c.level.2.trans (by norm_num [Ambient.hi])

lemma Cut.in_collar (c : Cut S) (y : S.Y) : (c.time, y) ∈ S.collar.source := by
  rw [S.collar_source]
  exact c.wide

namespace Boundary

/-- Extend a link as product. -/
def frame (a : Boundary S) (x : S.X) : AmbientSpace →L[ℝ] Euclidean 2 :=
  ((a.link.sheet.frame (S.collar.symm x).2).comp (ContinuousLinearMap.snd ℝ ℝ _)).comp
    (S.collar.symm.tangent x)

/-- Product condition across a face. Because the frame is indexed by ambient points (and zero
exactly off the sheet), this includes the condition on supports. -/
def Collared (a : Boundary S) (s : FramedSubmanifold AmbientSpace S.X 2) : Prop :=
  ∀ x : S.X, S.height x = a.time → s.frame =ᶠ[𝓝 x] a.frame

lemma collared_lo (s : FramedSubmanifold AmbientSpace S.X 2) : S.lo.Collared s :=
  fun x e => ((S.bounds x).1.ne' e).elim

lemma collared_hi (s : FramedSubmanifold AmbientSpace S.X 2) : S.hi.Collared s :=
  fun x e => ((S.bounds x).2.ne e).elim

lemma frame_eq_of_link {a b : Boundary S} (e : a.link = b.link) : a.frame = b.frame := by
  unfold frame; rw [e]

lemma frame_apply (a : Boundary S) {p : ℝ × S.Y} (h : p ∈ S.collar.source)
    (v : ℝ × Euclidean 3) :
    a.frame (S.collar p) (S.collar.tangent p v) = a.link.sheet.frame p.2 v.2 := by
  have eh := (S.collar.tangentIso h).symm_apply_apply v
  unfold frame
  rw [S.collar.symm_apply_apply h, ContinuousLinearMap.comp_apply,
    show S.collar.symm.tangent (S.collar p) (S.collar.tangent p v) = v from eh]
  rfl

/-- Two product cuts at the same height necessarily agree. -/
lemma cut_unique {s : FramedSubmanifold AmbientSpace S.X 2} {b c : Cut S}
    (hb : b.face.Collared s) (hc : c.face.Collared s) (ht : b.time = c.time) :
    b = c := by
  refine Cut.ext ht (Link.ext (FramedSubmanifold.ext_frame _ _ ?_))
  funext y
  ext v : 1
  have hs := S.collar_height _ (b.in_collar y)
  have e := (hb _ hs).symm.trans (hc _ (hs.trans ht))
  change b.face.link.sheet.frame (b.time, y).2 ((0 : ℝ), v).2 =
    c.face.link.sheet.frame (b.time, y).2 ((0 : ℝ), v).2
  rw [← b.face.frame_apply (b.in_collar y) ((0 : ℝ), v),
    e.self_of_nhds, c.face.frame_apply (b.in_collar y)]

end Boundary

end

end OAI.Geometry.Skein.SeparatingCut

/-!
## Relative representatives

A `RelativeFilling a b` is our raw filling of the closed slab from face `a` to face `b` (a
cylinder, cap or the whole of X).
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable (S : Ambient)

/-- A labeled input port in X. Includes actual homogeneous degree even for a zero label. -/
structure Slot where
  port : EmbeddedBall S.orientation
  link : FramedLink
  deg : Bidegree
  label : S.ballData.Label link deg

variable {S}

namespace Slot

def h (s : Slot S) : ℤ := s.deg.1

def Apart (s t : Slot S) : Prop := Disjoint s.port.body t.port.body

lemma Apart.symm {s t : Slot S} (a : s.Apart t) : t.Apart s := Disjoint.symm a

/-- This slot must fit in an *open* slab. -/
def Fits (s : Slot S) (u v : ℝ) : Prop := s.port.body ⊆ S.gap u v

/-- The condition from `Punctured` at a single slot. -/
structure Matches (s : Slot S) (p : FramedSubmanifold AmbientSpace S.X 2) : Prop where
  omitted : s.port.center S.orientation ∉ p.support
  collar : ∀ z ∈ closedDisk 4, z ≠ 0 →
    ∀ᶠ w in 𝓝 z, (p.frame (s.port.chart w)).comp (s.port.chart.tangent w) =
      s.link.cone.frame w

lemma Matches.congr {s : Slot S} {p q : FramedSubmanifold AmbientSpace S.X 2}
    (m : s.Matches p) (e : ∀ x ∈ s.port.body, p.frame =ᶠ[𝓝 x] q.frame) :
    s.Matches q := by
  constructor
  · rw [← q.frame_ne, ← (e _ (s.port.center_body S.orientation)).self_of_nhds, p.frame_ne]
    exact m.omitted
  · intro z hz hn
    filter_upwards [m.collar z hz hn, (s.port.chart.continuousAt
          (s.port.disk_subset_source hz)).eventually
      (e _ ⟨_, hz, rfl⟩)] with w mw ew
    rwa [← show p.frame (s.port.chart w) = q.frame (s.port.chart w) from ew]

end Slot

section Sets
variable (l r : List (Slot S))

/-- Union of the *closed* ports. -/
def bodies : Set S.X := ⋃ s ∈ l, s.port.body

/-- Union of the *open* ports. -/
def holes : Set S.X := ⋃ s ∈ l, s.port.inside

lemma mem_bodies {x} : x ∈ bodies l ↔ ∃ s ∈ l, x ∈ s.port.body := by
  simp [bodies]

lemma mem_holes {x} : x ∈ holes l ↔ ∃ s ∈ l, x ∈ s.port.inside := by
  simp [holes]

@[simp] lemma bodies_nil : bodies ([] : List (Slot S)) = ∅ := by ext; simp [mem_bodies]

@[simp] lemma holes_nil : holes ([] : List (Slot S)) = ∅ := by ext; simp [mem_holes]

@[simp] lemma bodies_cons (s : Slot S) : bodies (s :: l) = s.port.body ∪ bodies l := by
  ext; simp [mem_bodies, or_and_right, exists_or]

@[simp] lemma holes_cons (s : Slot S) : holes (s :: l) = s.port.inside ∪ holes l := by
  ext; simp [mem_holes, or_and_right, exists_or]

@[simp] lemma bodies_append : bodies (l ++ r) = bodies l ∪ bodies r := by
  ext; simp [mem_bodies, or_and_right, exists_or]

@[simp] lemma holes_append : holes (l ++ r) = holes l ∪ holes r := by
  ext; simp [mem_holes, or_and_right, exists_or]

lemma holes_subset : holes l ⊆ bodies l := by
  unfold holes bodies
  exact iUnion_mono fun s => iUnion_mono fun _ => s.port.inside_sub

lemma bodies_compact : IsCompact (bodies l) := by
  induction l with
  | nil => simp
  | cons s l ih => rw [bodies_cons]; exact s.port.body_compact.union ih

lemma bodies_closed : IsClosed (bodies l) := (bodies_compact l).isClosed

lemma holes_open : IsOpen (holes l) := isOpen_biUnion fun s _ => s.port.inside_open

end Sets

variable (a b : Boundary S)

/-- What remains in the slab including both end faces and all port spheres. -/
def exterior (l : List (Slot S)) : Set S.X := S.slab a.time b.time \ holes l

lemma exterior_closed (l : List (Slot S)) : IsClosed (exterior a b l) :=
  S.slab_closed.sdiff (holes_open l)

def exteriorSupport (l : List (Slot S)) (p : FramedSubmanifold AmbientSpace S.X 2) :=
  p.support ∩ exterior a b l

structure Valid (l : List (Slot S)) (p : FramedSubmanifold AmbientSpace S.X 2) : Prop where
  lt : a.time < b.time
  apart : l.Pairwise Slot.Apart
  fits : ∀ s ∈ l, s.Fits a.time b.time
  matchSlots : ∀ s ∈ l, s.Matches p
  floor : a.Collared p
  ceiling : b.Collared p
  bounded : IsCompact (exteriorSupport a b l p)

/-- Representative of a filling of the slab. -/
@[ext] structure RelativeFilling where
  slots : List (Slot S)
  sheet : FramedSubmanifold AmbientSpace S.X 2
  valid : Valid a b slots sheet

abbrev ClosedFilling (S : Ambient) := RelativeFilling S.lo S.hi

variable {a b}

namespace Valid
variable {l r : List (Slot S)} {p : FramedSubmanifold AmbientSpace S.X 2}
  (ok : Valid a b l p)
include ok

lemma bodies_subset : bodies l ⊆ S.gap a.time b.time := by
  intro x h
  obtain ⟨s, hs, hx⟩ := (mem_bodies _).mp h
  exact ok.fits s hs hx

lemma holes_subset_gap : holes l ⊆ S.gap a.time b.time :=
  Set.Subset.trans (holes_subset _) ok.bodies_subset

lemma perm (h : l.Perm r) : Valid a b r p where
  lt := ok.lt
  apart := (h.pairwise_iff Slot.Apart.symm).mp ok.apart
  fits s hs := ok.fits _ (h.mem_iff.mpr hs)
  matchSlots _ hs := ok.matchSlots _ (h.mem_iff.mpr hs)
  floor := ok.floor
  ceiling := ok.ceiling
  bounded := by simpa only [exteriorSupport, exterior, holes, h.mem_iff] using ok.bounded

end Valid

namespace RelativeFilling
variable (F : RelativeFilling a b)

def frame (x : S.X) : AmbientSpace →L[ℝ] Euclidean 2 := F.sheet.frame x

lemma frame_ne {x : S.X} : F.frame x ≠ 0 ↔ x ∈ F.sheet.support := F.sheet.frame_ne

/-- Reorder the slots to any permutation of the list. -/
def perm (l : List (Slot S)) (h : F.slots.Perm l) : RelativeFilling a b :=
  ⟨l, F.sheet, F.valid.perm h⟩

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable (S : Ambient)

@[ext] structure PositiveDiffeomorph where
  f : S.X ≃ₘ⟮𝓡 4, 𝓡 4⟯ S.X
  positive : S.orientation.PreservesOrientation S.orientation f.toPartialDiffeomorph

variable {S}
namespace PositiveDiffeomorph

abbrev chart (m : PositiveDiffeomorph S) := m.f.toPartialDiffeomorph

def symm (m : PositiveDiffeomorph S) : PositiveDiffeomorph S :=
  ⟨m.f.symm, preservesOrientation_symm m.f m.positive⟩

@[simp] lemma symm_f (m : PositiveDiffeomorph S) : m.symm.f = m.f.symm := rfl

/-- The endpoint support is contained in A. -/
def SupportedIn (m : PositiveDiffeomorph S) (A : Set S.X) : Prop :=
  ∀ x ∉ A, (m.f : S.X → S.X) =ᶠ[𝓝 x] id

/-- The endpoint is reachable by isotopy with **joint** support in A. -/
def IsotopicIn (m : PositiveDiffeomorph S) (A : Set S.X) : Prop :=
  ∃ γ : Isotopy m.f, ∀ x ∉ A, ∀ᶠ y in 𝓝 x, ∀ t, γ.step t y = y

variable {A B : Set S.X} {m : PositiveDiffeomorph S} {x : S.X}

lemma IsotopicIn.mono (h : m.IsotopicIn A) (sub : A ⊆ B) : m.IsotopicIn B :=
  ⟨h.choose, fun x hx => h.choose_spec x fun g => hx (sub g)⟩

lemma IsotopicIn.within (h : m.IsotopicIn A) : m.SupportedIn A := by
  obtain ⟨γ, hg⟩ := h
  intro x hx
  filter_upwards [hg x hx] with y hy
  exact γ.ends ▸ hy 1

namespace SupportedIn

lemma mono (h : m.SupportedIn A) (sub : A ⊆ B) : m.SupportedIn B :=
  fun x hx => h x (mt (fun hy => sub hy) hx)

lemma apply (h : m.SupportedIn A) (hx : x ∉ A) : m.f x = x :=
  (h x hx).self_of_nhds

lemma symm (h : m.SupportedIn A) : m.symm.SupportedIn A := by
  intro x hx
  filter_upwards [h x hx] with y hy
  show m.f.symm y = y
  nth_rewrite 1 [← show m.f y = y from hy]
  rw [m.f.symm_apply_apply]

lemma mapsTo (h : m.SupportedIn A) (sub : A ⊆ B) : MapsTo m.f B B := by
  intro x hx
  by_contra hn
  have hh := (h.mono sub).apply hn
  exact hn ((m.f.injective hh).symm ▸ hx)

lemma mem (h : m.SupportedIn A) (sub : A ⊆ B) : m.f x ∈ B ↔ x ∈ B :=
  ⟨fun hx => by simpa using h.symm.mapsTo sub hx, fun hx => h.mapsTo sub hx⟩

/-- Frames of sheets are unchanged even in *germs* outside the support region. -/
lemma fixed (h : m.SupportedIn A) (hx : x ∉ A) (p : FramedSubmanifold AmbientSpace S.X 2) :
    (p.pushforward m.chart).frame =ᶠ[𝓝 x] p.frame := by
  filter_upwards [(h.symm x hx).eventually_nhds] with y he
  have eg : (m.chart.symm : S.X → S.X) =ᶠ[𝓝 y] refl AmbientSpace S.X := he
  rw [p.pushforward_frame _ (by trivial), eg.self_of_nhds, refl_apply, tangent_congr _ _ eg,
    tangent_refl, ContinuousLinearMap.comp_id]

end SupportedIn

theorem supportedIn_closed (m : PositiveDiffeomorph S) :
    m.SupportedIn (S.gap S.lo.time S.hi.time) :=
  fun x hx => (hx (S.bounds x)).elim

theorem isotopicIn_closed (m : PositiveDiffeomorph S) (γ : Isotopy m.f) :
    m.IsotopicIn (S.gap S.lo.time S.hi.time) :=
  ⟨γ, fun x hx => (hx (S.bounds x)).elim⟩

end PositiveDiffeomorph

def pushPort (m : PositiveDiffeomorph S) (p : EmbeddedBall S.orientation) :
    EmbeddedBall S.orientation :=
  p.place m.chart m.positive (fun _ _ => trivial)

variable (m : PositiveDiffeomorph S)

@[simp] lemma pushPort_body (p : EmbeddedBall S.orientation) :
    (pushPort m p).body = m.f '' p.body := p.place_body _ _ _

@[simp] lemma pushPort_inside (p : EmbeddedBall S.orientation) :
    (pushPort m p).inside = m.f '' p.inside := p.place_inside _ _ _

lemma pushPort_same {p : EmbeddedBall S.orientation} {A} (h : m.SupportedIn A)
    (d : Disjoint p.body A) :
    p.SameGerm (pushPort m p) := fun x hx =>
  (p.chart.continuousAt (p.disk_subset_source hx)).eventually
    ((h _ (Set.disjoint_left.mp d (show p.chart x ∈ p.body from ⟨_, hx, rfl⟩))).symm)

namespace Slot

def push (s : Slot S) : Slot S := { s with port := pushPort m s.port }

variable (s t : Slot S)

@[simp] lemma push_port : (s.push m).port = pushPort m s.port := rfl

lemma Apart.push (a : s.Apart t) : (s.push m).Apart (t.push m) := by
  simp only [Apart, push_port, pushPort_body]
  exact Set.disjoint_image_of_injective m.f.injective a

lemma Fits.push {u v} (h : m.SupportedIn (S.gap u v)) (a : s.Fits u v) :
    (s.push m).Fits u v := by
  simp only [Fits, push_port, pushPort_body]
  rintro _ ⟨x, hx, rfl⟩
  exact h.mapsTo Subset.rfl (a hx)

lemma Matches.push {p : FramedSubmanifold AmbientSpace S.X 2} (a : s.Matches p) :
    (s.push m).Matches (p.pushforward m.chart) := by
  constructor
  · exact fun h => a.omitted ((p.mem_pushforward_apply _
          (by trivial : s.port.center S.orientation ∈ m.chart.source)).mp h)
  · intro z hz hn
    have ch := (s.push m).port.disk_subset_source hz
    filter_upwards [a.collar z hz hn, (s.push m).port.chart.open_source.mem_nhds ch] with w hw g
    exact (PuncturedSurface.ball_comp m.chart s.port.chart p g).trans hw

end Slot

open Slot

variable (l : List (Slot S))

lemma push_bodies : bodies (l.map (push m)) = m.f '' bodies l := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, image_union]

lemma push_holes : holes (l.map (push m)) = m.f '' holes l := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, image_union]

variable {a b : Boundary S} (h : m.SupportedIn (S.gap a.time b.time))

include h in
lemma push_exterior_mem (x) :
    m.f x ∈ exterior a b (l.map (push m)) ↔ x ∈ exterior a b l := by
  simp only [exterior, push_holes, Set.mem_sdiff, h.mem S.gap_subset_slab,
    (@Function.Injective.mem_set_image _ _ (m.f : S.X → S.X) m.f.injective)]

include h in
lemma push_exterior :
    exterior a b (l.map (push m)) = m.f '' exterior a b l := by
  ext y; obtain ⟨x, rfl⟩ := (show Surjective m.f from m.f.surjective) y
  rw [push_exterior_mem m l h, (@Function.Injective.mem_set_image _ _ (m.f : S.X →
          S.X) m.f.injective)]

include h in
lemma push_exteriorSupport (p : FramedSubmanifold AmbientSpace S.X 2) :
    exteriorSupport a b (l.map (push m)) (p.pushforward m.chart) =
      m.f '' exteriorSupport a b l p := by
  change (p.pushforward m.f.toPartialDiffeomorph).support ∩ _ = _
  rw [p.pushforward_diff_support m.f, push_exterior m l h, exteriorSupport,
    Set.image_inter (f := (m.f : S.X → S.X)) m.f.injective]

variable {l}

include h in
lemma Valid.push {p} (ok : Valid a b l p) :
    Valid a b (l.map (push m)) (p.pushforward m.chart) where
  lt := ok.lt
  apart := List.pairwise_map.mpr (ok.apart.imp fun {_ _} ap => ap.push m _ _)
  fits s hs := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact (ok.fits t ht).push m t h
  matchSlots s hs := by
    obtain ⟨_, ht, rfl⟩ := List.mem_map.mp hs
    exact (ok.matchSlots _ ht).push ..
  floor x ex :=
    (h.fixed (fun e => e.1.ne ex.symm) p).trans (ok.floor x ex)
  ceiling x ex :=
    (h.fixed (fun e => e.2.ne ex) p).trans (ok.ceiling x ex)
  bounded := by rw [push_exteriorSupport m l h]; exact ok.bounded.image m.f.continuous

namespace RelativeFilling

def push (F : RelativeFilling a b) (g : PositiveDiffeomorph S)
    (w : g.SupportedIn (S.gap a.time b.time)) :
    RelativeFilling a b :=
  ⟨_, _, F.valid.push g w⟩

variable (F : RelativeFilling a b) (y : S.X)

@[simp] lemma push_slots : (F.push m h).slots = F.slots.map (Slot.push m) := rfl

@[simp] lemma push_sheet : (F.push m h).sheet = F.sheet.pushforward m.chart := rfl

lemma push_frame : (F.push m h).frame y =
    (F.frame (m.f.symm y)).comp (m.chart.symm.tangent y) :=
  F.sheet.pushforward_frame _ (by trivial)

abbrev moved (F : ClosedFilling S) (g : PositiveDiffeomorph S) := F.push g g.supportedIn_closed

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-!
## More on moving representatives

Group and action lemmas, for use in isotopy invariance. Placement of ports commutes with
composites even strictly (on charts).
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

namespace PositiveDiffeomorph

protected def refl (S : Ambient) : PositiveDiffeomorph S := ⟨Diffeomorph.refl _ _ _,
  fun _ _ e h => S.orientation.positive_congr ⟨e, h⟩ h (EventuallyEq.rfl)⟩

/-- Diagrammatic order. -/
protected def trans (m n : PositiveDiffeomorph S) : PositiveDiffeomorph S :=
  ⟨m.f.trans n.f, preservesOrientation_trans _ _ m.positive n.positive⟩

variable (m n k : PositiveDiffeomorph S)

@[simp] lemma refl_trans : (PositiveDiffeomorph.refl S).trans m = m :=
  PositiveDiffeomorph.ext (Diffeomorph.ext fun _ => rfl)

@[simp] lemma trans_refl : m.trans (PositiveDiffeomorph.refl S) = m :=
  PositiveDiffeomorph.ext (Diffeomorph.ext fun _ => rfl)

lemma trans_assoc : (m.trans n).trans k = m.trans (n.trans k) :=
  PositiveDiffeomorph.ext (Diffeomorph.ext fun _ => rfl)

@[simp] lemma trans_symm : m.trans m.symm = PositiveDiffeomorph.refl S :=
  PositiveDiffeomorph.ext (Diffeomorph.ext m.f.symm_apply_apply)

@[simp] lemma symm_trans : m.symm.trans m = PositiveDiffeomorph.refl S := trans_symm m.symm

@[simp] lemma trans_apply (x) : (m.trans n).f x = n.f (m.f x) := rfl

variable {m n} {A : Set S.X}

lemma SupportedIn.trans (h : m.SupportedIn A) (g : n.SupportedIn A) :
    (m.trans n).SupportedIn A := by
  intro x hx
  filter_upwards [h x hx, g x hx] with y hy gy
  rw [PositiveDiffeomorph.trans_apply, show m.f y = y from hy]
  exact gy

def stationary (S) : Isotopy (PositiveDiffeomorph.refl S).f :=
  ⟨fun _ => Diffeomorph.refl _ _ _, rfl, rfl, contMDiff_snd, contMDiff_snd⟩

def reverseSteps (γ : Isotopy m.f) : Isotopy m.symm.f where
  step t := (γ.step t).symm
  starts := by rw [γ.starts]; rfl
  ends := by rw [γ.ends]; rfl
  smooth := γ.smooth_inv
  smooth_inv := γ.smooth

def composeMotions (γ : Isotopy m.f) (β : Isotopy n.f) : Isotopy (m.trans n).f where
  step t := (γ.step t).trans (β.step t)
  starts := by rw [γ.starts,β.starts]; rfl
  ends := by rw [γ.ends,β.ends]; rfl
  smooth := β.smooth.comp (contMDiff_fst.prodMk γ.smooth)
  smooth_inv := γ.smooth_inv.comp (contMDiff_fst.prodMk β.smooth_inv)

lemma isotopicIn_refl : (PositiveDiffeomorph.refl S).IsotopicIn A :=
  ⟨stationary S, fun _ _ => Eventually.of_forall fun _ _ => rfl⟩

lemma IsotopicIn.symm (h : m.IsotopicIn A) : m.symm.IsotopicIn A :=
  let ⟨γ, r⟩ := h
  ⟨reverseSteps γ, by
    intro x e; filter_upwards [r x e] with y v t
    exact DFunLike.congr_arg ((γ.step t).symm) (v t).symm |>.trans
      ((γ.step t).symm_apply_apply y)⟩

lemma IsotopicIn.trans (h : m.IsotopicIn A) (g : n.IsotopicIn A) :
    (m.trans n).IsotopicIn A := by
  obtain ⟨γ, u⟩ := h
  obtain ⟨β, v⟩ := g
  refine ⟨composeMotions γ β, fun x e => ?_⟩
  filter_upwards [u x e, v x e] with y r q t
  show β.step t (γ.step t y) = y
  rw [r, q]

/-- Moves with disjoint supports commute. -/
lemma commute {B} (h : m.SupportedIn A) (g : n.SupportedIn B)
    (d : Disjoint A B) : m.trans n = n.trans m := by
  apply PositiveDiffeomorph.ext
  apply Diffeomorph.ext
  intro x
  rw [PositiveDiffeomorph.trans_apply, PositiveDiffeomorph.trans_apply]
  by_cases e : x ∈ A
  · rw [g.apply (Set.disjoint_left.mp d (h.mapsTo Subset.rfl e)),
      g.apply (Set.disjoint_left.mp d e)]
  by_cases r : x ∈ B
  · rw [h.apply (Set.disjoint_right.mp d (g.mapsTo Subset.rfl r)), h.apply e]
  rw [h.apply e, g.apply r, h.apply e]

end PositiveDiffeomorph

lemma port_chart_ext {p q : EmbeddedBall S.orientation}
    (h : p.chart.toPartialEquiv = q.chart.toPartialEquiv) : p = q := by
  obtain ⟨⟨_, _, _, _, _⟩, _, _⟩ := p
  obtain ⟨⟨_, _, _, _, _⟩, _, _⟩ := q
  cases h; rfl

@[simp] lemma pushPort_refl (p : EmbeddedBall S.orientation) :
    pushPort (PositiveDiffeomorph.refl S) p = p := by
  refine port_chart_ext (PartialEquiv.ext (fun _ => rfl) (fun _ => rfl) ?_)
  change p.chart.source ∩ univ = p.chart.source
  rw [inter_univ]

lemma pushPort_trans (p : EmbeddedBall S.orientation) (m n : PositiveDiffeomorph S) :
    pushPort (m.trans n) p = pushPort n (pushPort m p) := by
  refine port_chart_ext (PartialEquiv.ext (fun _ => rfl) (fun _ => rfl) ?_)
  change p.chart.source ∩ univ = p.chart.source ∩ univ ∩ univ
  rw [inter_univ, inter_univ]

@[simp] lemma Slot.push_refl (s : Slot S) :
    s.push (PositiveDiffeomorph.refl S) = s := by simp [push]

lemma Slot.push_trans (s : Slot S) (m n : PositiveDiffeomorph S) :
    s.push (m.trans n) = (s.push m).push n := by simp [push, pushPort_trans]

namespace RelativeFilling
variable {a b : Boundary S}

@[simp] lemma push_refl (F : RelativeFilling a b) (w) :
    F.push (PositiveDiffeomorph.refl S) w = F := by
  have e : Slot.push (PositiveDiffeomorph.refl S) = id := funext Slot.push_refl
  apply RelativeFilling.ext
  · rw [push_slots, e, List.map_id]
  exact FramedSubmanifold.pushforward_refl _

lemma push_trans (F : RelativeFilling a b) (m n : PositiveDiffeomorph S)
    (h : m.SupportedIn (S.gap a.time b.time)) (g : n.SupportedIn (S.gap a.time b.time)) :
    F.push (m.trans n) (h.trans g) = (F.push m h).push n g := by
  apply RelativeFilling.ext
  · rw [push_slots, push_slots, push_slots, List.map_map]
    exact congrArg (fun f => F.slots.map f) (funext fun s => s.push_trans m n)
  exact (Diagram.surface_move_diff_comp F.sheet m.f n.f).symm

@[simp] lemma moved_refl (F : ClosedFilling S) : F.moved (PositiveDiffeomorph.refl S) = F :=
  push_refl ..

lemma moved_trans (F : ClosedFilling S) (m n : PositiveDiffeomorph S) :
    F.moved (m.trans n) = (F.moved m).moved n :=
  push_trans F m n m.supportedIn_closed n.supportedIn_closed

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut
