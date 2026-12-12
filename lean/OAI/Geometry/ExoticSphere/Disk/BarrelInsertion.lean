import OAI.Geometry.ExoticSphere.Disk.BarrelCharts
import OAI.Geometry.ExoticSphere.Disk.BoundaryMatchings

/-!
Inserting the tangles at disjoint slots realizes the prescribed frame and coloring, also in
families.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

open Skein.EnhancedSewing Skein.PhasedTangle
variable {J : Type} {X : OpenManifold 3} {o : Orientation.Field X}

/-- Exterior (includes rims). -/
abbrev exterior (c : J → Chart o) := (⋃ j, (c j).slot)ᶜ

lemma exterior_iff {c : J → Chart o} {x} :
    x ∈ exterior c ↔ ∀ j, x ∉ (c j).slot :=
  by simp [exterior]

variable {M : Manifold.Collars.CollaredPiece 2}
variable {c : J → Chart M.inside.orientation} {p : J → Ends}
variable {i : Background .bare M}

abbrev targets (c : J → Chart M.inside.orientation) := fun j => (c j).place

abbrev ports (p : J → Ends) := fun j => (p j).sig

structure RepresentsSlots (c : J → Chart M.inside.orientation) (w : Frame (Inner M))
    (f : Insertion (ports p) i) : Prop where
  aim : f.placements = targets c
  ext (a) : EqOn (f.insertRaw a).w w (exterior c)

variable {w : Frame (Inner M)} {f : Insertion (ports p) i}

lemma RepresentsSlots.read (h : RepresentsSlots c w f) (a) (j) :
    cut ((c j).read (f.insertRaw a).w) = (a j).w := by
  rw [← Chart.read_place]
  have z := f.pull_insertRaw a j
  rw [h.aim] at z
  exact z

lemma RepresentsSlots.frame_eq (h : RepresentsSlots c w f) (a : ∀ j, Undecorated (ports p j))
    {v : Frame (Inner M)}
    (e : EqOn v w (exterior c)) (r : ∀ j, cut ((c j).read v) = (a j).w) :
    (f.insertRaw a).w = v := by
  funext x
  by_cases m : x ∈ exterior c
  · exact (h.ext a m).trans (e m).symm
  rw [exterior_iff] at m
  obtain ⟨j, n⟩ := not_forall.mp m
  exact (c j).read_eq.mp ((h.read a j).trans (r j).symm) (not_not.mp n)

lemma RepresentsSlots.unique {g : Insertion (ports p) i} (hf : RepresentsSlots c w f)
    (hg : RepresentsSlots c w g) :
    f = g :=
  Insertion.unphased_ext (fun _ => by rw [hf.aim, hg.aim]) (funext fun a =>
    tangle_ext (hf.frame_eq a (hg.ext a) (hg.read a)))

lemma representsSlots_of_sample (hf : f.placements = targets c) (a)
    (e : EqOn (f.insertRaw a).w w (exterior c)) : RepresentsSlots c w f := by
  refine ⟨hf, fun b x m => Eq.trans (f.insertRaw_eq_off b a ?_) (e m)⟩
  rw [hf]
  rintro n
  obtain ⟨j, h⟩ := mem_iUnion.mp n
  rw [targets, Chart.range_place] at h
  exact exterior_iff.mp m j h

namespace DisjointSlots
variable {v : DecoratedTangle i}

lemma target_apart (h : DisjointSlots p c w) :
    Pairwise fun j k => Disjoint (range (targets c j).f) (range (targets c k).f) := by
  intro j k n
  rw [targets, Chart.range_place, Chart.range_place]
  exact (h.apart n).mono (c j).subset_area (c k).subset_area

lemma tangle (h : DisjointSlots p c v.tangle.w) (j) : Barrel.Tangle (p j) ((c j).read v.tangle.w) :=
  (c j).tangle (h.hems j) (fun _ _ => regularFrameAt_tangle ..)

abbrev inputSlots (h : DisjointSlots p c v.tangle.w) : InsertionSample (ports p) i :=
  ⟨targets c, h.target_apart, fun j => (h.tangle j).actual, v, fun j => (c j).read_place _⟩

variable [Finite J]

def op (h : DisjointSlots p c v.tangle.w) := h.inputSlots.insertion

lemma action_eq (h : DisjointSlots p c v.tangle.w) :
    h.op.insert (fun j => (h.tangle j).actual) = v :=
  h.inputSlots.insert_inputs

lemma representsSlots (h : DisjointSlots p c v.tangle.w) : RepresentsSlots c v.tangle.w h.op :=
  representsSlots_of_sample rfl (fun j => h.inputSlots.inputs j |>.tangle)
    (by rw [← Insertion.underlying_insert, h.action_eq]; exact fun _ _ => rfl)

end DisjointSlots

namespace Configuration
variable {q : Ends} {d : J → Inset} {b : BarrelFrame}

abbrev entries (h : Barrel.Configuration p q d b) (j) := enter (d j) (h.planar j)

lemma realizes_frame (h : Barrel.Configuration p q d b) :
    DisjointSlots p h.entries h.toTangle.actual.tangle.w where
  apart {_ _} n := by
    apply disjoint_left.mpr
    rintro _ ⟨x, m, rfl⟩ ⟨y, k, e⟩

    exact disjoint_left.mp (h.apart n) ⟨x, m, rfl⟩ ⟨y, k,
      (chamberCoords_enter _ _ k).symm.trans ((congrArg chamberCoords e).trans (chamberCoords_enter _ _ m))⟩
  hems j := (boundaryGerm_congr (read_enter _ _ _)).mpr (h.hems j)

lemma tangle (h : Barrel.Configuration p q d b) (j) : Barrel.Tangle (p j) ((d j).read b) :=
  (d j).tangle (h.hems j) (fun _ n => h.regular _ (bore_subset (h.planar j n)))

lemma exterior_iff (h : Barrel.Configuration p q d b) (x) :
    x ∈ exterior h.entries ↔ chamberCoords x ∈ exterior d := by
  erw [Barrel.exterior_iff, Barrel.exterior_iff]
  apply forall_congr'; intro j
  erw [entries, slot_enter]; rfl

variable [Finite J]

def op (h : Barrel.Configuration p q d b) : Insertion (ports p) q.sig := h.realizes_frame.op

lemma representsSlots (h : Barrel.Configuration p q d b) : RepresentsSlots h.entries (cut b) h.op :=
  h.realizes_frame.representsSlots

lemma frame_eq_cut (h : Barrel.Configuration p q d b) (a : ∀ j, (p j).DiskTangle) {z : BarrelFrame}
    (e : EqOn z b (bore ∩ exterior d))
    (r : ∀ j, cut ((d j).read z) = (a j).w) :
    (h.op.insertRaw a).w = cut z := by
  apply h.representsSlots.frame_eq
  · exact fun x m => pullFrame_mono (e ⟨chamberCoords_mem x, (h.exterior_iff x).mp m⟩)
  · intro j
    rw [← r j, cut_eq_iff]
    intro x m
    exact ((read_enter _ (h.planar j) z).filter_mono
      (nhds_le_nhdsSet (bore_subset m))).eq_of_nhds

lemma action_eq (h : Barrel.Configuration p q d b) :
    h.op.insert (fun j => (h.tangle j).actual) = h.toTangle.actual :=
  DecoratedTangle.unphased_ext ((h.op.underlying_insert _).trans
      (tangle_ext (h.frame_eq_cut _ (fun _ _ => rfl) (fun _ => rfl))))

lemma projection_commutes (h : Barrel.Configuration p q d b) (j x) :
    chamberCoords ((h.op.placements j).f x) = (d j).f (chamberCoords x) :=
  chamberCoords_enter _ (h.planar j) (chamberCoords_barrel x)

lemma operation_unique (h : Barrel.Configuration p q d b) {g : Insertion (ports p) q.sig}
    (aim : ∀ j x, chamberCoords ((g.placements j).f x) = (d j).f (chamberCoords x))
    (hit : g.insert (fun j => (h.tangle j).actual) = h.toTangle.actual) :
    g = h.op :=
  Insertion.insertionSample_ext (funext (fun j => Manifold.Collars.OrientedEmbedding.ext_fun
        (funext fun x =>
    injective_chamberCoords ((aim j x).trans (h.projection_commutes j x).symm))))
    _ (hit.trans h.action_eq.symm)

end Configuration

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve
open Matching Barrel

variable {x : Solid} {q : Ends} {w : BarrelFrame}
variable {J : Type} {p : J → Ends} {c : J → Inset}

namespace Boundary

variable (m : Boundary)

/-- A rim point. -/
def endpoint (side : Bool) (i : Fin m.n) : Solid :=
  ((if side then 1 else -1, m.y i), 0)

lemma endpoint_line (side i) : m.endpoint side i ∈ TangleCategory.support m.line :=
  (m.line_iff _).mpr ⟨i, rfl, rfl⟩

lemma endpoint_rim (side i) : m.endpoint side i ∈ rim := by
  have a : |axisCoord (m.endpoint side i)| = 1 := by cases side <;> simp [endpoint, axisCoord]
  have b := m.pointFrame_disk ((m.line_pointFrame _).mp (m.endpoint_line side i))
  exact ⟨⟨a.le, b.le⟩, fun h => h.1.ne a⟩

end Boundary

namespace Ends

abbrev endpoint (q : Ends) (s : Bool) := (q.side s).endpoint s

lemma endpoint_rim (q : Ends) (s i) : q.endpoint s i ∈ rim :=
  (q.side s).endpoint_rim s i

lemma lining_endpoint (q : Ends) (s i) :
    q.piecewiseFrame =ᶠ[𝓝 (q.endpoint s i)] (q.side s).line := by
  cases s
  · exact q.lining_left (show (-1 : ℝ) < 0 by norm_num)
  · exact q.lining_right (show (0 : ℝ) < 1 by norm_num)

lemma of_lining (q : Ends) (k : x ∈ rim) (m : x ∈ TangleCategory.support q.piecewiseFrame) :
    ∃ s i, q.endpoint s i = x := by
  have b : ‖normalCoords x‖ < 1 := lt_of_not_ge fun h => m (q.lining_zero h).eq_of_nhds
  have a : |axisCoord x| = 1 :=
    le_antisymm k.1.1 (le_of_not_gt fun h => k.2 ⟨h, b⟩)
  have m' : (if axisCoord x < 0 then q.l.line x else q.r.line x) ≠ 0 := m
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp a with a | a
  · rw [ite_eq_right (by rw [a]; norm_num)] at m'
    obtain ⟨i, y, z⟩ := (q.r.line_iff x).mp m'
    exact ⟨true, i, Prod.ext (Prod.ext a.symm y.symm) z.symm⟩
  · rw [ite_eq_left (by rw [a]; norm_num)] at m'
    obtain ⟨i, y, z⟩ := (q.l.line_iff x).mp m'
    exact ⟨false, i, Prod.ext (Prod.ext a.symm y.symm) z.symm⟩

end Ends

namespace BoundaryGerm

lemma at_endpoint (h : BoundaryGerm q w) (s i) :
    w =ᶠ[𝓝 (q.endpoint s i)] (q.side s).line :=
  (h.eventuallyEq_on_rim (q.endpoint_rim s i)).trans (q.lining_endpoint s i)

lemma mem_endpoint (h : BoundaryGerm q w) (s i) : q.endpoint s i ∈ TangleCategory.support w :=
  fun e => (q.side s).endpoint_line s i ((h.at_endpoint s i).eq_of_nhds.symm.trans e)

lemma on_rim (h : BoundaryGerm q w) (k : x ∈ rim) :
    x ∈ TangleCategory.support w ↔ ∃ s i, q.endpoint s i = x :=
  ⟨fun m => q.of_lining k (fun e => m ((h.eventuallyEq_on_rim k).eq_of_nhds.trans e)),
    by rintro ⟨s,i,rfl⟩; exact h.mem_endpoint s i⟩

end BoundaryGerm

namespace Tangle

abbrev support (_h : Barrel.Tangle q w) : Set Solid := barrel ∩ TangleCategory.support w

lemma compact_support (h : Barrel.Tangle q w) : IsCompact h.support := by
  refine compact_barrel.of_isClosed_subset ?_ inter_subset_left
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y n
  by_cases k : y ∈ barrel
  · filter_upwards [(h.regular y k).off (fun m => n ⟨k, m⟩)] with z nz m
    exact nz m.2
  · filter_upwards [compact_barrel.isClosed.isOpen_compl.mem_nhds k] with z nz m
    exact nz m.1

lemma endpoint_support (h : Barrel.Tangle q w) (s i) : q.endpoint s i ∈ h.support :=
  ⟨(q.endpoint_rim s i).1, h.boundaryGerm.mem_endpoint s i⟩

end Tangle

namespace Configuration

lemma rim_exterior (h : Barrel.Configuration p q c w) : rim ⊆ exterior c :=
  fun _ m => Barrel.exterior_iff.mpr fun j hx => m.2 (h.planar j ((c j).subset_area hx))

lemma image_exterior (h : Barrel.Configuration p q c w) (j) (m : x ∈ barrel) :
    (c j).f x ∈ exterior c ↔ x ∈ rim := by
  rw [Barrel.exterior_iff]
  refine ⟨fun h => ⟨m, fun k => h j ⟨x, k, rfl⟩⟩, fun k i hi => ?_⟩
  by_cases e : j = i
  · subst i
    exact k.2 (((c j).mem_slot m).mp hi)
  exact disjoint_left.mp (h.apart e) ⟨x, m, rfl⟩ ((c i).subset_area hi)

abbrev support (h : Barrel.Configuration p q c w) : Set Solid := h.toTangle.support ∩ exterior c

lemma endpoint_support (h : Barrel.Configuration p q c w) (s i) : q.endpoint s i ∈ h.support :=
  ⟨h.toTangle.endpoint_support s i, h.rim_exterior (q.endpoint_rim s i)⟩

lemma slot_support (h : Barrel.Configuration p q c w) (j) (m : x ∈ barrel) :
    (c j).f x ∈ h.support ↔ ∃ s i, (p j).endpoint s i = x := by
  have a : (c j).f x ∈ barrel := bore_subset (h.planar j ⟨x, m, rfl⟩)
  have b : x ∈ TangleCategory.support ((c j).read w) ↔ (c j).f x ∈ TangleCategory.support w :=
    ((c j).regular m).supp_iff
  rw [Configuration.support, mem_inter_iff, Tangle.support, mem_inter_iff, and_iff_right a, ← b,
      h.image_exterior j m]
  exact ⟨fun k => ((h.tangle j).boundaryGerm.on_rim k.2).mp k.1, by
    rintro ⟨s, i, rfl⟩; exact ⟨(h.tangle j).boundaryGerm.mem_endpoint s i, (p j).endpoint_rim s i⟩⟩

lemma marked_mem (h : Barrel.Configuration p q c w) (j s i) :
    (c j).f ((p j).endpoint s i) ∈ h.support :=
  (h.slot_support j ((p j).endpoint_rim s i).1).mpr ⟨s, i, rfl⟩

end Configuration

/-- Colours on a given set, as functions (false outside). -/
structure LocallyConstantColor {X : Type} [TopologicalSpace X] (s : Set X) where
  color : X → Bool
  continuousOn : ContinuousOn color s
  off : ∀ x ∉ s, color x = false

namespace LocallyConstantColor

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}

lemma ext {a b : LocallyConstantColor s} (e : EqOn a.color b.color s) : a = b := by
  have : a.color = b.color := by
    funext x
    by_cases h : x ∈ s
    · exact e h
    rw [a.off x h, b.off x h]
  cases a; cases b; cases this; rfl

private lemma ex {f : X → Bool} (h : ContinuousOn f s) :
    ∃ a : LocallyConstantColor s, EqOn a.color f s := by
  classical
  let g := fun x => if x ∈ s then f x else false
  have e : EqOn g f s := fun _ h => ite_eq_left h
  exact ⟨⟨g, h.congr e, fun _ _ => ite_eq_right ‹_›⟩, e⟩

def make {f : X → Bool} (h : ContinuousOn f s) : LocallyConstantColor s := (ex h).choose

lemma make_eq {f : X → Bool} (h : ContinuousOn f s) :
    EqOn (make h).color f s := (ex h).choose_spec

variable {f : X → Y} (a : LocallyConstantColor t)

def pull (hf : ContinuousOn f s) (m : MapsTo f s t) : LocallyConstantColor s :=
  make (a.continuousOn.comp hf m)

lemma pull_eq (hf : ContinuousOn f s) (m : MapsTo f s t) {x} (h : x ∈ s) :
    (a.pull hf m).color x = a.color (f x) := make_eq (a.continuousOn.comp hf m) h

end LocallyConstantColor

def Tangle.matching (h : Barrel.Tangle q w) : Coloring Empty where
  color := LocallyConstantColor h.support
  west a := List.ofFn fun i => a.color (q.l.endpoint false i)
  east a := List.ofFn fun i => a.color (q.r.endpoint true i)
  mark := Empty.elim

namespace Configuration

variable {I : J → Type} (h : Barrel.Configuration p q c w)

structure Coloring (b : ∀ j, Matching.Coloring (I j)) extends LocallyConstantColor h.support where
  colors : ∀ j, (b j).color
  west (j) : (b j).west (colors j) = List.ofFn fun i => color ((c j).f ((p j).l.endpoint false i))
  east (j) : (b j).east (colors j) = List.ofFn fun i => color ((c j).f ((p j).r.endpoint true i))

lemma Coloring.ext {h : Barrel.Configuration p q c w} {b : ∀ j, Matching.Coloring (I j)}
    {a a' : h.Coloring b}
    (e : EqOn a.color a'.color h.support) (spot : ∀ j, a.colors j = a'.colors j) : a = a' := by
  have A := LocallyConstantColor.ext e
  have B := funext spot
  cases a; cases a'; cases A; cases B; rfl

def matching (b : ∀ j, Matching.Coloring (I j)) : Matching.Coloring (Sigma I) where
  color := h.Coloring b
  west a := List.ofFn fun i => a.color (q.l.endpoint false i)
  east a := List.ofFn fun i => a.color (q.r.endpoint true i)
  mark i a := (b i.1).mark i.2 (a.colors i.1)

end Configuration

structure PlanarAt (f : Solid → Solid) (x : Solid) : Prop where
  level : (f x).2 = 0
  up : ∃ t : ℝ, 0 < t ∧ derivAt ambientSpace ambientSpace f x vertical = t • vertical

def Chart.Planar (c : Inset) : Prop :=
  ∀ x ∈ barrel, x.2 = 0 → PlanarAt c.f x

namespace Configuration

structure Planar (h : Barrel.Configuration p q c w) : Prop where
  slots (j) : (c j).Planar
  level : ∀ x ∈ h.support, x.2 = 0

def Vertical (h : Barrel.Configuration p q c w) : Prop :=
  ∀ x ∈ h.support, 0 < w x vertical 0

end Configuration

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

open Skein.EnhancedSewing Skein.PhasedTangle

variable {J : Type} {M : Manifold.Collars.CollaredPiece 2} {i : Background .bare M}
variable {k : ℕ} {X : OpenManifold 3} {o : Orientation.Field X}

/-- Uniform collar for a family parametrized by s. -/
abbrev BoundaryGermFamily {ι : Type} (s : Set ι) (p : Ends) (w : ι → BarrelFrame) :=
  ∀ᶠ x in 𝓝ˢ rim, ∀ t ∈ s, w t x = p.piecewiseFrame x

structure TangleFamily (P : OpenManifold k) (s : Set P.X) (p : Ends) (w : P.X → BarrelFrame) :
    Prop where
  boundaryGerm : BoundaryGermFamily s p w
  regular (z) : z.1 ∈ s → z.2 ∈ barrel → RegularFamilyAt P ambientSpace s w z

abbrev EmbeddingFamily (P : OpenManifold k) (s : Set P.X) (c : P.X → Chart o) :=
  ∀ t ∈ s, ∀ x ∈ barrel,
    SmoothGermWithin (P.prod ambientSpace) X (fun z => (c z.1).f z.2) (Prod.fst ⁻¹' s) (t, x)

structure ConfigurationFamily (P : OpenManifold k) (s : Set P.X)
    (p : J → Ends) (q : Ends) (d : P.X → J → Inset) (w : P.X → BarrelFrame)
    : Prop extends TangleFamily P s q w where
  charts (j) : EmbeddingFamily P s (fun t => d t j)
  hems (j) : BoundaryGermFamily s (p j) (fun t => (d t j).read (w t))

variable {P : OpenManifold k} {s : Set P.X}

lemma TangleFamily.actual {p : Ends} {w : P.X → BarrelFrame} (h : TangleFamily P s p w)
    (l : ∀ t, Barrel.Tangle p (w t)) : DecoratedTangleFamilyOn P s (fun t => (l t).actual) := by
  have u : ∀ᶠ x in cocompact Manifold.Collars.planeCylinder.inside.X, ∀ t ∈ s,
      (l t).actual.field x = makeField p.boundaryFrame 1 x := by
    filter_upwards [tail_chamberCoords.eventually h.boundaryGerm] with x m t ts
    exact Fiber.ext (by
      change cut (w t) x = cut _ _
      exact pullFrame_mono (m t ts)) rfl
  refine ⟨.const _, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, fun _ => rfl, by simp⟩
    exact (h.regular («over» (chamberCoords ∘ Prod.snd) z) hz
        (chamberCoords_barrel _)).pull_submersion hz
      (((here_chamberCoords z.2).smoothAt.comp smoothAt_snd).smoothGermWithin) (here_chamberCoords _).bij.2
  · filter_upwards [u.filter_mono (atInfinity_le Manifold.Collars.planeCylinder),
        p.boundaryFrame_eventually_zero] with x m n t ts
    exact (m t ts).trans (Fiber.ext n rfl)
  · filter_upwards [(nearBoundary_tends Manifold.Collars.planeCylinder).eventually u] with x m t ts
    exact (gaugePull_mono (m t ts)).trans (p.boundaryFrame_matchesBoundary x)

variable {p : J → Ends} {q : Ends}

lemma EmbeddingFamily.chamberCoords {c : P.X → Chart o} (h : EmbeddingFamily P s c)
    {z : P.X × (Inner Manifold.Collars.planeCylinder).X} (m : z.1 ∈ s) :
    SmoothGermWithin (P.prod (Inner Manifold.Collars.planeCylinder)) X
      (fun y => (c y.1).f (chamberCoords y.2)) (Prod.fst ⁻¹' s) z := by
  let f (y : P.X × (Inner Manifold.Collars.planeCylinder).X) := (y.1, Barrel.chamberCoords y.2)
  have hf : SmoothAt (P.prod (Inner Manifold.Collars.planeCylinder)) (P.prod ambientSpace) f z :=
    smoothAt_fst.pair ((here_chamberCoords _).smoothAt.comp smoothAt_snd)
  exact (show SmoothGermWithin (P.prod ambientSpace) X (fun y => (c y.1).f y.2) (Prod.fst ⁻¹' s)
      (f z) from
    h _ m _ (chamberCoords_barrel _)).comp hf.smoothGermWithin m self_mem_nhdsWithin

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

variable {M : OpenManifold 3} {o : Orientation.Field M} {J : Type}
variable {w v : Frame M} {p : J → Ends} {c : J → Chart o}

lemma DisjointSlots.rim_mem (h : DisjointSlots p c w) (j) {x} (m : x ∈ rim) :
    (c j).f x ∈ exterior c := by
  rw [exterior_iff]
  intro i s
  by_cases e : i = j
  · subst i; exact m.2 (((c j).mem_slot m.1).mp s)
  exact disjoint_left.mp (h.apart e) ((c i).subset_area s) ⟨x, m.1, rfl⟩

lemma DisjointSlots.change_exterior (h : DisjointSlots p c w) (e : w =ᶠ[𝓝ˢ (exterior c)] v) :
    DisjointSlots p c v where
  apart := h.apart
  hems j := by
    refine EventuallyEq.trans ?_ (h.hems j)
    refine mem_nhdsSet_iff_forall.mpr fun x m => ?_
    filter_upwards [((c j).regular m.1).smoothAt.continuous.eventually
      (e.filter_mono (nhds_le_nhdsSet (h.rim_mem j m)))] with y eq
    exact pullFrame_mono eq.symm

lemma DisjointSlots.splitAt (h : DisjointSlots p c w) (b : J → BarrelFrame) :
    ∃ v, EqOn v w (exterior c) ∧ ∀ j, EqOn ((c j).read v) (b j) bore := by
  classical
  let u := fun j => extendFrame ambientSpace M (c j).f bore (b j) w
  let v : Frame M := fun x => if t : ∃ j, x ∈ (c j).slot then u t.choose x else w x
  refine ⟨v, fun x m => dite_eq_right (by rintro ⟨j, t⟩; exact exterior_iff.mp m j t), ?_⟩
  intro j x m
  have t : ∃ j', (c j).f x ∈ (c j').slot := ⟨j, _, m, rfl⟩
  have z : t.choose = j := by_contra fun ne =>
    disjoint_left.mp (h.apart ne) ((c _).subset_area t.choose_spec) ⟨x, bore_subset m, rfl⟩
  exact Eq.trans (pullFrame_mono (by dsimp [v]; rw [dite_eq_left t, z]))
    (((c j).regular (bore_subset m)).extendFrame_eq ((c j).inj.mono bore_subset) m (b j) w)

/-- If two fills have an exterior agreement, and agree near the boundary on each slot, they
agree on the exterior even up to germ. -/
lemma exterior_germ [T2Space M.X] [Finite J]
    (e : EqOn v w (exterior c))
    (a : ∀ j, ∀ᶠ x in 𝓝ˢ rim, x ∈ bore → (c j).read v x = (c j).read w x) :
    v =ᶠ[𝓝ˢ (exterior c)] w := by
  have k (j : J) : ∀ᶠ x in 𝓝ˢ (exterior c), x ∈ (c j).slot → v x = w x := by
    obtain ⟨u, ou, r, s⟩ := mem_nhdsSet_iff_exists.mp (a j)

    have K := ((compact_barrel.diff ou).image_of_continuousOn (f := (c j).f)
      (fun x m => ((c j).regular m.1).smoothAt.continuous.continuousWithinAt)).isClosed
    have m : _ ∈ 𝓝ˢ (exterior c) := K.isOpen_compl.mem_nhdsSet.mpr (by
      rintro _ m ⟨y, ⟨n, t⟩, rfl⟩
      exact exterior_iff.mp m j ⟨_, by_contra fun e => t (r ⟨n, e⟩), rfl⟩)
    filter_upwards [m]
    rintro _ nm ⟨y, b, rfl⟩
    exact ((c j).regular (bore_subset b)).cancel.mp (s (show y ∈ u from by_contra
      fun h => nm ⟨y, ⟨bore_subset b, h⟩, rfl⟩) b)
  filter_upwards [eventually_all.mpr k] with x m
  by_cases n : x ∈ exterior c
  · exact e n
  rw [exterior_iff] at n; obtain ⟨j, t⟩ := not_forall.mp n
  exact m j (not_not.mp t)

lemma DisjointSlots.exists_frame_extension_with_path [T2Space M.X] [Finite J]
    (h : DisjointSlots p c w)
    (n : ∀ x ∈ exterior c, RegularFrameAt M w x) (q : w =ᶠ[cocompact M.X] 0)
    (b : J → BarrelFrame) (jig : ∀ j, Barrel.Tangle (p j) (b j)) :
    ∃ v, v =ᶠ[𝓝ˢ (exterior c)] w ∧ DisjointSlots p c v ∧ CompactFraming M v ∧
      ∀ j, EqOn ((c j).read v) (b j) bore := by
  obtain ⟨v, e, r⟩ := h.splitAt b
  have g : v =ᶠ[𝓝ˢ (exterior c)] w := exterior_germ e fun j =>
    ((jig j).boundaryGerm.trans (h.hems j).symm).mono fun _ k m => (r j m).trans k
  refine ⟨v, g, h.change_exterior g.symm, ?_, r⟩
  have t : ∀ x, RegularFrameAt M v x := by
    intro x
    by_cases m : x ∈ exterior c
    · exact (n x m).congr (g.symm.filter_mono (nhds_le_nhdsSet m))
    rw [exterior_iff] at m; obtain ⟨j, m⟩ := not_forall.mp m
    obtain ⟨y, k, rfl⟩ := not_not.mp m
    exact ((c j).regular (bore_subset k)).regular_of_pullback
      (((jig j).regular _ (bore_subset k)).congr
      (eventually_of_mem (open_bore.mem_nhds k) fun _ hk => (r j hk).symm))
  obtain ⟨K, Kc, k⟩ := mem_cocompact.mp q
  refine ⟨t, (Kc.union (isCompact_iUnion fun j => (c j).compact_area)).of_isClosed_subset
    (closed_of_regularFrameAt t) fun x m => ?_⟩
  by_cases a : x ∈ exterior c
  · exact .inl (by_contra fun s => m ((e a).trans (k s)))
  rw [exterior_iff] at a; obtain ⟨j, k⟩ := not_forall.mp a
  exact .inr (mem_iUnion.mpr ⟨j, (c j).subset_area (not_not.mp k)⟩)

/-- Complete a partial fill. -/
lemma DisjointSlots.exists_frame_extension [T2Space M.X] [Finite J] (h : DisjointSlots p c w)
    (n : ∀ x ∈ exterior c, RegularFrameAt M w x) (q : w =ᶠ[cocompact M.X] 0)
    (way : ∀ j, Nonempty (p j).DiskTangle) :
    ∃ v, v =ᶠ[𝓝ˢ (exterior c)] w ∧ DisjointSlots p c v ∧ CompactFraming M v :=
  let ⟨_, g, hv, t, _⟩ :=
    h.exists_frame_extension_with_path n q _ fun j => (p j).tangle (way j).some
  ⟨_, g, hv, t⟩

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere
