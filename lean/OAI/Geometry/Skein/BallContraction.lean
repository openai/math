import OAI.Geometry.Skein.BallConfiguration
import OAI.Geometry.Skein.UnlinkDisks

/-!
Contract a group of inputs to its evaluated label in an enclosing ball. Graded permutation signs
make disjoint and nested contractions compatible.
-/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction
noncomputable section

open Configuration
variable {H : BallOperations} {K : FramedLink} {U V : Set AmbientSpace}
variable (F : DiskReading.Filling H K) {l r : List (Slot H)}
namespace EnclosingBall

lemma disjoint_bodies {l r : List (Slot H)} (i : (l++r).Pairwise Slot.Apart) :
    Disjoint (holeBodies l) (holeBodies r) := by
  have j := (List.pairwise_append.mp i).2.2; rw [Set.disjoint_left]; intro x p q; obtain ⟨z, l, m⟩ := mem_iUnion₂.mp p; obtain ⟨y, k, t⟩ := mem_iUnion₂.mp q; exact disjoint_left.mp (j z l y k) m t

lemma bodies_eq_union (l : List (Slot H)) :
    holeBodies l = Configuration.bodies (l.map Slot.port) := by
 induction l with
 | nil=> simp [holeBodies]
 | cons a l ih => rw [show a::l=[a]++l from rfl,Puncture.holeBodies_append]; simp [ih]

lemma pairwiseDisjoint_balls {l : List (Slot H)} (a : List.Pairwise Slot.Apart l) :
    Configuration.PairwiseDisjoint (l.map Slot.port) := by
 apply List.pairwise_map.mpr; exact a

lemma isOpen_disk : IsOpen (disk 4) := Metric.isOpen_ball

lemma isPreconnected_disk : IsPreconnected (disk 4) := (convex_ball _ _).isPreconnected

lemma isConnected_inside (B : Configuration.Ball) : IsConnected B.inside :=
  ⟨⟨_, B.center_inside ℬ⟩, IsPreconnected.image isPreconnected_disk _
      (B.chart.continuousOn.mono (Metric.ball_subset_closedBall.trans B.disk_subset_source))⟩

lemma isPreconnected_body (B : Configuration.Ball) : IsPreconnected B.body :=
  IsPreconnected.image (convex_closedBall ..).isPreconnected _
    (B.chart.continuousOn.mono B.disk_subset_source)

lemma bodies_nonempty {l : List (Slot H)} (i : l≠[]) : (holeBodies l).Nonempty := by
 cases l with
 | nil=> exact (i rfl).elim
 | cons a l=> exact ⟨_,subset_holeBodies (List.mem_cons_self) (a.port.center_body ℬ)⟩

lemma bodies_perm_append (i : F.holes.Perm (l++r)) :
    holeBodies F.holes = holeBodies l∪holeBodies r := by
 rw [←Puncture.holeBodies_append, holeBodies, holeBodies]; simp_rw [i.mem_iff]

lemma exists_enclosure_with_balls (F : DiskReading.Filling H K) (h : V ⊆ disk 4) (u : IsOpen V)
    (c : IsConnected V) (L : List Configuration.Ball) (k : Configuration.PairwiseDisjoint L)
    (i : F.holes.Perm (l++r)) (s : holeBodies l ⊆ Configuration.bodies L)
      (q : Configuration.bodies L ⊆ V) (j : Disjoint V (holeBodies r)) :
    ∃ B : Configuration.Ball, ∃ T : FramedLink, Within B T l r F ∧ Configuration.bodies L ⊆
      B.inside ∧ B.body ⊆ V := by
 obtain ⟨β, d, v, w⟩ := Configuration.exists_enclosing_ball u c _ k q
 obtain ⟨B, t, m, p, o⟩ :=
   RadialSlicing.exists_collared_enclosure H F β d v (Configuration.isCompact_bodies L) w h (V := V)
     (fun x k => s (((bodies_perm_append F i ▸ k.2) : x ∈ holeBodies l∪ holeBodies r).resolve_right
         (Set.disjoint_left.mp j k.1)))
 exact ⟨_, _, ⟨m.trans h, i, s.trans p, j.mono_left m, o⟩, p, m⟩

lemma exists_enclosure_in (h : V ⊆ disk 4) (u : IsOpen V) (c : IsConnected V)
    (i : F.holes.Perm (l++r)) (p : holeBodies l ⊆ V) (q : Disjoint V (holeBodies r)) :
    ∃ B : Configuration.Ball, ∃ T : FramedLink, Within B T l r F ∧ B.body ⊆ V := by
 obtain ⟨x, t, m, j, a⟩ :=
   exists_enclosure_with_balls F h u c (l.map Slot.port) (pairwiseDisjoint_balls
       (List.pairwise_append.mp (F.valid.perm i).apart).1) i (bodies_eq_union l).le
     ((bodies_eq_union l) ▸ p) q
 exact ⟨x, t, m, a⟩

lemma exists_enclosure (i : F.holes.Perm (l++r)) (j : l≠[]) :
    ∃ B : Configuration.Ball, ∃ T : FramedLink, Within B T l r F := by
 let V := disk 4\ holeBodies r
 have d := (F.valid.perm i).apart; have e := Substitution.bodies_subset_disk F; rw [bodies_perm_append F i] at e
 have p : holeBodies l ⊆ V :=
   subset_inter (subset_union_left.trans e) (Set.disjoint_left.mp (disjoint_bodies d))
 have a := isPreconnected_punctured isOpen_disk isPreconnected_disk _ (pairwiseDisjoint_balls (List.pairwise_append.mp d).2.1) (by rw [←bodies_eq_union]; exact subset_union_right.trans e)
 rw [←bodies_eq_union r] at a
 obtain ⟨b, c, i, h⟩ :=
   exists_enclosure_in (V := V) F sdiff_subset (isOpen_disk.sdiff (Puncture.isClosed_holeBodies _))
     ⟨(bodies_nonempty j).mono p, a⟩ i p (Set.disjoint_left.mpr fun x i => i.2)
 exact ⟨b, c, i⟩

lemma shrink_avoiding {T : FramedLink} {B : Configuration.Ball} (i : Within B T l r F) (n : l ≠[])
    (u : FiniteSegments V) (l' : Disjoint V (holeBodies l)) :
    ∃ B' : Configuration.Ball, ∃ T' : FramedLink, Within B' T' l r F ∧ B'.body ⊆ B.inside \ V := by
 have w : holeBodies l ⊆ B.inside\ V :=
   subset_inter i.holes_subset_inside (Set.disjoint_right.mp l')
 exact exists_enclosure_in F (sdiff_subset.trans (B.inside_sub.trans i.in_disk))
   (B.inside_open.sdiff u.isCompact.isClosed) ⟨(bodies_nonempty n).mono w,
     u.isPreconnected_sdiff B.inside_open (isConnected_inside B).2⟩ i.holes w
   (i.apart.mono_left (sdiff_subset.trans B.inside_sub))

variable {F}

theorem exists_disjoint_enclosure {s p : Slot H} {B C : Configuration.Ball} {T S}
    (i : Within B T l ([s, p]++r) F) (u : Within C S l ([s, p]++ r) F) (n : l ≠[]) :
    ∃ (X Y D : Configuration.Ball) (L M N : FramedLink),
     Within X L l ([s, p]++r) F ∧ Within Y M l ([s, p]++r) F ∧
     Within D N [s, p] (l++r) F ∧ X.body ⊆ B.inside ∧ Y.body ⊆ C.inside ∧
     Disjoint X.body D.body ∧ Disjoint Y.body D.body := by
 let t := [s, p]; have e : F.holes.Perm (t++(l++r)) := i.holes.trans (by simpa only [← List.append_assoc] using (show (l ++ t).Perm (t++l) from List.perm_append_comm).append_right r)
 let V := disk 4\ holeBodies (l++r)
 have m := Substitution.bodies_subset_disk F; rw [bodies_perm_append F e] at m; have k : List.Pairwise Slot.Apart _ := (F.valid.perm e).apart
 have d0 : IsOpen V := isOpen_disk.sdiff (Puncture.isClosed_holeBodies _)
 have g : holeBodies t ⊆ V := subset_inter (subset_union_left.trans m) (Set.disjoint_left.mp (disjoint_bodies k)); have v₀ := (subset_holeBodies (show s ∈ t by simp [t])).trans g; have v₁ := (subset_holeBodies (show p ∈ t by simp [t])).trans g
 have q := isPreconnected_punctured isOpen_disk isPreconnected_disk _ (pairwiseDisjoint_balls (List.pairwise_append.mp k).2.1) (by rw [←bodies_eq_union]; exact subset_union_right.trans m)
 rw [←bodies_eq_union] at q
 let x := s.port.center ℬ; let y := p.port.center ℬ; have a : s.port.center ℬ ∈ _ := s.port.center_body ℬ; have b : p.port.center ℬ ∈ _ := p.port.center_body ℬ
 obtain ⟨R, c⟩ := PolygonalPath.exists_path d0 q (x := x) (y := y) (v₀ a) (v₁ b)
 have j : Disjoint R (holeBodies l) :=
   Set.disjoint_left.mpr fun x i u => (c.subset i).2 (Puncture.holeBodies_append l r|>.symm ▸ Or.inl
       u)
 obtain ⟨X, L, h, t₀⟩ := shrink_avoiding F i n c.finiteSegments j; obtain ⟨Y, M, w, t₁⟩ := shrink_avoiding F u n c.finiteSegments j

 let Q := V \ (X.body ∪ Y.body)
 have l₀ : IsOpen Q := d0.sdiff (X.body_closed.union Y.body_closed)
 have c' : R ⊆ Q :=
   fun x i => ⟨c.subset i, fun u => u.elim (fun t => (t₀ t).2 i) (fun t => (t₁ t).2 i)⟩
 have cx := c.endpoints.1; have cy := c.endpoints.2
 let A := connectedComponentIn Q x; have s' : A ⊆ Q := connectedComponentIn_subset ..
 have b' : holeBodies t ⊆ Q := (by
    have k' : holeBodies t ⊆ holeBodies (t++r) :=
      Puncture.holeBodies_append t r|>.symm ▸ subset_union_left
    exact fun x i => ⟨g i, fun t => t.elim (fun t => Set.disjoint_left.mp h.apart t (k' i)) (fun t => Set.disjoint_left.mp w.apart t (k' i))⟩)
 have d₁ : holeBodies t ⊆ A := by
   have i : s.port.body ∪ p.port.body ⊆ holeBodies t :=
     union_subset (subset_holeBodies List.mem_cons_self) (subset_holeBodies (by simp [t]))
   have p:holeBodies t⊆ s.port.body∪p.port.body:= by simp [t,bodies_eq_union]
   exact p.trans (union_subset ((isPreconnected_body s.port).subset_connectedComponentIn a
         ((subset_union_left.trans i).trans b'))
     (subset_union_right.trans ((c.isPreconnected.union y cy b (isPreconnected_body _)).subset_connectedComponentIn (Or.inl cx) (union_subset c' ((subset_union_right.trans i).trans b')))))
 obtain ⟨D, N, m, r'⟩ :=
   exists_enclosure_in F (V := A) ((s'.trans sdiff_subset).trans sdiff_subset)
     (l₀.connectedComponentIn) ⟨⟨_, mem_connectedComponentIn (c' cx)⟩,
       isPreconnected_connectedComponentIn⟩ e d₁ (Set.disjoint_left.mpr fun x i => (s' i).1.2)
 exact ⟨_, _, _, _, _, _, h, w, m, t₀.trans sdiff_subset, t₁.trans sdiff_subset,
     Set.disjoint_right.mpr fun _ q => mt Or.inl (s' (r' q)).2,
     Set.disjoint_right.mpr fun _ q => mt Or.inr (s' (r' q)).2⟩

/-- From a specified cut and another specified hole, reach *up* to a cap containing both,
missing the rest. -/
lemma enlarge_by_one {s : Slot H} {B : Configuration.Ball} {T}
    (u : Within B T l (s::r) F) :
    ∃ (C : Configuration.Ball) (M : FramedLink), Within C M (l++[s]) r F ∧ B.body ⊆ C.inside := by
 have h := u.holes; have t := (F.valid.perm h).apart; have d := Substitution.bodies_subset_disk F; rw [bodies_perm_append F h, show s::r=[s]++r from rfl, Puncture.holeBodies_append, Puncture.holeBodies_singleton] at d
 have o : Disjoint B.body (s.port.body∪ holeBodies r):= by simpa only [← Puncture.holeBodies_singleton s,←Puncture.holeBodies_append] using (show Disjoint B.body (holeBodies ([s]++r)) from u.apart)
 have a:Disjoint s.port.body (holeBodies r):= by rw [← Puncture.holeBodies_singleton s]; exact disjoint_bodies (List.pairwise_append.mp t).2.1
 let L := [B,s.port]; let V := disk 4\ holeBodies r; have i : Configuration.bodies L=B.body∪s.port.body:= by simp [L]
 have χ : PairwiseDisjoint L := List.pairwise_cons.mpr ⟨by intro a h; rw [List.mem_singleton.mp h]; exact o.mono_right subset_union_left, by simp⟩
 have y : Configuration.bodies L ⊆ V := i.symm ▸
   subset_inter (union_subset u.in_disk ((subset_union_left.trans subset_union_right).trans d)) (union_subset (Set.disjoint_left.mp (o.mono_right subset_union_right)) (Set.disjoint_left.mp a))
 have k := pairwiseDisjoint_balls (l := r) (List.pairwise_cons.mp (List.pairwise_append.mp t).2.1).2; have j := isPreconnected_punctured isOpen_disk isPreconnected_disk _ k ((bodies_eq_union r) ▸ ((subset_union_right.trans subset_union_right).trans d));
 rw [←bodies_eq_union] at j
 obtain ⟨E, D, g, η, w⟩ := exists_enclosure_with_balls F (V := V) sdiff_subset (isOpen_disk.sdiff (Puncture.isClosed_holeBodies _)) ⟨⟨_, y (body_subset B L List.mem_cons_self (B.center_body ℬ))⟩, j⟩ L χ (l := l++[s]) (r := r) (by simpa using h) (by rw [Puncture.holeBodies_append, Puncture.holeBodies_singleton, i]; exact union_subset_union_left _ (u.holes_subset_inside.trans B.inside_sub)) y (Set.disjoint_left.mpr fun x i => i.2)
 exact ⟨E, D, g, (body_subset B L List.mem_cons_self).trans η⟩

/-- A cut inside another cut and holding a subset of its holes. -/
lemma exclude_one {B : Configuration.Ball} {T} {w : List (Slot H)} (h : Within B T (l++w) r F)
    (v : l≠[]) :
   ∃ (A : Configuration.Ball) (K : FramedLink), Within A K l (w++r) F ∧ A.body ⊆ B.inside := by
 have i := h.holes_subset_inside; rw [Puncture.holeBodies_append] at i; have h' := (List.pairwise_append.mp (F.valid.perm h.holes).apart).1
 let Q := B.inside \ holeBodies w
 have m : holeBodies l ⊆ Q :=
   subset_inter (subset_union_left.trans i) (Set.disjoint_left.mp (disjoint_bodies h'))
 have k := pairwiseDisjoint_balls (l := w) (List.pairwise_append.mp h').2.1; have d := isPreconnected_punctured B.inside_open (isConnected_inside B).2 _ k ((bodies_eq_union w) ▸ (subset_union_right.trans i)); rw [←bodies_eq_union] at d
 obtain ⟨A, V, a, p⟩ := exists_enclosure_in F (V := Q) ((sdiff_subset.trans B.inside_sub).trans h.in_disk) (B.inside_open.sdiff (Puncture.isClosed_holeBodies _)) ⟨(bodies_nonempty v).mono m, d⟩ (l := l) (r := w++r) (by simpa only [List.append_assoc] using h.holes) m (by rw [Puncture.holeBodies_append]; exact Set.disjoint_left.mpr fun x i a => a.elim i.2 (Set.disjoint_left.mp h.apart (B.inside_sub i.1)))
 exact ⟨A, V, a, p.trans sdiff_subset⟩

end EnclosingBall

end

end OAI.Geometry.Skein.BallContraction

/-! ## Two groups of holes within a disk -/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction
noncomputable section

open EnclosingBall

abbrev AmbientBall := Configuration.Ball

variable {H : BallOperations} {F G : FramedLink} {s : DiskReading.Filling H F}
  {l r : List (DiskReading.Slot H)} {B : AmbientBall}
namespace Decomposition

variable (i : Within B G l r s)
include i

local notation "C" => B.chart
local notation "S" => s.sheet

lemma interiors_union : slotInteriors s.holes = slotInteriors l∪slotInteriors r := by
 rw [←slotInteriors_append, slotInteriors, slotInteriors]; simp_rw [i.holes.mem_iff]

lemma interiors_subset : slotInteriors l ⊆ B.inside :=
  (Puncture.interiors_subset_bodies _).trans i.holes_subset_inside

lemma rim_frame {x : AmbientSpace} (h : x ∈ closedDisk 4) :
    (i.restrictedDiagram).sheet.frame=ᶠ[𝓝 x] (s.sheet.pushforward B.chart.symm).frame := by
 filter_upwards [(C).open_source.mem_nhds (B.disk_subset_source h),
     ((C).continuousAt (B.disk_subset_source h)).eventually (i.frame_eq_near _
       (mem_image_of_mem _ h))] with y p j
 apply ContinuousLinearMap.ext; intro v
 exact ((i.restrictedDiagram.sheet.pushforward_frame_apply C p v).symm.trans
     ((DFunLike.congr_fun j ((C).tangent y v)).trans (DFunLike.congr_fun
         (s.sheet.pushforward_frame _ (show y ∈ (B.chart.symm).target from p)).symm v)))

omit i
open Classical in
def pullbackInput (B : AmbientBall) (p : DiskReading.Slot H) : DiskReading.Slot H :=
  if j : p.port.body ⊆ B.chart.target then p.rechart (p.port.place B.chart.symm
      (ℬ.preservesOrientation_symm B.preserves_orientation) j) else p

lemma pullbackInput_eq (B : AmbientBall) (a : DiskReading.Slot H)
    (j : a.port.body ⊆ B.chart.target) :
    pullbackInput B a = a.rechart (a.port.place B.chart.symm
        (ℬ.preservesOrientation_symm B.preserves_orientation) j) :=
  dite_eq_left j

lemma pullbackInput_degree (a : DiskReading.Slot H) : (pullbackInput B a).deg = a.deg := by
  unfold pullbackInput; split <;> rfl
include i
lemma restricted_inputs : i.restrictedDiagram.holes = l.map (pullbackInput B) := by
 change List.ofFn i.shrink = _
 rw (occs := .pos [1]) [show l.map _ = (List.ofFn l.get).map (pullbackInput B) from congrArg
     (List.map (pullbackInput B)) (List.ofFn_get l).symm]
 rw [List.map_ofFn]
 exact congrArg List.ofFn (funext fun k => (pullbackInput_eq B (l.get k)
       (i.body_subset_target (List.get_mem ..))).symm)

lemma restricted_length : i.restrictedDiagram.holes.length = l.length := by
  rw [restricted_inputs, List.length_map]

lemma restricted_weight : weight DiskReading.Slot.h l = i.restrictedDiagram.degree.1 := by
 rw [← i.restrictedDiagram.h_degree, restricted_inputs, weight, weight, List.map_map]; exact congrArg (fun f : DiskReading.Slot H→ ℤ => (l.map f).sum) (funext fun z => congrArg Prod.fst (pullbackInput_degree _).symm)

private lemma cone_frame (x : AmbientSpace) (p : x ∈ B.body \ B.inside) :
    (G.cone.pushforward B.chart).frame=ᶠ[𝓝 x] (S).frame :=
      (i.on_rim _ (((B.body_eq ▸ p.1) : x ∈ B.inside∪ B.boundary).resolve_left p.2)).symm

def outerSheet (i : Within B G l r s) : FramedSubmanifold AmbientSpace AmbientSpace 2 :=
  BallSplitting.SheetGluing.sheet B.inside_open B.body_closed B.inside_sub (cone_frame i)

lemma outerSheet_exterior (x : AmbientSpace) (p : x ∉ B.inside) :
    (outerSheet i).frame=ᶠ[𝓝 x] s.sheet.frame :=
  BallSplitting.SheetGluing.outside _ _ _ _ p

lemma outerSheet_interior (x : AmbientSpace) (p : x ∈ B.body) :
    (outerSheet i).frame=ᶠ[𝓝 x] (G.cone.pushforward B.chart).frame :=
  BallSplitting.SheetGluing.inside _ _ _ _ p

omit i
@[simp] lemma interiors_cons {l : List (DiskReading.Slot H)} {a : DiskReading.Slot H} :
    slotInteriors (a::l) = a.port.inside ∪ slotInteriors l := by
  rw [show a::l=[a]++l from rfl, slotInteriors_append, slotInteriors_one]

@[simp] lemma bodies_cons {l : List (DiskReading.Slot H)} {a : DiskReading.Slot H} :
    holeBodies (a::l) = a.port.body ∪ holeBodies l := by
  rw [bodies_eq_union, List.map_cons, Configuration.bodies_cons, bodies_eq_union]

include i

variable {j : Bidegree} (x : H.Label G j)

private lemma exterior_support :
    (outerSheet i).support ∩ (slotInteriors (Slot.mk B G j x::r))ᶜ ∩ closedDisk 4 =
      s.body \ B.inside := by
 rw [interiors_cons]
 unfold Filling.body; ext y
 simp only [interiors_union i, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; by_cases t : y ∈ B.inside
 · exact iff_of_false (fun p => p.1.2 (Or.inl t)) (fun p => p.2 t)

 simp [t, Set.mem_union, show y ∉ slotInteriors l from mt (@interiors_subset _ _ _ _ _ _ _ i y) t,
     ←FramedSubmanifold.frame_ne, (outerSheet_exterior i _ t).self_of_nhds]

def insertParent : DiskReading.Filling H F := {
 holes := Slot.mk B G j x::r
 sheet := outerSheet i
 valid := {
  apart := List.pairwise_cons.mpr ⟨fun t p => i.apart.mono_right (subset_holeBodies p),
      (List.pairwise_append.mp (s.valid.perm i.holes).apart).2.1⟩
  fits:=fun a p=> by rcases List.mem_cons.mp p with v|v; rw [v]; exact i.in_disk; exact s.valid.fits a (i.holes.mem_iff.mpr (List.mem_append.mpr (Or.inr v)))
  matching := by
    intro q j; rcases List.mem_cons.mp j with rfl|w; swap
    · apply DiskReading.Slot.Matches.congr q (s.valid.matching q (i.holes.mem_iff.mpr
            (List.mem_append.mpr (Or.inr w))))
      exact fun x p => (outerSheet_exterior i x (mt (@EmbeddedBall.inside_sub _ _ _ _ B x)
            (Set.disjoint_right.mp i.apart (subset_holeBodies w p)))).symm
    constructor
    · rw [←FramedSubmanifold.frame_ne, (outerSheet_interior i _ (B.center_body ℬ)).self_of_nhds, FramedSubmanifold.frame_ne]; exact mt ((G.cone.mem_pushforward_apply C (B.disk_subset_source (by simp : (0 : AmbientSpace) ∈ closedDisk 4))).mp) G.zero_not_mem_cone
    intro z k u
    filter_upwards [(C).open_source.mem_nhds (B.disk_subset_source k),
        ((C).continuousAt (B.disk_subset_source k)).eventually (outerSheet_interior i _
          (mem_image_of_mem _ k))] with y t v
    apply ContinuousLinearMap.ext; intro r
    exact (DFunLike.congr_fun v _).trans (G.cone.pushforward_frame_apply C t r)
  outerCollar := fun y t => (outerSheet_exterior i _ (mt (@Subset.trans _ _ _ _ B.inside_sub i.in_disk y) t)).trans (s.valid.outerCollar _ t)
  compact := (exterior_support i x).symm ▸ s.body_compact.inter_right B.inside_open.isClosed_compl } }

lemma insertParent_body : (insertParent i x).body = s.body \ B.inside := exterior_support i x

lemma restricted_body (h : AmbientSpace) (v : h ∈ closedDisk 4) :
    h ∈ i.restrictedDiagram.body ↔ B.chart h ∈ s.body := by
 have j : h ∈ (C).source := B.disk_subset_source v; have q : C h ∈ B.body := mem_image_of_mem _ v
 have a : h∈ i.restrictedDiagram.sheet.support ↔ B.chart h∈(S).support := by rw [←FramedSubmanifold.frame_ne,(rim_frame i v).self_of_nhds,FramedSubmanifold.frame_ne]; exact s.sheet.mem_pushforward _ j
 have e : C h ∉ slotInteriors r :=
   Set.disjoint_left.mp (i.apart.mono_right (Puncture.interiors_subset_bodies _)) q
 unfold Filling.body; simp only [Set.mem_inter_iff, Set.mem_compl_iff, a, interiors_union i,
  mem_union, or_iff_left e, and_iff_left v, and_iff_left (Metric.ball_subset_closedBall (i.in_disk q) : B.chart h ∈ closedDisk 4)]
 rw [i.mem_holes_iff v]; rfl

open EulerShift

private lemma rim_support (z : ThreeSphere) :
    B.chart z.val ∈ (insertParent i x).body ↔ z ∈ G.sheet.support := by
 rw [insertParent_body]; have c : B.chart z.val ∈ B.boundary := mem_image_of_mem _ z.prop; have u := B.boundary_sub c
 constructor
 · intro p; exact (mem_ballSurface_iff i.restrictedDiagram.toIndexed.ball z).1 ((script_body _) ▸ ((restricted_body i _ (Metric.sphere_subset_closedBall z.prop)).2 p.1))
 intro p; exact ⟨(restricted_body i _ (Metric.sphere_subset_closedBall z.prop)).1 ((script_body _).symm ▸ (mem_ballSurface_iff i.restrictedDiagram.toIndexed.ball z).2 p), disjoint_right.mp B.inside_disj_boundary c⟩

private lemma body_union :
    s.body = (insertParent i x).body∪ B.chart '' EulerShift.ballSurface
      i.restrictedDiagram.toIndexed.ball := by
 rw [insertParent_body, ← script_body]; ext z; constructor
 · intro t; by_cases v : z ∈ B.inside; swap; exact Or.inl ⟨t, v⟩
   obtain ⟨z, m, rfl⟩ := v; exact Or.inr ⟨z, (restricted_body i _ (Metric.ball_subset_closedBall m)).2 t, rfl⟩
 exact fun t => t.elim (fun p => p.1) (by rintro ⟨z, v, rfl⟩; exact (restricted_body i _ v.2).1 v)

lemma degree_insertParent (k : HasEulerShift H) (v : H.Label G i.restrictedDiagram.degree) :
    s.degree = (insertParent i v).degree := by
 let b := insertParent i v
 have d : Disjoint B.inside (insertParent i v).body :=
   Set.disjoint_right.mpr (fun x k => (show x ∈ s.body\B.inside from insertParent_body i v ▸ k).2)
 have c :=
   shift_substitution B i.restrictedDiagram.toIndexed.ball b.body_compact
     ((script_body b).symm ▸ ballSurface_finiteCohomology b.toIndexed.ball) d (rim_support i v)
     (body_union i v)
 have j :
     ((insertParent i v).holes.map DiskReading.Slot.deg).sum =
       i.restrictedDiagram.degree+(r.map DiskReading.Slot.deg).sum := rfl
 have e : (i.restrictedDiagram.holes.map DiskReading.Slot.deg)=(l.map DiskReading.Slot.deg) := by rw [restricted_inputs,List.map_map]; exact congrArg (fun f:DiskReading.Slot H→ Bidegree=> l.map f) (funext fun x=> pullbackInput_degree x)
 unfold exteriorShift ballShift at c; rw [← script_body] at c
 rw [degree_surface s k, degree_surface _ k, j]
 rw (occs := .pos [1]) [degree_surface i.restrictedDiagram k]
 rw [ (i.holes.map DiskReading.Slot.deg).sum_eq, List.map_append, List.sum_append, e,
    show ((0:ℤ),-Topology.AlexanderSpanier.χ s.body)=(0,-Topology.AlexanderSpanier.χ i.restrictedDiagram.body)+(0,-Topology.AlexanderSpanier.χ b.body) from Prod.ext (by change (0:ℤ)=0+0; simp) (by rw [c]; change _=_+_; exact add_comm ..)]; unfold b; abel

end Decomposition

end

end OAI.Geometry.Skein.BallContraction

/-! ## Evaluating on a bounded set of arities -/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

variable {H : BallOperations} {F G : FramedLink} {s : DiskReading.Filling H F}
  {l r : List (DiskReading.Slot H)} {B : AmbientBall}
namespace GradedPermutation
variable {i j k : Bidegree} {U : FramedLink}

def castLabel (p : i = j) (x : H.Label U i) : H.Label U j := p ▸ x

lemma include_cast (p : i = j) (x : H.Label U i) :
    includeLabel H U j (castLabel p x) = includeLabel H U i x := by
  cases p; rfl

lemma include_eq_iff (p : i = j) (x : H.Label U i) (y : H.Label U j) :
    includeLabel H U i x = includeLabel H U j y ↔ castLabel p x = y := by
 rw [← include_cast p]; exact (show Injective (includeLabel ..) from DFinsupp.single_injective).eq_iff

lemma ball_cast (p : i = j) (x : H.Label U i) :
    (⟨B, U, i, x⟩ : DiskReading.Slot H) = ⟨B, U, j, castLabel p x⟩ := by
  cases p; rfl

variable (l r)

def permSign {l r : List (DiskReading.Slot H)} (q : l.Perm r) :=
  (SignedPerm.of_perm DiskReading.Slot.h q).choose

lemma permSign_spec {l r : List (DiskReading.Slot H)} (p : l.Perm r) :
    SignedPerm DiskReading.Slot.h l r (permSign p) :=
  (SignedPerm.of_perm DiskReading.Slot.h p).choose_spec

lemma inputs_nodup (s : DiskReading.Filling H F) : s.holes.Nodup := s.valid.apart.imp (by
 intro u v i p; subst v; exact disjoint_left.mp i (u.port.center_body ℬ) (u.port.center_body ℬ) )

lemma permSign_unique {r : List (DiskReading.Slot H)} (p : s.holes.Perm r) {c}
    (e : SignedPerm DiskReading.Slot.h s.holes r c) :
    permSign p = c :=
  (permSign_spec p).unique e (inputs_nodup _)

lemma degree_perm (k : EulerShift.HasEulerShift H) {s t : DiskReading.Filling H G}
    (h : s.sheet = t.sheet) (p : s.holes.Perm t.holes) :
    s.degree = t.degree := by
 rw [degree_surface _ k, degree_surface _ k, (p.map DiskReading.Slot.deg).sum_eq, Filling.body, Filling.body, h, show slotInteriors s.holes = slotInteriors t.holes from (by unfold slotInteriors; simp_rw [p.mem_iff])]

lemma body_eq_of_reparam {v z : DiskReading.Slot H} (h : v.Reparam z) :
    v.deg = z.deg ∧ v.port.body = z.port.body ∧ v.port.inside = z.port.inside := by
 obtain ⟨t⟩ := h
 exact ⟨(congrArg DiskReading.Slot.deg t.label).symm, t.reparam.body, t.reparam.inside⟩

lemma regions_eq_of_reparam {l r : List (DiskReading.Slot H)}
    (e : List.Forall₂ DiskReading.Slot.Reparam l r) :
    (l.map DiskReading.Slot.deg) = (r.map DiskReading.Slot.deg) ∧ holeBodies l = holeBodies r ∧ slotInteriors l =
      slotInteriors r := by
 induction e with
 | nil=> exact ⟨rfl,rfl,rfl⟩
 | cons h x ih=> simp only [List.map_cons,Decomposition.interiors_cons,Decomposition.bodies_cons,(body_eq_of_reparam h).1,(body_eq_of_reparam h).2.1, (body_eq_of_reparam h).2.2,ih.1,ih.2.1,ih.2.2,and_self]

lemma degree_reparam (k : EulerShift.HasEulerShift H) {s t : DiskReading.Filling H G}
    (e : s.Reparam t) :
    s.degree = t.degree := by
 obtain ⟨u, h⟩ := e; have p := regions_eq_of_reparam u; rw [degree_surface _ k, degree_surface _ k, p.1, show s.body = t.body from ?_]
 ext x; unfold Filling.body; simp only [Set.mem_inter_iff, ←p.2.2, mem_compl_iff]; by_cases i : x ∈ slotInteriors s.holes; simp [i]; rw [←FramedSubmanifold.frame_ne, h i, FramedSubmanifold.frame_ne]

end GradedPermutation
open GradedPermutation
open Decomposition (insertParent)

structure Evaluation (H : BallOperations) where
  value {K : FramedLink} (s : DiskReading.Filling H K) : H.Label K s.degree

namespace Evaluation
variable (e : Evaluation H) (i : Within B G l r s)

def gradedValue (s : DiskReading.Filling H F) : Fiber H F := includeLabel H _ _ (e.value s)

def contract := insertParent i (e.value i.restrictedDiagram)

def signedValue : Fiber H F := permSign i.holes • e.gradedValue (e.contract i)

lemma signedValue_eq {c : ℂ} (v : SignedPerm DiskReading.Slot.h s.holes (l++r) c) :
    signedValue e i = c • e.gradedValue (e.contract i) := by
  unfold signedValue; rw [permSign_unique i.holes v]

def HasAtMost {K} (s : DiskReading.Filling H K) (n : ℕ) := s.holes.length ≤ n

lemma contract_length : (e.contract i).holes.length = r.length+1 := rfl

abbrev parentBall (h : DiskReading.Filling H G) (B : AmbientBall) :=
  Slot.mk B G h.degree (e.value h)

lemma contract_inputs : (e.contract i).holes = e.parentBall i.restrictedDiagram B :: r := rfl

end Evaluation
open Evaluation
variable {e : Evaluation H} {n : ℕ}

/-- Geometry of the extension works from low-arity "cap" rules only. -/
structure EvaluationLaws (e : Evaluation H) (n : ℕ) : Prop where
  gradedPerm {K : FramedLink} {c} {f g : DiskReading.Filling H K} : SignedPerm DiskReading.Slot.h f.holes g.holes c → HasAtMost f n → f.sheet = g.sheet → e.gradedValue f = c • e.gradedValue g
  linear {K : FramedLink} {c d} {f g h : DiskReading.Filling H K} : LinearAt c d f g h → HasAtMost f n → e.gradedValue f = c • e.gradedValue g + d • e.gradedValue h
  reparam {K : FramedLink} {f g : DiskReading.Filling H K} : f.Reparam g → HasAtMost f n → e.gradedValue f = e.gradedValue g
  binaryContraction {K L : FramedLink} {F : DiskReading.Filling H L} {l r : List (DiskReading.Slot H)} {B : AmbientBall} : ∀ i : Within B K l r F, l.length ≤ 2→ HasAtMost F n → r.length+1 ≤ n → e.gradedValue F = e.signedValue i

namespace Contraction

lemma hasAtMost_iff (s : DiskReading.Filling H F) (n : ℕ) {l r} (i : s.holes.Perm (l++r)) :
    HasAtMost s n ↔ l.length+r.length ≤ n := by
  rw [HasAtMost, i.length_eq, List.length_append]

variable (i : Within B G l r s)
include i

lemma restricted_sheet_eq {t : DiskReading.Filling H F} {l' r'} (q : Within B G l' r' t)
    (h : EqOn s.sheet.frame t.sheet.frame B.body) :
    i.restrictedDiagram.sheet = q.restrictedDiagram.sheet := by
 apply FramedSubmanifold.ext_frame; funext x; by_cases k : x ∈ disk 4; swap
 · exact (i.restrictedDiagram.valid.outerCollar _ k).self_of_nhds.trans
     (q.restrictedDiagram.valid.outerCollar _ k).self_of_nhds.symm
 have v : x ∈ closedDisk 4 := Metric.ball_subset_closedBall k
 rw [(Decomposition.rim_frame i v).self_of_nhds, (Decomposition.rim_frame q v).self_of_nhds, s.sheet.pushforward_frame _ (show x ∈ _ from (show x ∈ B.chart.source from B.disk_subset_source v)), t.sheet.pushforward_frame _ (show x ∈ _ from (show x ∈ B.chart.source from B.disk_subset_source v)), show t.sheet.frame (B.chart.symm.symm x) = _ from (h (mem_image_of_mem _ v)).symm]; rfl

lemma outer_sheet_eq {t : DiskReading.Filling H F} {l' r'} (q : Within B G l' r' t)
    (h : EqOn s.sheet.frame t.sheet.frame B.insideᶜ) :
    Decomposition.outerSheet i = Decomposition.outerSheet q := by
 apply FramedSubmanifold.ext_frame; funext x; by_cases k : x ∈ B.inside; swap
 · rw [(Decomposition.outerSheet_exterior i _ k).self_of_nhds, (Decomposition.outerSheet_exterior q _ k).self_of_nhds]; exact h k
 rw [(Decomposition.outerSheet_interior i _ (B.inside_sub k)).self_of_nhds,
     (Decomposition.outerSheet_interior q _ (B.inside_sub k)).self_of_nhds]

lemma enclosure_of_perm (p : DiskReading.Filling H F) (v : s.holes.Perm p.holes)
    (e : s.sheet = p.sheet) :
    Within B G l r p :=
 ⟨i.in_disk, v.symm.trans i.holes, i.holes_subset_inside, i.apart, e ▸ i.on_rim⟩

lemma signed_perm {t : DiskReading.Filling H F} {c : ℂ} (q : Within B G l r t)
    (v : SignedPerm DiskReading.Slot.h s.holes t.holes c) (w : s.sheet = t.sheet) :
    e.signedValue i = c • e.signedValue q := by
 have p : i.restrictedDiagram = q.restrictedDiagram := Filling.ext (by rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs]) (restricted_sheet_eq i q (by rw [w]; exact fun _ _ => rfl))
 have s' : e.contract i = e.contract q := Filling.ext (by rw [contract_inputs, contract_inputs, p]) (outer_sheet_eq i q (by rw [w]; exact fun _ _ => rfl))
 rw [signedValue, signedValue, GradedPermutation.permSign_unique i.holes
     (v.trans (permSign_spec q.holes)), mul_smul, s']
-- Allow permute left and right independently.
lemma permute_inputs {l' r'} (p : l.Perm l') (q : r.Perm r') : Within B G l' r' s :=
 ⟨i.in_disk, i.holes.trans (p.append q), (show holeBodies l = holeBodies l' from (by unfold holeBodies; simp_rw [p.mem_iff])) ▸ i.holes_subset_inside, (show holeBodies r = holeBodies r' from (by unfold holeBodies; simp_rw [q.mem_iff])) ▸ i.apart, i.on_rim⟩

lemma permute_outer {r'} (p : r.Perm r') (d : Within B G l r' s)
    (k : BallContraction.EvaluationLaws e n) (v : r.length+1 ≤ n) :
 e.signedValue i = e.signedValue d := by
 have t : i.restrictedDiagram = d.restrictedDiagram :=
   Filling.ext (by rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs])
     (restricted_sheet_eq i d (fun _ _ => rfl))
 have z : SignedPerm DiskReading.Slot.h (e.contract i).holes (e.contract d).holes (permSign p) := by rw [contract_inputs,contract_inputs,t]; exact (permSign_spec p).prefixWith [_]
 rw [signedValue, signedValue, k.gradedPerm z (by rw [HasAtMost, contract_length]; exact v) (outer_sheet_eq i d (fun _ _ => rfl)), smul_smul, ← permSign_unique d.holes ((permSign_spec i.holes).trans ((permSign_spec p).prefixWith _))]

lemma permute_inner {l'} (p : l.Perm l') (d : Within B G l' r s)
    (k : BallContraction.EvaluationLaws e n) (g : EulerShift.HasEulerShift H)
    (v : r.length+1 ≤ n) (w : l.length ≤ n) : e.signedValue i = e.signedValue d := by
 have u :
     SignedPerm DiskReading.Slot.h i.restrictedDiagram.holes d.restrictedDiagram.holes
       (permSign p) := by
    rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs]; apply SignedPerm.map; rw [show DiskReading.Slot.h ∘ Decomposition.pullbackInput B = DiskReading.Slot.h (H := H) from funext fun x => congrArg Prod.fst (Decomposition.pullbackInput_degree x)]; exact permSign_spec p
 have h := restricted_sheet_eq i d (fun _ _ => rfl)
 have v₀ : HasAtMost i.restrictedDiagram n:= by rw [HasAtMost,Decomposition.restricted_length]; exact w
 have v₁ := k.gradedPerm u v₀ h
 let y := castLabel (degree_perm g h u.perm) (e.value i.restrictedDiagram)
 have y_eq : y = permSign p • (e.value d.restrictedDiagram) :=
   (GradedPermutation.include_eq_iff (degree_perm g h u.perm) ..).mp
     (v₁.trans (map_smul (includeLabel ..) _ _).symm)
 have m : LinearAt (permSign p) 0 (e.contract i) (e.contract d) (e.contract d) :=
   ⟨[], r, B, G, d.restrictedDiagram.degree, e.value d.restrictedDiagram,
       e.value d.restrictedDiagram, ?_, rfl, rfl, outer_sheet_eq i d (fun _ _ => rfl),
       outer_sheet_eq i d (fun _ _ => rfl)⟩
 · rw [signedValue, signedValue, k.linear m (by unfold HasAtMost; rw [contract_length]; exact v), zero_smul, add_zero, smul_smul, ←permSign_unique d.holes ((permSign_spec i.holes).trans ((permSign_spec p).suffixWith r))]
 rw [zero_smul, add_zero, contract_inputs, ← y_eq, List.nil_append]; exact congrArg (·::r) (ball_cast (degree_perm g h u.perm) (e.value i.restrictedDiagram))

end Contraction

end

end OAI.Geometry.Skein.BallContraction

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

variable {H : BallOperations}

abbrev ReparamIdentity (H : BallOperations) := ∀ L j, H.reparam (LinkEquiv.refl L) j = LinearMap.id

open Evaluation
namespace Nested
variable {F G T : FramedLink} {s : DiskReading.Filling H F} {B C : AmbientBall}
  {l w r : List (DiskReading.Slot H)}
variable (e : Evaluation H) (i : Within B G l (w++r) s) (k : Within C T (l++w) r s)
  (p : B.body ⊆ C.inside)
local notation "V" => B.body
local notation "W" => C.inside

include k p
lemma outerAfterContraction :
    Within C T (e.parentBall i.restrictedDiagram B :: w) r (e.contract i) := by
 constructor
 · exact k.in_disk
 · exact (show List.Perm ((e.parentBall i.restrictedDiagram B)::(w++r)) _ from .refl _)
 · rw [Decomposition.bodies_cons]; refine union_subset p ?_; exact subset_union_right.trans ((Puncture.holeBodies_append l w) ▸ k.holes_subset_inside)
 · exact k.apart
 intro x v; exact (Decomposition.outerSheet_exterior i _ (mt (fun t => p (B.inside_sub t)) (Set.disjoint_right.mp C.inside_disj_boundary v))).trans (k.on_rim x v)
omit k
abbrev innerBall (p : B.body ⊆ C.inside) :=
  B.place C.chart.symm (ℬ.preservesOrientation_symm C.preserves_orientation)
    (p.trans (C.inside_sub.trans C.body_sub_target))

omit p in
private lemma pullback_bodies {C : AmbientBall} {l : List (DiskReading.Slot H)}
    (q : holeBodies l ⊆ C.chart.target) :
    holeBodies (l.map (Decomposition.pullbackInput C)) = C.chart.symm '' holeBodies l := by
 induction l with
 | nil=> simp [holeBodies]
 | cons a l ih=>
   rw [List.map_cons, Decomposition.bodies_cons, Decomposition.bodies_cons, image_union, ih]; swap; exact subset_union_right.trans ((Decomposition.bodies_cons) ▸ q)
   erw [Decomposition.pullbackInput_eq, Slot.rechart_port, EmbeddedBall.place_body]; exact (subset_holeBodies List.mem_cons_self).trans q

lemma innerBall_subset : (innerBall p).body ⊆ disk 4 := by
 rw [innerBall, EmbeddedBall.place_body]
 rintro _ ⟨y, j, rfl⟩; obtain ⟨z, t, rfl⟩ := p j; rw [C.chart.symm_apply_apply (C.disk_subset_source (Metric.ball_subset_closedBall t))]; exact t
local notation "Y₁" => innerBall p
local notation "L₁" => l.map (Decomposition.pullbackInput C)
local notation "W₁" => w.map (Decomposition.pullbackInput C)
variable {x : AmbientSpace}
include i k
omit k in
private lemma inside_target : holeBodies l ⊆ C.chart.target :=
  ((i.holes_subset_inside.trans B.inside_sub).trans p).trans (C.inside_sub.trans C.body_sub_target)

omit i p in
lemma inner_inputs :
    k.restrictedDiagram.holes = l.map (Decomposition.pullbackInput C) ++ w.map
      (Decomposition.pullbackInput C) := by
  rw [Decomposition.restricted_inputs, List.map_append]

lemma innerRestriction :
    Within (innerBall p) G (l.map (Decomposition.pullbackInput C))
      (w.map (Decomposition.pullbackInput C)) k.restrictedDiagram := by
 have y := k.holes_subset_inside; rw [Puncture.holeBodies_append] at y; have t := inside_target i p
 have t' : holeBodies w ⊆ C.chart.target :=
   (subset_union_right.trans y).trans (C.inside_sub.trans C.body_sub_target)
 constructor
 · exact innerBall_subset p
 · rw [inner_inputs k]
 · rw [pullback_bodies t, innerBall, EmbeddedBall.place_inside]; exact image_mono i.holes_subset_inside
 · rw [pullback_bodies t', innerBall, EmbeddedBall.place_body]
   have d : Disjoint V (holeBodies w) :=
     i.apart.mono_right ((Puncture.holeBodies_append w r).symm ▸ subset_union_left)
   rw [Set.disjoint_left]; rintro _ ⟨x, j, rfl⟩ ⟨y, v, u⟩
   exact Set.disjoint_left.mp d j (C.chart.symm.injOn_source (t' v)
       (C.body_sub_target (C.inside_sub (p j))) u ▸ v)
 intro x j; have g := C.disk_subset_source (Metric.ball_subset_closedBall (innerBall_subset p ((innerBall p).boundary_sub j)))
 apply EventuallyEq.trans (Decomposition.rim_frame k (Metric.ball_subset_closedBall
       (innerBall_subset p ((innerBall p).boundary_sub j))))
 rw [innerBall, EmbeddedBall.place_boundary] at j; obtain ⟨v, j, rfl⟩ := j
 change (s.sheet.pushforward C.chart.symm).frame =ᶠ[_] (G.cone.pushforward (B.chart.trans C.chart.symm)).frame; rw [← FramedSubmanifold.pushforward_pushforward];
 have h := i.on_rim v j; have m := C.chart.apply_symm_apply (C.body_sub_target (C.inside_sub (p (B.boundary_sub j))))
 filter_upwards [C.chart.continuousAt g |>.eventually (show ∀ᶠ y in 𝓝 (C.chart (C.chart.symm v)),
       s.sheet.frame y = (G.cone.pushforward B.chart).frame y from m.symm ▸ h),
     C.chart.open_source.mem_nhds g] with x p j
 rw [s.sheet.pushforward_frame C.chart.symm (show x ∈ _ from j), (G.cone.pushforward B.chart).pushforward_frame _ (show x ∈ _ from (show x ∈ C.chart.symm.target from j))]; exact congrArg (fun v => ContinuousLinearMap.comp v _) p
local notation "i₁" => innerRestriction i k p

omit k i p

private lemma frame_pullback_congr {S T : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace
      AmbientSpace AmbientSpace} (p : FramedSubmanifold AmbientSpace AmbientSpace 2)
    (x : AmbientSpace) (h : x ∈ S.source) (u : x ∈ T.source)
    (e : (S : AmbientSpace→AmbientSpace)=ᶠ[𝓝 x] T) : (p.pushforward S.symm).frame x =
      (p.pushforward T.symm).frame x := by
 rw [p.pushforward_frame _ (show x ∈ _ from (show x ∈ S.symm.target from h)), p.pushforward_frame _ (show x ∈ _ from (show x ∈ T.symm.target from u))]; change (_ : _→L[ℝ]_) = (p.frame (T x)).comp (T.tangent x); rw [show S.symm.symm x = T x from e.self_of_nhds, show S.symm.symm.tangent x = T.tangent x from tangent_congr _ _ e]
include p
lemma inner_mapsTo {x : AmbientSpace} (h : x ∈ closedDisk 4) : (innerBall p).chart x ∈ disk 4 :=
  innerBall_subset p (mem_image_of_mem _ h)

lemma chart_comp (x : AmbientSpace) (i : x ∈ closedDisk 4) :
    (C.chart ∘ (innerBall p).chart)=ᶠ[𝓝 x] B.chart := by
 filter_upwards [(innerBall p).chart.open_source.mem_nhds
     ((innerBall p).disk_subset_source i)] with y v
 exact C.chart.apply_symm_apply (show B.chart y ∈ C.chart.target from v.2)
include k i
lemma frame_restriction_eq :
    i.restrictedDiagram.sheet = (innerRestriction i k p).restrictedDiagram.sheet := by
 apply FramedSubmanifold.ext_frame; funext x
 by_cases z : x ∈ disk 4; swap
 · exact (i.restrictedDiagram.valid.outerCollar _ z).self_of_nhds.trans
     ((i₁).restrictedDiagram.valid.outerCollar _ z).self_of_nhds.symm
 let h := Metric.ball_subset_closedBall z; let H := Metric.ball_subset_closedBall (inner_mapsTo p h)
 rw [(Decomposition.rim_frame i h).self_of_nhds, (Decomposition.rim_frame i₁ h).self_of_nhds]
 let R := (innerBall p).chart
 change _ = (k.restrictedDiagram.sheet.pushforward R.symm).frame x
 have u : x ∈ R.source := (innerBall p).disk_subset_source h
 have q := Decomposition.rim_frame k H
 have j : (s.sheet.pushforward C.chart.symm).pushforward R.symm = s.sheet.pushforward (R.trans C.chart).symm := (by rw [FramedSubmanifold.pushforward_pushforward]; rfl)
 have d :=
   frame_pullback_congr (S := R.trans C.chart) s.sheet x ⟨u, C.disk_subset_source H⟩
     (B.disk_subset_source h) (show ((R.trans C.chart) : AmbientSpace→AmbientSpace)=ᶠ[𝓝 x]
       B.chart from chart_comp p x h)
 rw [← d, ←j, FramedSubmanifold.pushforward_frame _ R.symm u, FramedSubmanifold.pushforward_frame _ R.symm u]; exact congrArg (fun v => ContinuousLinearMap.comp v _) q.self_of_nhds.symm
-- Compute holes up to chart germ.
private lemma input_pullback_comp (a : DiskReading.Slot H) (u : a ∈ l) :
    Slot.Same (Decomposition.pullbackInput B a) (Decomposition.pullbackInput (innerBall p)
        (Decomposition.pullbackInput C a)) := by
 have b := i.body_subset_target u; have g := (subset_holeBodies u).trans (inside_target i p)
 have m : Decomposition.pullbackInput C a ∈ L₁ := List.mem_map_of_mem u
 have t := (i₁).body_subset_target m
 rw [Decomposition.pullbackInput_eq _ _ g] at t ⊢; rw [Decomposition.pullbackInput_eq _ _ t, Decomposition.pullbackInput_eq B a b]
 refine ⟨rfl, ?_⟩
 intro x z; let P := a.port; have e : P.body ⊆ B.body := (subset_holeBodies u).trans (i.holes_subset_inside.trans B.inside_sub)
 have w : x ∈ (P.chart.trans C.chart.symm).source :=
   ⟨P.disk_subset_source z, g (mem_image_of_mem _ z)⟩
 filter_upwards [(P.chart.trans C.chart.symm).open_source.mem_nhds w] with v k
 change B.chart.symm (P.chart v) = B.chart.symm (C.chart (C.chart.symm (P.chart v)))
 rw [C.chart.apply_symm_apply (show P.chart v ∈ C.chart.target from k.2)]

lemma restrictions_equivalent (h0 : ReparamIdentity H) :
    i.restrictedDiagram.Reparam (innerRestriction i k p).restrictedDiagram := by
 refine ⟨?_, fun x _ => congrArg (fun z : FramedSubmanifold AmbientSpace AmbientSpace 2 => z.frame
       x) (frame_restriction_eq i k p)⟩
 rw [Decomposition.restricted_inputs i, Decomposition.restricted_inputs i₁, List.map_map]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x u => DiskReading.Slot.reparam_of_same h0 (input_pullback_comp i k p x u)))

lemma contraction_restriction (e' : EulerShift.HasEulerShift H) (h0 : ReparamIdentity H)
    (b : e.gradedValue i.restrictedDiagram = e.gradedValue
      (innerRestriction i k p).restrictedDiagram) :
    e.contract (innerRestriction i k p) = (outerAfterContraction e i k p).restrictedDiagram := by
 apply Filling.ext
 · have η : i.restrictedDiagram.degree = (i₁).restrictedDiagram.degree :=
     GradedPermutation.degree_reparam e' (restrictions_equivalent i k p h0)
   rw [contract_inputs, Decomposition.restricted_inputs, List.map_cons,
       Decomposition.pullbackInput_eq C (e.parentBall i.restrictedDiagram B)
       (p.trans (C.inside_sub.trans C.body_sub_target))]
   exact congrArg (· :: W₁) (((show e.parentBall i.restrictedDiagram Y₁ =
           e.parentBall (i₁).restrictedDiagram Y₁ from (GradedPermutation.ball_cast η
           (e.value i.restrictedDiagram)).trans (congrArg _
           ((GradedPermutation.include_eq_iff η _ _).mp b))).symm))
 apply FramedSubmanifold.ext_frame; funext z; by_cases u : z ∈ disk 4; swap
 · exact ((e.contract i₁).valid.outerCollar z u).self_of_nhds.trans
     (((outerAfterContraction e i k p).restrictedDiagram.valid.outerCollar z u).self_of_nhds).symm
 have m := Metric.ball_subset_closedBall u; have g := C.disk_subset_source m
 rw [(Decomposition.rim_frame (outerAfterContraction e i k p) m).self_of_nhds]
 change (Decomposition.outerSheet i₁).frame z = ((Decomposition.outerSheet i).pushforward
     C.chart.symm).frame z
 by_cases t : z ∈ (innerBall p).inside
 · have h : C.chart z ∈ B.inside := by
     rw [innerBall, EmbeddedBall.place_inside] at t; obtain ⟨x, l, rfl⟩ := t; rw [C.chart.apply_symm_apply (C.body_sub_target (C.inside_sub (p (B.inside_sub l))))]; exact l
   rw [(Decomposition.outerSheet_interior i₁ _ ((Y₁).inside_sub t)).self_of_nhds,
       show G.cone.pushforward ((innerBall p).chart) = (G.cone.pushforward B.chart).pushforward
       C.chart.symm from (FramedSubmanifold.pushforward_pushforward ..).symm]
   rw [(Decomposition.outerSheet i).pushforward_frame C.chart.symm g, (G.cone.pushforward B.chart).pushforward_frame _ g]; exact congrArg (fun v => ContinuousLinearMap.comp v _) (Decomposition.outerSheet_interior i _ (B.inside_sub h)).self_of_nhds.symm
 have h: C.chart z∉ B.inside:= by intro v; apply t; rw [innerBall,EmbeddedBall.place_inside]; exact ⟨_,v,C.chart.symm_apply_apply g⟩
 rw [(Decomposition.outerSheet_exterior i₁ _ t).self_of_nhds,
     (Decomposition.rim_frame k m).self_of_nhds]
 rw [FramedSubmanifold.pushforward_frame _ C.chart.symm g, FramedSubmanifold.pushforward_frame _ C.chart.symm g]; exact congrArg (fun v => ContinuousLinearMap.comp v _) (Decomposition.outerSheet_exterior i _ h).self_of_nhds.symm

lemma contract_twice (e' : EulerShift.HasEulerShift H) (h0 : ReparamIdentity H)
    (v : e.gradedValue i.restrictedDiagram = e.gradedValue
      (innerRestriction i k p).restrictedDiagram)
    (b : e.gradedValue k.restrictedDiagram = e.signedValue (innerRestriction i k p)) :
      e.contract (outerAfterContraction e i k p) = e.contract k := by
 have f := contraction_restriction e i k p e' h0 v; have m := (Decomposition.degree_insertParent i₁ e' (e.value (i₁).restrictedDiagram)).trans (congrArg DiskReading.Filling.degree f)
 rw [signedValue_eq _ i₁ (show SignedPerm DiskReading.Slot.h k.restrictedDiagram.holes
       (L₁++W₁) 1 from (inner_inputs k).symm ▸ .refl _), one_smul, f] at b
 apply Filling.ext
 · rw [contract_inputs, contract_inputs]; apply congrArg (·::r); exact ((GradedPermutation.ball_cast m (e.value k.restrictedDiagram)).trans (congrArg _ ((GradedPermutation.include_eq_iff m _ _).mp b))).symm
 exact Contraction.outer_sheet_eq (outerAfterContraction e i k p) k
   (fun z u => (Decomposition.outerSheet_exterior i _ (mt (fun t => p (B.inside_sub t))
         u)).self_of_nhds)

variable {e}

lemma signedValue_nested (e' : EulerShift.HasEulerShift H) (h0 : ReparamIdentity H)
    (c : e.gradedValue i.restrictedDiagram = e.gradedValue
      (innerRestriction i k p).restrictedDiagram)
    (d : e.gradedValue k.restrictedDiagram = e.signedValue (innerRestriction i k p))
    (m : e.gradedValue (e.contract i) = e.signedValue (outerAfterContraction e i k p)) :
      e.signedValue i = e.signedValue k := by
 rw [signedValue_eq _ (outerAfterContraction e i k p) (.refl _), one_smul,
     contract_twice e i k p e' h0 c d] at m
 rw [signedValue, signedValue, GradedPermutation.permSign_unique i.holes
     (show SignedPerm _ _ _ _ from ?_), m]
 simpa [List.append_assoc] using GradedPermutation.permSign_spec k.holes

lemma signedValue_nested_succ {n} (A : BallContraction.EvaluationLaws e n)
    (e' : EulerShift.HasEulerShift H) (h0 : ReparamIdentity H) (b : l.length = 2)
    (d : w.length+1 ≤ 2) (y : 3 ≤ n)
    (v : s.holes.length ≤ n+1) : e.signedValue i = e.signedValue k := by
 rw [i.holes.length_eq, List.length_append, List.length_append, b] at v
 refine signedValue_nested i k p e' h0 (A.reparam (restrictions_equivalent i k p h0) (by rw [HasAtMost, Decomposition.restricted_length]; omega)) (A.binaryContraction i₁ ?_ ?_ ?_) (A.binaryContraction (outerAfterContraction e i k p) ?_ ?_ ?_)
 · rw [List.length_map]; omega
 · rw [HasAtMost, Decomposition.restricted_length, List.length_append]; omega
 · rw [List.length_map]; omega
 · rw [List.length_cons]; exact d
 · rw [HasAtMost, contract_length, List.length_append]; omega
 omega

end Nested

end

end OAI.Geometry.Skein.BallContraction

/-! ## Crossing of disjoint cuts -/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Evaluation Contraction
namespace Disjoint
variable {H : BallOperations} {F G K : FramedLink} {s : DiskReading.Filling H F} {B C : AmbientBall}
  {l w r : List (DiskReading.Slot H)}
variable (i : Within B G l (w++r) s) (j : Within C K w (l++r) s) (k : _root_.Disjoint B.body C.body)
  (e : Evaluation H)

include j k

lemma encloseAfterContraction :
    Within C K w (e.parentBall i.restrictedDiagram B::r) (e.contract i) := by
 constructor
 · exact j.in_disk
 · change List.Perm (e.parentBall i.restrictedDiagram B:: (w++r)) _; exact List.perm_middle.symm
 · exact j.holes_subset_inside
 · rw [Decomposition.bodies_cons]; exact disjoint_left.mpr fun _ u a => a.elim (disjoint_right.mp k u) (disjoint_left.mp (j.apart.mono_right (by rw [Puncture.holeBodies_append]; exact subset_union_right)) u)
 exact fun t p => (Decomposition.outerSheet_exterior i t (disjoint_right.mp
       (k.mono_left B.inside_sub) (C.boundary_sub p))).trans (j.on_rim t p)
local notation "X" => encloseAfterContraction i j k e

lemma restriction_eq :
    (encloseAfterContraction i j k e).restrictedDiagram = j.restrictedDiagram := by
 apply Filling.ext
 · rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs]
 exact restricted_sheet_eq X j fun t p => (Decomposition.outerSheet_exterior i _
     (disjoint_right.mp (k.mono_left B.inside_sub) p)).self_of_nhds
local notation "A" => encloseAfterContraction j i k.symm e
lemma sheet_commutes :
    (e.contract (encloseAfterContraction i j k e)).sheet =
      (e.contract (encloseAfterContraction j i k.symm e)).sheet := by
 apply FramedSubmanifold.ext_frame; funext x; change (Decomposition.outerSheet X).frame x = (Decomposition.outerSheet A).frame x; by_cases p : x ∈ B.inside
 · rw [(Decomposition.outerSheet_exterior X x (disjoint_left.mp (k.mono B.inside_sub C.inside_sub) p)).self_of_nhds, (Decomposition.outerSheet_interior A x (B.inside_sub p)).self_of_nhds]; exact (Decomposition.outerSheet_interior i x (B.inside_sub p)).self_of_nhds
 rw [(Decomposition.outerSheet_exterior A _ p).self_of_nhds]
 by_cases t : x ∈ C.inside; swap
 · rw [(Decomposition.outerSheet_exterior X _ t).self_of_nhds]; exact (Decomposition.outerSheet_exterior i _ p).self_of_nhds.trans (Decomposition.outerSheet_exterior j _ t).self_of_nhds.symm
 exact (Decomposition.outerSheet_interior X x (C.inside_sub t)).self_of_nhds.trans
   (Decomposition.outerSheet_interior j _ (C.inside_sub t)).self_of_nhds.symm

-- Separate n and `SignedPerm` so can use with partially established rule.
variable {e}
local notation "κ" => koszulSign (weight DiskReading.Slot.h l) (weight DiskReading.Slot.h w)
lemma signedValue_commutes {n : ℕ} (v : ∀ {K : FramedLink} {c' f g}, SignedPerm DiskReading.Slot.h
      (f : DiskReading.Filling H K).holes (g : DiskReading.Filling H K).holes c' →
      HasAtMost (f : DiskReading.Filling H K) n → f.sheet = (g : DiskReading.Filling H K).sheet→
      e.gradedValue f = c' • e.gradedValue g)
    (a : e.gradedValue (e.contract i) = e.signedValue (encloseAfterContraction i j k e))
    (b : e.gradedValue (e.contract j) = e.signedValue (encloseAfterContraction j i k.symm e))
      (h : r.length+2 ≤ n) : e.signedValue i = e.signedValue j := by
 have v₀ : SignedPerm DiskReading.Slot.h (e.contract i).holes _ κ := (
   show SignedPerm DiskReading.Slot.h (e.contract i).holes
     (w++ (e.parentBall i.restrictedDiagram B::r)) κ from (by
     rw [contract_inputs]; simpa [Decomposition.restricted_weight i, DiskReading.Slot.h, List.append_assoc] using (SignedPerm.block DiskReading.Slot.h [e.parentBall i.restrictedDiagram B] w).suffixWith r))
 have v₁ :
     SignedPerm DiskReading.Slot.h (e.contract j).holes
       (l++ (e.parentBall j.restrictedDiagram C::r)) κ := by
     rw [contract_inputs]; rw [koszulSign_symm]; simpa [Decomposition.restricted_weight j, DiskReading.Slot.h, List.append_assoc] using (SignedPerm.block DiskReading.Slot.h [e.parentBall j.restrictedDiagram C] l).suffixWith r
 have v₂ :
     SignedPerm DiskReading.Slot.h (e.contract (encloseAfterContraction i j k e)).holes
       (e.contract (encloseAfterContraction j i k.symm e)).holes κ := by
   rw [contract_inputs, contract_inputs, restriction_eq i j k e, restriction_eq j i k.symm e, Decomposition.restricted_weight i, Decomposition.restricted_weight j, koszulSign_symm]; exact SignedPerm.swap [] (e.parentBall j.restrictedDiagram C) (e.parentBall i.restrictedDiagram B) r
 have j₁ : GradedPermutation.permSign j.holes = GradedPermutation.permSign i.holes* κ :=
   GradedPermutation.permSign_unique j.holes ((GradedPermutation.permSign_spec i.holes).trans
       (by simpa [List.append_assoc] using (SignedPerm.block DiskReading.Slot.h l w).suffixWith r))
 let Y := e.gradedValue (e.contract (encloseAfterContraction j i k.symm e))
 rw [e.signedValue_eq X v₀] at a; rw [e.signedValue_eq A v₁] at b
 unfold signedValue; rw [a, b, j₁, mul_smul, v v₂ (by rw [HasAtMost, contract_length, List.length_cons]; exact h) (sheet_commutes i j k e)]

lemma signedValue_disjoint {n : ℕ} (a : BallContraction.EvaluationLaws e n) (b : l.length = 2)
    (h : w.length = 2) (p : s.holes.length ≤ n+1) :
    e.signedValue i = e.signedValue j := by
 rw [(i.holes.length_eq), List.length_append, List.length_append, b, h] at p
 refine signedValue_commutes i j k (fun x y z => a.gradedPerm x y z) ?_ ?_ (by omega)
 · exact a.binaryContraction (encloseAfterContraction i j k e) (by omega) (by rw [HasAtMost, contract_length, List.length_append]; omega) (by rw [List.length_cons]; omega)
 exact a.binaryContraction (encloseAfterContraction j i k.symm e) (by omega) (by rw [HasAtMost, contract_length, List.length_append]; omega) (by rw [List.length_cons]; omega)

end Disjoint

end

end OAI.Geometry.Skein.BallContraction
