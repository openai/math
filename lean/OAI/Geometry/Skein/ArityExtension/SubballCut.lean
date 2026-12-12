import OAI.Geometry.Skein.BallSplitting

/-!
Cutting out a subball leaves a linear map from its boundary labels to the ambient evaluation. The
cut law composes this map with evaluation of the inner filling.
-/

/-! ## Local language for the arity extension problem -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

abbrev AmbientBall (S : Ambient) := EmbeddedBall S.orientation

def ballPiece (f : AmbientBall S) (L : FramedLink) : Region S :=
  ⟨f.body, f.inside, f.body_closed, f.inside_open, f.inside_sub,
      fun _ => (L.cone.pushforward f.chart).frame, 1⟩

lemma boundary_ballPiece (f : AmbientBall S) (L : FramedLink) :
    (ballPiece f L).edge = f.boundary := by
  change f.body\f.inside = f.boundary
  rw [f.body_eq, union_sdiff_left, sdiff_eq_left.mpr f.inside_disj_boundary.symm]

abbrev BallFilling (f : AmbientBall S) (L : FramedLink) := Region.Filling (ballPiece f L)

variable {f : AmbientBall S} {L : FramedLink} {F : BallFilling f L} {f' : AmbientBall S}
  {K : FramedLink}
    {r l : List (SeparatingCut.Slot S)}

/-- Ordered front group, strictly enclosed and aligned in root. -/
abbrev SubballCut (F : BallFilling f L) (r l : List (SeparatingCut.Slot S)) (f' : AmbientBall S)
    (K : FramedLink) :=
  BallCut F l r f' K

namespace SubballCut
variable (v : SubballCut F r l f' K)

include v in
lemma cutDomain_eq :
    f'.body\holes F.slots = F.puncturedRegion∩ f'.body ∧ f'.body\holes F.slots =
      f'.body\holes r := by
  constructor
  · ext x; exact ⟨fun ⟨p, i⟩ => ⟨⟨f.inside_sub (v.ball_subset p), i⟩, p⟩, fun ⟨⟨_, p⟩, i⟩ => ⟨i, p⟩⟩
  rw [v.slots_eq, holes_append, ←sdiff_sdiff, sdiff_eq_left.mpr
      (v.outside_disjoint.mono sdiff_subset (holes_subset l))]

def inner : BallFilling f' K where
  slots := r
  sheet := F.sheet
  apart := (List.pairwise_append.mp (v.slots_eq ▸ F.apart)).1
  bodies := v.inside_subset
  matchSlots s p := F.matchSlots _ (v.slots_eq.symm ▸ List.mem_append_left _ p)
  bound := by
    change IsCompact (F.sheet.support ∩ (f'.body\holes r))
    rw [←v.cutDomain_eq.2, v.cutDomain_eq.1, ←inter_assoc]
    exact F.bound.inter_right f'.body_closed
  collar x p := v.matches_link x ((boundary_ballPiece _ _ : (ballPiece f' K).edge = _) ▸ p)

variable (j : Bidegree) (x : S.ballData.Label K j)

def collapse := v.exterior.attachLabel j x

lemma slots_collapse : (v.collapse j x).slots = Slot.mk f' K j x :: l := rfl

lemma frame_collapse_outside {y} (i : y ∉ f'.inside) :
    (v.collapse j x).frame=ᶠ[𝓝 y] F.frame := v.exterior.attachLabel_outside j x i

lemma frame_collapse_inside {y} (i : y ∈ f'.body) :
    (v.collapse j x).frame=ᶠ[𝓝 y] (K.cone.pushforward f'.chart).frame :=
  v.exterior.inside (fun _ p => (v.matches_link _ p).symm) i

lemma sheet_collapse_congr {l' r'} {F' : BallFilling f L} {v' : SubballCut F' r' l' f' K}
    {k : Bidegree} {y : S.ballData.Label K k} (i : F.sheet = F'.sheet) :
    (v.collapse j x).sheet = (v'.collapse k y).sheet :=
  FramedSubmanifold.ext_frame _ _ (funext fun y' => by
    by_cases p : y' ∈ f'.inside
    · exact (v.frame_collapse_inside j x (f'.inside_sub p)).self_of_nhds.trans
        (v'.frame_collapse_inside _ _ (f'.inside_sub p)).self_of_nhds.symm
    change (v.collapse j x).frame _ = (v'.collapse k y).frame _
    rw [show _ = _ from (v.frame_collapse_outside _ _ p).self_of_nhds, show _ =
        _ from (v'.frame_collapse_outside _ _ p).self_of_nhds]
    exact congrArg (fun t => FramedSubmanifold.frame t y') i)

end SubballCut

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {f a b : AmbientBall S} {L A B : FramedLink} {F : BallFilling f L}
  {r k l : List (SeparatingCut.Slot S)}
    (ba : a.body ⊆ b.inside)
    (v : SubballCut F (r++k) l b B) (u : SubballCut F r (k++l) a A)

include v u ba

lemma restrictCut : SubballCut v.inner r k a A where
  ball_subset := ba
  slots_eq := rfl
  inside_subset := u.inside_subset
  outside_disjoint := u.outside_disjoint.mono_right ((bodies_append _ _).symm ▸ subset_union_left)
  matches_link := u.matches_link

omit ba u in
lemma extendCut (c : SubballCut v.inner r k a A) : SubballCut F r (k++l) a A where
  ball_subset := c.ball_subset.trans (b.inside_sub.trans v.ball_subset)
  slots_eq := v.slots_eq.trans (List.append_assoc ..)
  inside_subset := c.inside_subset
  outside_disjoint := by
    rw [bodies_append]
    exact disjoint_union_right.mpr ⟨c.outside_disjoint, v.outside_disjoint.mono_left
        (c.ball_subset.trans b.inside_sub)⟩
  matches_link := c.matches_link

variable {j : Bidegree} (x : S.ballData.Label A j)

lemma cutAfterCollapse :
    SubballCut (u.collapse j x) (Slot.mk a A j x::k) l b B where
  ball_subset := v.ball_subset
  slots_eq := rfl
  inside_subset := by
    have t := v.inside_subset
    simp only [bodies_cons, bodies_append, union_subset_iff] at *
    exact ⟨ba, t.2⟩
  outside_disjoint := v.outside_disjoint
  matches_link y p := (u.frame_collapse_outside j x (mt (fun i => ba (a.inside_sub i)) (disjoint_right.mp b.inside_disj_boundary p))).trans (v.matches_link y p)

lemma inner_cutAfterCollapse :
    (cutAfterCollapse ba v u x).inner = (restrictCut ba v u).collapse j x := by
  ext1; exacts [rfl, rfl]

lemma collapse_cutAfterCollapse (i : Bidegree) (y : S.ballData.Label B i) :
    (cutAfterCollapse ba v u x).collapse i y = v.collapse i y := by
  ext1
  · exact rfl
  apply FramedSubmanifold.ext_frame; funext z
  by_cases p : z ∈ b.inside
  · exact ((cutAfterCollapse ba v u x).frame_collapse_inside i y
        (b.inside_sub p)).self_of_nhds.trans (v.frame_collapse_inside _ _
        (b.inside_sub p)).self_of_nhds.symm
  have n : z ∉ a.inside := mt (fun i => ba (a.inside_sub i)) p
  exact ((cutAfterCollapse ba v u x).frame_collapse_outside _ _ p).self_of_nhds.trans
    ((u.frame_collapse_outside _ _ n).self_of_nhds.trans (v.frame_collapse_outside _ _ p).self_of_nhds.symm)

omit ba v
variable (w : SubballCut (u.collapse j x) (Slot.mk a A j x::k) l b B)
include w

lemma body_subset_of_collapse : a.body ⊆ b.inside :=
  ball_subset_interior (s := Slot.mk a A j x) w.inside_subset List.mem_cons_self

lemma cutBeforeCollapse : SubballCut F (r++k) l b B where
  ball_subset := w.ball_subset
  slots_eq := u.slots_eq.trans (List.append_assoc ..).symm
  inside_subset := by
    have h := w.inside_subset
    rw [bodies_cons, union_subset_iff] at h
    rw [bodies_append]
    exact union_subset (u.inside_subset.trans (a.inside_sub.trans h.1)) h.2

  outside_disjoint := w.outside_disjoint
  matches_link y p := (u.frame_collapse_outside j x (mt (fun i => body_subset_of_collapse u x w (a.inside_sub i))
    (disjoint_right.mp b.inside_disj_boundary p))).symm.trans (w.matches_link y p)

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {f g : AmbientBall S} {L : FramedLink} {F : BallFilling f L} {G : BallFilling g L}
open DiskReading.Filling

structure DiskIsotopy where
  diffeo : DiskDiffeomorph
  oriented : ℬ.PreservesOrientation ℬ diffeo.toPartialDiffeomorph
  isotopy : Skein.Isotopy diffeo
  supported : ∀ x ∉ disk 4, ∀ᶠ y in 𝓝 x, ∀ t, isotopy.step t y = y

namespace DiskIsotopy
variable (d : DiskIsotopy)

lemma eventuallyEq_id {x} (h : x ∉ disk 4) : d.diffeo=ᶠ[𝓝 x] (id : AmbientSpace→AmbientSpace) := by
  filter_upwards [d.supported x h] with y i
  rw [← d.isotopy.ends, i 1]; rfl

lemma mem_disk_iff (x : AmbientSpace) : d.diffeo x ∈ disk 4 ↔ x ∈ disk 4 :=
  ⟨fun h => by
     by_contra m; exact m ((show d.diffeo x = x from (d.eventuallyEq_id m).self_of_nhds) ▸ h),
   fun h => by
     by_contra m; exact m (d.diffeo.injective ((d.eventuallyEq_id m).self_of_nhds) |>.symm ▸ h)⟩

lemma mem_closedDisk_iff (x : AmbientSpace) : d.diffeo x ∈ closedDisk 4 ↔ x ∈ closedDisk 4 := by
  by_cases i : x ∈ disk 4
  · exact iff_of_true (Metric.ball_subset_closedBall ((d.mem_disk_iff x).mpr i))
      (Metric.ball_subset_closedBall i)
  exact (d.eventuallyEq_id i).self_of_nhds ▸ Iff.rfl

def refl : DiskIsotopy where
  diffeo := Diffeomorph.refl ..
  oriented := by
    change ℬ.PreservesOrientation ℬ (Manifold.PartialDiffeomorph.refl AmbientSpace AmbientSpace)
    rw [Manifold.ChartOrientation.chart_preservesOrientation_iff]; intro x _
    change 0 < ((Manifold.PartialDiffeomorph.refl AmbientSpace AmbientSpace).tangent x).det; rw [tangent_refl]; change (0 : ℝ) < (LinearMap.id : AmbientSpace→ₗ[ℝ]AmbientSpace).det; simp
  isotopy := {
    step _ := Diffeomorph.refl ..
    starts := rfl
    ends := rfl
    smooth := contMDiff_snd
    smooth_inv := contMDiff_snd }
  supported _ _ := Eventually.of_forall (fun _ _ => rfl)

end DiskIsotopy

abbrev AmbientChart (S : Ambient) := Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace S.X S.X

def TransportsSlot (ψ : AmbientChart S) (s t : SeparatingCut.Slot S) :=
  t = ⟨t.port, s.link, s.deg, s.label⟩ ∧
  ∀ x ∈ closedDisk 4, (ψ ∘ s.port.chart)=ᶠ[𝓝 x] t.port.chart

lemma TransportsSlot.image_bodies {ψ : AmbientChart S} {r s : List (SeparatingCut.Slot S)}
    (p : List.Forall₂ (TransportsSlot ψ) r s) :
    ψ '' bodies r = bodies s := by
  induction p with
  | nil => simp
  | @cons a b _ _ i _ h =>
    rw [bodies_cons, bodies_cons, image_union, h]
    exact congrArg (fun x => x∪_) (by
      rw [EmbeddedBall.body, EmbeddedBall.body, image_image]; exact EqOn.image_eq
        (fun x w => (i.2 x w).self_of_nhds))

structure FillingTransport (F : BallFilling f L) (G : BallFilling g L) where
  diskIsotopy : DiskIsotopy
  chart : AmbientChart S
  oriented : S.orientation.PreservesOrientation S.orientation chart
  body_subset_source : f.body ⊆ chart.source
  chart_comp : ∀ x ∈ closedDisk 4, (chart ∘ f.chart)=ᶠ[𝓝 x] (g.chart ∘ diskIsotopy.diffeo)
  transports_slots : List.Forall₂ (TransportsSlot chart) F.slots G.slots
  frame_germ : ∀ x ∈ f.body, G.frame =ᶠ[𝓝 (chart x)] (F.sheet.pushforward chart).frame

namespace FillingTransport
variable (c : FillingTransport F G)

lemma mem_inside {x} (p : x ∈ f.inside) : c.chart x ∈ g.inside := by
  obtain ⟨y, q, rfl⟩ := p
  exact ⟨_, (c.diskIsotopy.mem_disk_iff y).mpr q,
      (c.chart_comp y (Metric.ball_subset_closedBall q)).self_of_nhds.symm⟩

open SubballCut

lemma frame_move_congr {Z Y : FramedSubmanifold AmbientSpace S.X 2} (ψ : AmbientChart S)
    {x} (i : x ∈ ψ.source) (t : Z.frame=ᶠ[𝓝 x] Y.frame) :
    (Z.pushforward ψ).frame=ᶠ[𝓝 (ψ x)] (Y.pushforward ψ).frame := by
  apply (ψ.eventually_iff_comp i).mpr
  filter_upwards [ψ.open_source.mem_nhds i, t] with w j k
  ext a : 1
  obtain ⟨a, rfl⟩ := (ψ.tangentIso j).surjective a
  change (Z.pushforward ψ).frame (ψ w) (ψ.tangent w _) = (Y.pushforward ψ).frame (ψ w)
    (ψ.tangent w _)
  rw [Z.pushforward_frame_apply ψ j, Y.pushforward_frame_apply ψ j, k]

variable {a : AmbientBall S} {A : FramedLink} {r l r' l' : List (SeparatingCut.Slot S)}
    (v : SubballCut F r l a A) (o : G.slots = r'++l')
    (n : List.Forall₂ (TransportsSlot c.chart) r r')
    (m : List.Forall₂ (TransportsSlot c.chart) l l')

def pushBall :=
  a.place c.chart c.oriented ((v.ball_subset.trans f.inside_sub).trans c.body_subset_source)

include o n m in
lemma pushCut : SubballCut G r' l' (c.pushBall v) A where
  ball_subset := by
    rw [pushBall, EmbeddedBall.place_body]
    exact image_subset_iff.mpr (fun _ i => c.mem_inside (v.ball_subset i))
  slots_eq := o
  inside_subset := by rw [pushBall,EmbeddedBall.place_inside,← TransportsSlot.image_bodies n]; exact image_mono v.inside_subset

  outside_disjoint := by
    have h := F.bodies
    rw [v.slots_eq, bodies_append, union_subset_iff] at h
    have h : bodies l ⊆ f.body := h.2.trans f.inside_sub
    rw [pushBall, EmbeddedBall.place_body, ← TransportsSlot.image_bodies m]
    rw [Set.disjoint_left]
    rintro _ ⟨x, i, rfl⟩ ⟨y, k, j⟩
    cases c.chart.injOn_source (c.body_subset_source (h k)) (c.body_subset_source (f.inside_sub (v.ball_subset i))) j
    exact Set.disjoint_left.mp v.outside_disjoint i k
  matches_link y i := by
    rw [pushBall, EmbeddedBall.place_boundary] at i
    obtain ⟨y, t, rfl⟩ := i
    let w := f.inside_sub (v.ball_subset (a.boundary_sub t))
    refine (c.frame_germ y w).trans ((frame_move_congr c.chart (c.body_subset_source w)
          (v.matches_link y t)).trans ?_)
    rw [FramedSubmanifold.pushforward_pushforward]; exact EventuallyEq.rfl

variable (u : SubballCut G r' l' (c.pushBall v) A)

include n in
def inner : FillingTransport v.inner u.inner where
  diskIsotopy := DiskIsotopy.refl
  chart := c.chart
  oriented := c.oriented
  body_subset_source := (v.ball_subset.trans f.inside_sub).trans c.body_subset_source
  chart_comp _ _ := Eventually.of_forall (fun _ => rfl)
  transports_slots := n
  frame_germ x i := c.frame_germ x (f.inside_sub (v.ball_subset i))

variable (j : Bidegree) (y : S.ballData.Label A j)

include m in
def collapse : FillingTransport (v.collapse j y) (u.collapse j y) where
  diskIsotopy := c.diskIsotopy
  chart := c.chart
  oriented := c.oriented
  body_subset_source := c.body_subset_source
  chart_comp := c.chart_comp
  transports_slots := .cons ⟨rfl, fun _ _ => EventuallyEq.rfl⟩ m
  frame_germ x i := by
    have h := c.body_subset_source i
    by_cases k : x ∈ a.body
    · have t : c.chart x∈(c.pushBall v).body := by rw [pushBall,EmbeddedBall.place_body];exact mem_image_of_mem _ k
      have g :=
        frame_move_congr c.chart h (Z := (v.collapse j y).sheet) (v.frame_collapse_inside j y k)
      refine (u.frame_collapse_inside j y t).trans (EventuallyEq.trans ?_ g.symm)
      rw [FramedSubmanifold.pushforward_pushforward]; exact EventuallyEq.rfl
    have t : c.chart x ∉ (c.pushBall v).inside := by
      rw [pushBall, EmbeddedBall.place_inside]; rintro ⟨x', i, r⟩
      cases c.chart.injOn_source (c.body_subset_source (f.inside_sub (v.ball_subset (a.inside_sub i)))) h r
      exact k (a.inside_sub i)
    exact (u.frame_collapse_outside j y t).trans
      ((c.frame_germ x i).trans (frame_move_congr c.chart (Z := (v.collapse j y).sheet) (Y := F.sheet) h
        (v.frame_collapse_outside j y (mt (fun i => a.inside_sub i) k))).symm)

end FillingTransport

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

abbrev Evaluation (S : Ambient) :=
  {f : AmbientBall S} → {L : FramedLink} → BallFilling f L → Fiber S.ballData L

variable {f : AmbientBall S} {L : FramedLink} {F G : BallFilling f L} {a : AmbientBall S}
  {A : FramedLink}
    {r l : List (SeparatingCut.Slot S)}

structure LinearEvaluation (S : Ambient) where
  eval : Evaluation S
  linear_first {f : _} {L : _} {F G J : BallFilling f L} {m : List (SeparatingCut.Slot S)} (a : AmbientBall S) (A : FramedLink) (j : Bidegree)
    (x y : S.ballData.Label A j) (c d : ℂ) :
    F.slots = ⟨a, A, j, c • x + d • y⟩ :: m → G.slots = ⟨a, A, j, x⟩ :: m → J.slots = ⟨a, A, j, y⟩ :: m →
    F.sheet = G.sheet → F.sheet = J.sheet → eval F = c • eval G+d • eval J

namespace LinearEvaluation
variable (P : LinearEvaluation S) (v : SubballCut F r l a A) (j : Bidegree)

private def gradedCutMap : S.ballData.Label A j →ₗ[ℂ] Fiber S.ballData L where
  toFun x := P.eval (v.collapse j x)
  map_add' x y := by simpa using P.linear_first (F:=v.collapse j _) (G:=v.collapse j _) (J:=v.collapse j _) a A j x y 1 1 rfl rfl rfl rfl rfl
  map_smul' c x := by simpa using P.linear_first (F:=v.collapse j _) (G:=v.collapse j _) (J:=v.collapse j _) a A j x x c 0 rfl rfl rfl rfl rfl

def cutMap : Fiber S.ballData A →ₗ[ℂ] Fiber S.ballData L :=
  DirectSum.toModule ℂ _ _ (P.gradedCutMap v ·)

lemma cutMap_inclusion (x : S.ballData.Label A j) :
    P.cutMap v (includeLabel S.ballData A j x) = P.eval (v.collapse j x) :=
  DirectSum.toModule_lof ..

end LinearEvaluation

lemma fiber_linearMap_ext {α} [AddCommGroup α] [Module ℂ α] {e d : Fiber S.ballData L →ₗ[ℂ] α}
    (h : ∀ j x, e (includeLabel _ _ j x) = d (includeLabel _ _ j x)) : e = d :=
  DirectSum.linearMap_ext _ (fun j => LinearMap.ext (h j))

structure TruncatedEvaluation (S : Ambient) (N : ℕ) extends LinearEvaluation S where
  zero_of_gt {f : _} {L : _} {F : BallFilling f L} : N < F.slots.length → eval F = 0
  eval_reparam {f : _} {L : _} {F G : BallFilling f L} : F.Reparametrization G → eval F = eval G
  eval_swap {f : _} {L : _} {F G : BallFilling f L} (l r : List (SeparatingCut.Slot S)) (s t : SeparatingCut.Slot S) :
    F.slots = l++s::t::r → G.slots = l++t::s::r → F.sheet = G.sheet →
      eval F = koszulSign s.deg.1 t.deg.1 • eval G
  eval_transport {f g : _} {L : _} {F : BallFilling f L} {G : BallFilling g L} : FillingTransport F G → eval F = eval G
  eval_cut {f a : _} {L A : _} {F : BallFilling f L} {r l : List (SeparatingCut.Slot S)} (v : SubballCut F r l a A) :
    r.length+l.length ≤ N → l.length+1 ≤ N →
    eval F = toLinearEvaluation.cutMap v (eval v.inner)

variable {N : ℕ} (P : TruncatedEvaluation S N) (v : SubballCut F r l a A)

def evalCut (P : LinearEvaluation S) (v : SubballCut F r l a A) := P.cutMap v (P.eval v.inner)

end

end OAI.Geometry.Skein.ArityExtension
