import OAI.Geometry.ExoticSphere.Diagram.LocalExchange
import OAI.Geometry.Skein.FramedCurve.Union

/-!
Motions and crossing exchanges restricted to a region are transported along embeddings and combined
with disjoint exterior strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

variable {M N : OpenManifold 3} {o : Orientation.Field M} {e : Orientation.Field N}

/-- A motion in a specified region. -/
abbrev MotionIn (u : Set M.X) (x y : Ribbon M) : Prop :=
  Ribbon.IsotopicIn (fun i => i.s ⊆ u) x y

abbrev Cut (o : Orientation.Field M) (t : Fin 3 → Ribbon M) : Prop :=
  RealizesTriple o (fun i => (t i).s) (fun i => (t i).v)

structure CrossingIn (o : Orientation.Field M) (u : Set M.X) (t : Fin 3 → Ribbon M) : Prop where
  in_set (i) : (t i).s ⊆ u
  show_in :
    ∃ w f, RepresentsCrossing o (fun i => (t i).s) (fun i => (t i).v) w f ∧ f '' w.prism.block ⊆ u

variable {u v : Set M.X} {t : Fin 3 → Ribbon M} {x y : Ribbon M}

lemma Cut.any (h : Cut o t) : CrossingIn o univ t :=
  let ⟨_, _, k⟩ := h; ⟨fun _ => subset_univ _, _, _, k, subset_univ _⟩

lemma CrossingIn.cut (h : CrossingIn o u t) : Cut o t :=
  let ⟨_, _, k, _⟩ := h.show_in; ⟨_, _, k⟩

lemma CrossingIn.subset (h : CrossingIn o u t) (uv : u ⊆ v) : CrossingIn o v t :=
  let ⟨_, _, k, l⟩ := h.show_in; ⟨fun i => (h.in_set i).trans uv, _, _, k, l.trans uv⟩

lemma MotionIn.subset (h : MotionIn u x y) (uv : u ⊆ v) : MotionIn v x y :=
  h.mono (fun _ h => h.trans uv)

structure GenerationRules (o : Orientation.Field M) (u : Set M.X) (P : Ribbon M → Prop) : Prop where
  motionIn {x y : _} : MotionIn u x y → P y → P x
  frame {x y : Ribbon M} : x.s ⊆ u → x.s = y.s → P y → P x
  cut {t : _} : CrossingIn o u t → P (t 0) → P (t 2) → P (t 1)

lemma GenerationRules.sub {P} (h : GenerationRules o v P) (uv : u ⊆ v) : GenerationRules o u P :=
  ⟨fun f => h.motionIn (f.subset uv), fun n => h.frame (n.trans uv), fun c => h.cut (c.subset uv)⟩

structure RegionEmbedding {M N : OpenManifold 3} (o : Orientation.Field M) (u : Set M.X)
    (e : Orientation.Field N) where
  f : M.X → N.X
  positive : ∀ x ∈ u, Manifold.Orientation.PreservesOrientationAt o e f x
  inj : InjOn f u

namespace RegionEmbedding
variable (p : RegionEmbedding o u e)

lemma imm {a} (h : a ∈ u) : ImmersionAt M N p.f a :=
  LocalDiffeoAt.immersionAt (p.positive _ h).regular

def area : Set N.X := p.f '' u

variable [T2Space N.X]

def link (x : Ribbon M) (h : x.s ⊆ u) : Ribbon N :=
  x.map p.f (fun _ m => p.imm (h m)) (p.inj.mono h)

lemma link_s (h : x.s ⊆ u) : (p.link x h).s = p.f '' x.s := rfl

lemma link_v (h : x.s ⊆ u) {a} (m : a ∈ x.s) :
    (p.link x h).v (p.f a) = derivAt M N p.f a (x.v a) :=
  Ribbon.map_v m

lemma sub (h : x.s ⊆ u) : (p.link x h).s ⊆ p.area := image_mono h

lemma mem (h : x.s ⊆ u) {a} (m : a ∈ u) : p.f a ∈ (p.link x h).s ↔ a ∈ x.s := by
  refine ⟨?_, fun n => ⟨_, n, rfl⟩⟩
  rintro ⟨b, n, q⟩
  exact p.inj (h n) m q ▸ n

lemma cut (h : CrossingIn o u t) : CrossingIn e p.area (fun i => p.link (t i) (h.in_set i)) := by
  refine ⟨fun i => p.sub _, ?_⟩
  obtain ⟨w, f, k, l⟩ := h.show_in
  refine ⟨_, _, k.place l p.positive p.inj ?_ ?_, ?_⟩
  · intro i x m
    exact ⟨p.mem _ m, p.link_v _⟩
  · intro i x nx
    exact ⟨⟨fun m => (nx (p.sub _ m)).elim, fun m => (nx (p.sub _ m)).elim⟩,
      fun m => (nx (p.sub _ m)).elim⟩
  · rw [image_comp]
    exact image_mono l

lemma move (h : MotionIn u x y) : MotionIn p.area (p.link x h.start) (p.link y h.stop) := by
  obtain ⟨r, rfl, rfl, k, q⟩ := h
  obtain ⟨b, i, w⟩ := k.map (f := p.f ∘ Prod.snd)
    (fun _ d _ a => smoothAt_snd.comp_smoothMap (p.imm (q _ d a)).smoothAt)
    (fun _ d _ a => p.imm (q _ d a))
    (fun _ d => p.inj.mono (q _ d))
  refine ⟨b, w _ seg_zero, w _ seg_one, i, ?_⟩
  intro t mt
  rw [w _ mt]
  exact p.sub (q _ mt)

lemma generationRules {P : Ribbon N → Prop} (h : GenerationRules e p.area P) :
    GenerationRules o u (fun x => ∀ m, P (p.link x m)) where
  motionIn f q _ := h.motionIn (p.move f) (q _)
  frame m eq q _ := h.frame (p.sub m) (by exact congrArg (p.f '' ·) eq) (q (eq ▸ m))
  cut c q r _ := h.cut (p.cut c) (q _) (r _)

end RegionEmbedding

section Spectator
variable [T2Space M.X] {b : Ribbon M}

lemma CrossingIn.union (h : CrossingIn o u t) (d : Disjoint u b.s) :
    CrossingIn o (u ∪ b.s) (fun i => (t i).union b (d.mono_left (h.in_set i))) := by
  refine ⟨fun i => union_subset_union_left _ (h.in_set i), ?_⟩
  obtain ⟨w, f, k, n⟩ := h.show_in
  refine ⟨w, f, ⟨k.proper, k.positive, k.inj, ?_, ?_, ?_⟩, n.trans subset_union_left⟩
  · intro i x m
    exact ((or_iff_left (disjoint_left.mp d (n ⟨x, m, rfl⟩)))).trans (k.screen i x m)
  · intro i x m
    obtain ⟨r, p, q⟩ := k.up i x m
    exact ⟨r, p, (Ribbon.union_left _ (k.maps m)).trans q⟩
  · intro i
    filter_upwards [k.outside i] with x h
    refine ⟨or_congr h.1 Iff.rfl, ?_⟩
    rintro (m|m)
    · rw [Ribbon.union_left _ m, Ribbon.union_left _ (h.1.mpr m)]
      exact h.2 m
    · rw [Ribbon.union_right _ m, Ribbon.union_right _ m]

lemma MotionIn.both {s t : Ribbon M} (h : MotionIn u x y) (k : MotionIn v s t) (d : Disjoint u v) :
    MotionIn (u ∪ v) (x.union s (d.mono h.start k.start)) (y.union t (d.mono h.stop k.stop)) := by
  obtain ⟨_, rfl, rfl, i, x⟩ := h
  obtain ⟨_, rfl, rfl, j, y⟩ := k
  obtain ⟨r, n, q⟩ := Ribbon.smoothFamily_union i j (fun _ m => d.mono (x _ m) (y _ m))
  refine ⟨_, q _ seg_zero, q _ seg_one, n, ?_⟩
  intro t m
  rw [q _ m]
  exact union_subset_union (x _ m) (y _ m)

lemma MotionIn.union (h : MotionIn u x y) (d : Disjoint u b.s) :
    MotionIn (u ∪ b.s) (x.union b (d.mono_left h.start)) (y.union b (d.mono_left h.stop)) :=
  h.both (Ribbon.IsotopicIn.self Subset.rfl) d

lemma GenerationRules.union {P : Ribbon M → Prop} (h : GenerationRules o (u ∪ b.s) P)
    (d : Disjoint u b.s) :
    GenerationRules o u (fun x => ∀ disj, P (x.union b disj)) where
  motionIn f q _ := h.motionIn (f.union d) (q _)
  frame m eq q _ := h.frame (union_subset_union_left _ m)
    (by exact congrArg (· ∪ b.s) eq)
    (q (d.mono_left (eq ▸ m)))
  cut c q r _ := h.cut (c.union d) (q _) (r _)

end Spectator

lemma RegionEmbedding.pull [T2Space N.X] [T2Space M.X] (p : RegionEmbedding o u e) (op : IsOpen u)
    {y : Ribbon N} (h : y.s ⊆ p.area) : ∃ x m, p.link x m = y := by
  cases isEmpty_or_nonempty M.X
  · refine ⟨Ribbon.empty M, empty_subset _, Ribbon.ext ?_ ?_⟩
    · ext a
      constructor
      · rintro ⟨x, _⟩; exact isEmptyElim x
      intro b
      obtain ⟨x, _⟩ := h b
      exact isEmptyElim x
    · rintro a ⟨x, _⟩; exact isEmptyElim x
  let g := invFunOn p.f u
  have i {a} (m : a ∈ y.s) : ImmersionAt N M g a := by
    obtain ⟨b, n, rfl⟩ := h m
    exact (LocalDiffeoAt.of_left (g := g) (p.positive _ n).regular
        (eventually_of_mem (op.mem_nhds n)
      fun _ nb => p.inj.leftInvOn_invFunOn nb)).immersionAt
  have j : LeftInvOn p.f g p.area := SurjOn.rightInvOn_invFunOn Subset.rfl
  have k : MapsTo g y.s u := SurjOn.mapsTo_invFunOn h
  let x := y.map g (fun _ m => i m) (j.injOn.mono h)
  have m : x.s ⊆ u := k.image_subset
  have s : (p.link x m).s = y.s :=
    calc (p.link x m).s = (p.f ∘ g) '' y.s := (image_comp ..).symm
      _ = id '' y.s := EqOn.image_eq (fun _ n => j (h n))
      _ = _ := image_id _

  refine ⟨_, _, Ribbon.ext s ?_⟩
  have oa : IsOpen p.area := LocalDiffeoAt.isOpen_image u op (fun _ n => (p.positive _ n).regular)
  intro a n
  have l := s ▸ n
  have ga : g a ∈ x.s := ⟨_, l, rfl⟩
  calc
    _ = (p.link x m).v (p.f (g a)) := congrArg _ (j (h l)).symm
    _ = derivAt M N p.f (g a) (x.v (g a)) := p.link_v m ga
    _ = derivAt M N p.f (g a) (derivAt N M g a (y.v a)) := congrArg _ (Ribbon.map_v l)
    _ = derivAt N N (p.f ∘ g) a (y.v a) := by
      rw [(p.imm (m ga)).smoothAt.d_comp (i l).smoothAt]; rfl
    _ = _ := by
      have q : p.f ∘ g =ᶠ[𝓝 a] id :=
        eventually_of_mem (oa.mem_nhds (h l)) (fun _ n => j n)
      rw [d_congr q, d_id]; rfl

end Diagram

end

end OAI.Geometry.ExoticSphere
