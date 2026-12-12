import OAI.Geometry.ExoticSphere.Diagram.CrossingStencil
import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.TorusSlopes.SlopeLinks

/-!
Local crossing exchanges and removal of a hoop give an induction principle for framed links in a
region.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Decomposition Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

variable {M N : OpenManifold 3} {o : Orientation.Field M} {e : Orientation.Field N}

structure RemoveHoopIn (o : Orientation.Field M) (u : Set M.X) (x y : Ribbon M) : Prop where
  start : x.s ⊆ u
  show_in : ∃ (k : Prism) (p : RegionEmbedding spaceOrientation k.block o),
    p.area ⊆ u ∧
    IsConnected (k.block ∩ (p.f ⁻¹' x.s)) ∧
    (∃ z, ∀ a ∈ k.block, p.f a ∈ x.s →
      a ∈ k.center ∧ a.2 = z ∧ ∃ r : ℝ, 0 < r ∧
        x.v (p.f a) = r • derivAt ambientSpace M p.f a Diagram.vertical) ∧
    y.s = x.s \ p.area ∧ EqOn x.v y.v y.s

structure SkeinInduction (o : Orientation.Field M) (u : Set M.X) (P : Ribbon M → Prop) : Prop
    extends GenerationRules o u P where
  of_circle_removal {x y} : RemoveHoopIn o u x y → P y → P x

structure TorusInduction : Prop where
  toric {P} (h : SkeinInduction Skein.TorusSlopes.thickenedTorus.orientation univ P)
    (pile : ∀ s : Skein.TorusSlopes.OrderedSlopes, P s.link) :
    ∀ x, P x

variable {u v : Set M.X} {x y : Ribbon M} {P Q : Ribbon M → Prop}

lemma RemoveHoopIn.peel (h : RemoveHoopIn o u x y) : Ribbon.LocalPrism o x y :=
  let ⟨k, p, _, r⟩ := h.show_in; ⟨k, p.f, p.positive, p.inj, r⟩

lemma RemoveHoopIn.subset (h : RemoveHoopIn o u x y) (uv : u ⊆ v) : RemoveHoopIn o v x y :=
  let ⟨k, p, m, r⟩ := h.show_in; ⟨h.start.trans uv, k, p, m.trans uv, r⟩

lemma RemoveHoopIn.sub (h : RemoveHoopIn o u x y) : y.s ⊆ x.s := by
  obtain ⟨_, _, _, _, _, n, _⟩ := h.show_in
  rw [n]
  exact sdiff_subset

lemma RemoveHoopIn.stop (h : RemoveHoopIn o u x y) : y.s ⊆ u :=
  h.sub.trans h.start

lemma SkeinInduction.sub (h : SkeinInduction o v P) (uv : u ⊆ v) : SkeinInduction o u P :=
  ⟨h.toGenerationRules.sub uv, fun p => h.of_circle_removal (p.subset uv)⟩

lemma GenerationRules.congr (h : GenerationRules o u P) (e : ∀ x, x.s ⊆ u → (P x ↔ Q x)) :
    GenerationRules o u Q where
  motionIn f q := (e _ f.start).mp (h.motionIn f ((e _ f.stop).mpr q))
  frame m eq q := (e _ m).mp (h.frame m eq ((e _ (eq ▸ m)).mpr q))
  cut c q r := (e _ (c.in_set _)).mp (h.cut c ((e _ (c.in_set _)).mpr q)
    ((e _ (c.in_set _)).mpr r))

lemma SkeinInduction.congr (h : SkeinInduction o u P) (e : ∀ x, x.s ⊆ u → (P x ↔ Q x)) :
    SkeinInduction o u Q :=
  ⟨h.toGenerationRules.congr e, fun p q => (e _ p.start).mp (h.of_circle_removal p
        ((e _ p.stop).mpr q))⟩

namespace RegionEmbedding
variable (p : RegionEmbedding o u e)
variable {A : OpenManifold 3} {a : Orientation.Field A} {w : Set A.X}
variable (q : RegionEmbedding a w o)

def comp (h : q.area ⊆ u) : RegionEmbedding a w e where
  f := p.f ∘ q.f
  positive _ m := (q.positive _ m).comp (p.positive _ (h ⟨_, m, rfl⟩))
  inj := p.inj.comp q.inj (fun _ m => h ⟨_, m, rfl⟩)

lemma comp_area (h : q.area ⊆ u) : (p.comp q h).area = p.f '' q.area :=
  image_comp p.f q.f w

variable [T2Space N.X]

lemma peel (h : RemoveHoopIn o u x y) :
    RemoveHoopIn e p.area (p.link x h.start) (p.link y h.stop) := by
  obtain ⟨k, q, n, c, ⟨z, up⟩, eq, r⟩ := h.show_in
  refine ⟨p.sub _, k, p.comp q n, ?_, ?_, ⟨z, ?_⟩, ?_, ?_⟩
  · rw [comp_area]
    exact image_mono n
  · refine (congrArg IsConnected ?_).mp c
    ext a
    exact and_congr_right fun m => (p.mem h.start (n ⟨_, m, rfl⟩)).symm
  · intro a m b
    have t := n ⟨_, m, rfl⟩
    have d := (p.mem _ t).mp b
    obtain ⟨g, s, w, wp, wv⟩ := up a m d
    refine ⟨g, s, w, wp, ?_⟩
    change (p.link x h.start).v (p.f (q.f a)) = w • derivAt ambientSpace N
      (p.f ∘ q.f) a Diagram.vertical
    rw [link_v _ _ d, wv, map_smul, (p.imm t).smoothAt.d_comp (q.imm m).smoothAt]
    rfl
  · rw [comp_area, link_s, link_s, eq]
    apply subset_antisymm
    · rintro _ ⟨b, ⟨m, r⟩, rfl⟩
      refine ⟨⟨_, m, rfl⟩, ?_⟩
      rintro ⟨c, t, e⟩
      exact r ((p.inj (n t) (h.start m) e) ▸ t)
    · rintro _ ⟨⟨b, m, rfl⟩, r⟩
      exact ⟨_, ⟨m, fun t => r ⟨_, t, rfl⟩⟩, rfl⟩
  · rintro _ ⟨b, m, rfl⟩
    rw [link_v _ _ m, link_v _ _ (h.sub m), r m]

lemma skeinInduction {P : Ribbon N → Prop} (h : SkeinInduction e p.area P) :
    SkeinInduction o u (fun x => ∀ m, P (p.link x m)) :=
  ⟨p.generationRules h.toGenerationRules, fun c v _ => h.of_circle_removal (p.peel c) (v _)⟩

end RegionEmbedding

variable [T2Space M.X] {b : Ribbon M}

lemma RemoveHoopIn.union (h : RemoveHoopIn o u x y) (d : Disjoint u b.s) :
    RemoveHoopIn o (u ∪ b.s) (x.union b (d.mono_left h.start))
      (y.union b (d.mono_left h.stop)) := by
  obtain ⟨k, p, n, c, ⟨z, up⟩, eq, r⟩ := h.show_in
  have d' := d.mono_left n
  refine ⟨union_subset_union_left _ h.start, k, p, n.trans subset_union_left, ?_, ⟨z, ?_⟩, ?_, ?_⟩
  · refine (congrArg IsConnected ?_).mp c
    ext a
    exact and_congr_right fun m => (or_iff_left (disjoint_left.mp d' ⟨_, m, rfl⟩)).symm
  · intro a m t
    rcases t with l|l
    · rw [Ribbon.union_left _ l]
      exact up a m l
    · exact (disjoint_left.mp d' ⟨_, m, rfl⟩ l).elim
  · rw [Ribbon.union_s, Ribbon.union_s, eq]
    grind
  · rintro a (l|l)
    · rw [Ribbon.union_left _ (h.sub l), Ribbon.union_left _ l, r l]
    · rw [Ribbon.union_right _ l, Ribbon.union_right _ l]

lemma SkeinInduction.union (h : SkeinInduction o (u ∪ b.s) P) (d : Disjoint u b.s) :
    SkeinInduction o u (fun x => ∀ disj, P (x.union b disj)) :=
  ⟨h.toGenerationRules.union d, fun c v _ => h.of_circle_removal (c.union d) (v _)⟩

lemma SkeinInduction.union' (h : SkeinInduction o (u ∪ b.s) P) (d : Disjoint u b.s) :
    SkeinInduction o u (fun x => ∀ disj, P (b.union x disj)) :=
  (h.union d).congr fun _ _ =>
    by constructor <;> intro v d <;> rw [Ribbon.union_swap] <;> apply v

local instance : T2Space floorPlane.X := inferInstanceAs (T2Space Base)

lemma layer_sub {k : Prism} {s : Set Base} {z : ℝ}
    (h : ClosedCurve floorPlane s) (sub : s ⊆ k.floor) (height : z ∈ k.z.op) :
    (h.layer z).s ⊆ k.block :=
  fun _ m => k.sub ⟨sub m.1, (mem_singleton_iff.mp m.2).symm ▸ height⟩

lemma RegionEmbedding.peel_layer {k : Prism} (p : RegionEmbedding spaceOrientation k.block o)
    {s : Set Base} {z : ℝ} (h : ClosedCurve floorPlane s) (c : IsConnected s)
    (sub : s ⊆ k.floor) (height : z ∈ k.z.op) :
    RemoveHoopIn o p.area (p.link (h.layer z) (layer_sub h sub height)) (Ribbon.empty M) := by
  refine ⟨p.sub _, k, p, Subset.rfl, ?_, ⟨z, ?_⟩, ?_, fun _ m => False.elim m⟩
  · refine (congrArg IsConnected ?_).mp (c.prod (isConnected_singleton (x := z)))
    ext a
    exact ⟨fun m => ⟨layer_sub h sub height m, ⟨_, m, rfl⟩⟩,
      fun m => (p.mem (layer_sub h sub height) m.1).mp m.2⟩
  · intro a m t
    have l := (p.mem _ m).mp t
    have eq := mem_singleton_iff.mp l.2
    refine ⟨⟨sub l.1, eq.symm ▸ height⟩, eq, 1, zero_lt_one, ?_⟩
    rw [link_v _ _ l, h.layer_v _ l, one_smul]; rfl
  · exact (sdiff_eq_empty.mpr (p.sub _)).symm

end Diagram

end

end OAI.Geometry.ExoticSphere
