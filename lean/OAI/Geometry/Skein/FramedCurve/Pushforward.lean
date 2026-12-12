import OAI.Geometry.Skein.FramedCurve.Union
import OAI.Geometry.Skein.FramingClass

/-!
Pushforward of a compact framing along a placement preserves its cohomological charge.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
variable {m : ℕ} {M N P : Manifold.Collars.OrientedManifold m}

/-- Push of frame along place. -/
structure PushesFrame (f : Manifold.Collars.OrientedEmbedding M N) (w : Frame M.toOpenManifold)
    (v : Frame N.toOpenManifold) :
    Prop where
  back' : pullFrame M.toOpenManifold f.f v = w
  off : ∀ x ∉ range f.f, v x = 0

def pushFrame (f : Manifold.Collars.OrientedEmbedding M N) (w : Frame M.toOpenManifold) :
    Frame N.toOpenManifold :=
  extendFrame M.toOpenManifold N.toOpenManifold f.f univ w 0

namespace PushesFrame
variable {w : Frame M.toOpenManifold} {v : Frame N.toOpenManifold}
  {f : Manifold.Collars.OrientedEmbedding M N}

lemma canonical (f : Manifold.Collars.OrientedEmbedding M N) (w : Frame M.toOpenManifold) :
    PushesFrame f w (pushFrame f w) where
  back' := funext fun x => (placeHere f x).extendFrame_eq f.inj.injOn (mem_univ x) w 0
  off _ hx := extendFrame_off (s := univ) (fun h => hx (image_subset_range _ _ h))

lemma iff_mem (h : PushesFrame f w v) {x} : x ∈ support w ↔ f.f x ∈ support v :=
  (placeHere f x).same (congrFun h.back' x)

lemma supp_eq (h : PushesFrame f w v) : support v = f.f '' support w := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ : y ∈ range f.f := not_not.mp fun g => hy (h.off y g)
    exact ⟨x, h.iff_mem.mpr hy, rfl⟩
  · rintro _ ⟨_, hx, rfl⟩; exact h.iff_mem.mp hx

lemma unique (h : PushesFrame f w v) {u} (k : PushesFrame f w u) : v = u := by
  funext y
  by_cases hy : y ∈ range f.f
  · obtain ⟨x, rfl⟩ := hy
    exact (placeHere f x).cancel.mp (congrFun (h.back'.trans k.back'.symm) x)
  exact (h.off y hy).trans (k.off y hy).symm

lemma eq (h : PushesFrame f w v) : v = pushFrame f w := h.unique (canonical ..)

lemma compactFraming (h : PushesFrame f w v) (t : CompactFraming M.toOpenManifold w) :
    CompactFraming N.toOpenManifold v := by
  have c : IsCompact (support v) := h.supp_eq.symm ▸ t.compact.image f.embedding.continuous
  refine ⟨?_, c⟩
  intro y
  by_cases hy : y ∈ range f.f
  · obtain ⟨x, rfl⟩ := hy
    exact (placeHere f x).regular_of_pullback (h.back'.symm ▸ t.frameRegularity x)
  exact regularFrameAt_zero.congr ((c.isClosed.isOpen_compl.eventually_mem
    (show y ∉ support v from fun e => e (h.off y hy))).mono fun _ g => (zero_of_off g).symm)

lemma cohomologyClass_eq (h : PushesFrame f w v) (t : CompactFraming M.toOpenManifold w) :
    cohomologyClass N.toOpenManifold v = push f.embedding 2
      (cohomologyClass M.toOpenManifold w) := by
  apply of_pic
  apply t.pic.push f.embedding
  · apply Line.eqOn_univ.mp
    intro x _
    exact ((h.compactFraming t).frameRegularity (f.f x)).phaseLine_pull (placeHere f x).smoothAt
      (fun hx => h.back'.symm ▸ (t.frameRegularity x).surjective (h.iff_mem.mpr hx))
      (Eventually.of_forall (congrFun h.back'))
  · intro y hy
    rw [← Line.view_univ]
    exact view_phaseLine_off fun e => e (h.off y hy)

end PushesFrame

lemma CompactFraming.pushesFrame {w} (h : CompactFraming M.toOpenManifold w)
    (f : Manifold.Collars.OrientedEmbedding M N) :
    CompactFraming N.toOpenManifold (pushFrame f w) := (PushesFrame.canonical ..).compactFraming h

lemma pushesFrame_add (f : Manifold.Collars.OrientedEmbedding M N) (w u) :
    pushFrame f (w+u) = pushFrame f w + pushFrame f u := by
  have a := PushesFrame.canonical f w
  have b := PushesFrame.canonical f u
  apply (PushesFrame.canonical ..).unique
  exact ⟨(show pullFrame _ _ _ = pullFrame _ _ (pushFrame f w) + pullFrame _ _
        (pushFrame f u) from rfl).trans
    (congrArg₂ _ a.back' b.back'), fun y hy => by rw [Pi.add_apply,a.off y hy,b.off y hy,add_zero]⟩

lemma pushesFrame_zero (f : Manifold.Collars.OrientedEmbedding M N) : pushFrame f 0 = 0 :=
  (PushesFrame.canonical ..).unique ⟨rfl, fun _ _ => rfl⟩

lemma pushesFrame_then (f : Manifold.Collars.OrientedEmbedding M N)
    (g : Manifold.Collars.OrientedEmbedding N P) (w) :
    pushFrame (f.comp g) w = pushFrame g (pushFrame f w) := by
  have a := PushesFrame.canonical f w
  have b := PushesFrame.canonical g (pushFrame f w)
  apply (PushesFrame.canonical ..).unique
  constructor
  · funext x
    exact ((placeHere f x).smoothAt.pullFrame_comp (placeHere g _).smoothAt
        (pushFrame g (pushFrame f w))).symm.trans
      (by rw [b.back', a.back'])
  · intro y hy
    exact zero_of_off (fun h => hy (by
      rw [b.supp_eq, a.supp_eq, ← image_comp] at h
      exact image_subset_range _ _ h))

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology FramedFamily
open Function hiding support

open TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {m : ℕ}

namespace Ribbon

section
variable {M : OpenManifold m}

structure CompatibleFrame (a : Ribbon M) (w : Frame M) : Prop where
  supp : support w = a.s
  good : ∀ x ∈ a.s, 0 < w x (a.v x) 0

lemma compatibleFrame_empty : (Ribbon.empty M).CompatibleFrame 0 :=
  ⟨by simp [support, Ribbon.empty], fun _ h => h.elim⟩

lemma CompatibleFrame.union [T2Space M.X] {a b : Ribbon M} {w u}
    (h : a.CompatibleFrame w) (k : b.CompatibleFrame u) (d : Disjoint a.s b.s) :
    (a.union b d).CompatibleFrame (w+u) := by
  have e : Disjoint (support w) (support u) := by rwa [h.supp,k.supp]
  refine ⟨by rw [supp_join e, h.supp, k.supp]; rfl, ?_⟩
  rintro x (hx|hx)
  · have q : x ∉ support u := k.supp.symm ▸ Set.disjoint_left.mp d hx
    rw [Pi.add_apply, zero_of_off q, add_zero, union_left _ hx]; exact h.good x hx
  · have q : x ∉ support w := h.supp.symm ▸ Set.disjoint_right.mp d hx
    rw [Pi.add_apply, zero_of_off q, zero_add, union_right _ hx]; exact k.good x hx

variable [T2Space M.X]

def AdmitsFraming (a : Ribbon M) (u : Hc M.X 2) : Prop :=
  ∃ w : Frame M, CompactFraming M w ∧ support w = a.s ∧ ∃ v, u = cohomologyClass M w + (v + v)

variable {a b : Ribbon M} {u v : Hc M.X 2}

lemma CompatibleFrame.accept {w} (h : a.CompatibleFrame w) (t : CompactFraming M w) :
    a.AdmitsFraming (cohomologyClass M w) :=
  ⟨_, t, h.supp, 0, by simp⟩

lemma accept_empty : (Ribbon.empty M).AdmitsFraming 0 :=
  cohomologyClass_zero M ▸ compatibleFrame_empty.accept (CompactFraming.zero M)

lemma AdmitsFraming.even (h : a.AdmitsFraming u) (v) : a.AdmitsFraming (u + (v + v)) :=
  let ⟨_, t, e, q, k⟩ := h
  ⟨_, t, e, q+v, by rw [k]; abel⟩

lemma AdmitsFraming.union (h : a.AdmitsFraming u) (k : b.AdmitsFraming v) (d : Disjoint a.s b.s) :
    (a.union b d).AdmitsFraming (u+v) := by
  obtain ⟨w, t, e, p, rfl⟩ := h
  obtain ⟨w', t', e', q, rfl⟩ := k
  have f : Disjoint (support w) (support w') := by rwa [e,e']
  exact ⟨_,t.add t' f, by rw [supp_join f,e,e']; rfl,
         p+q,by rw [t.cohomologyClass_add t' f]; abel⟩

end

variable {M N : Manifold.Collars.OrientedManifold m} {a : Ribbon M.toOpenManifold}

lemma CompatibleFrame.place {w} (h : a.CompatibleFrame w)
    (f : Manifold.Collars.OrientedEmbedding M N) :
    (a.place f).CompatibleFrame (pushFrame f w) := by
  have c := PushesFrame.canonical f w
  refine ⟨by rw [c.supp_eq, h.supp]; rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [place_v _ hx]
  change 0 < pullFrame M.toOpenManifold f.f (pushFrame f w) x (a.v x) 0
  rw [c.back']
  exact h.good x hx

lemma AdmitsFraming.place {u} (h : a.AdmitsFraming u) (f : Manifold.Collars.OrientedEmbedding M N) :
    (a.place f).AdmitsFraming (push f.embedding 2 u) := by
  obtain ⟨w, t, e, p, rfl⟩ := h
  have c := PushesFrame.canonical f w
  exact ⟨_, c.compactFraming t, by rw [c.supp_eq,e]; rfl, push f.embedding 2 p,
    by rw [c.cohomologyClass_eq t,map_add,map_add]⟩

end Ribbon

/-- No 2-torsion in degree 2 with compact support. -/
def NoTwoTorsion (X : Type) [TopologicalSpace X] [T2Space X] : Prop :=
  ∀ u : Hc X 2, u + u = 0 → u = 0

end

end OAI.Geometry.Skein.FramedCurve

/-! Split a frame into a sum according to a disjoint union. -/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology
open Function hiding support
open FramedFamily TangleCategory

variable {m : ℕ} {M : OpenManifold m} {w : Frame M} {a b : Set M.X}

private lemma half (t : CompactFraming M w) (h : support w = a ∪ b)
    (ca : IsClosed a) (cb : IsClosed b) (s : Disjoint a b) :
    ∃ u, CompactFraming M u ∧ support u = a ∧ EqOn u w a := by
  let u := a.indicator w
  have e : EqOn u w a := fun _ hx => indicator_of_mem hx _
  have k : support u = a := by
    ext x
    constructor
    · intro hx
      exact not_not.mp (fun he => hx (indicator_of_notMem he _))
    · intro hx
      change u x ≠ 0
      rw [e hx]
      exact (show x ∈ support w from h.symm ▸ Or.inl hx)
  refine ⟨u, ⟨?_, t.compact.of_isClosed_subset (k.symm ▸ ca)
    (by rw [k,h]; exact subset_union_left)⟩, k, e⟩
  intro x
  by_cases hx : x ∈ a
  · apply (t.frameRegularity x).congr
    filter_upwards [cb.isOpen_compl.mem_nhds (Set.disjoint_left.mp s hx)] with y hy
    by_cases ha : y ∈ a
    · exact (e ha).symm
    have : y ∉ support w := by rw [h]; exact not_or.mpr ⟨ha,hy⟩
    exact (zero_of_off this).trans (indicator_of_notMem ha _).symm
  exact regularFrameAt_blank (k.symm ▸ ca.isOpen_compl.mem_nhds hx)

lemma CompactFraming.split (t : CompactFraming M w) (h : support w = a ∪ b)
    (ca : IsClosed a) (cb : IsClosed b) (s : Disjoint a b) :
    ∃ u v, CompactFraming M u ∧ CompactFraming M v ∧ support u = a ∧ support v = b ∧
      EqOn u w a ∧ EqOn v w b ∧ w = u + v := by
  obtain ⟨u, tu, su, eu⟩ := half t h ca cb s
  obtain ⟨v, tv, sv, ev⟩ := half t (h.trans (union_comm _ _)) cb ca s.symm
  subst a b
  refine ⟨u, v, tu, tv, rfl, rfl, eu, ev, ?_⟩
  funext x
  by_cases hu : x ∈ support u
  · rw [Pi.add_apply, zero_of_off (Set.disjoint_left.mp s hu), add_zero, eu hu]
  rw [Pi.add_apply, zero_of_off hu, zero_add]
  by_cases hv : x ∈ support v
  · exact (ev hv).symm
  rw [zero_of_off hv]
  apply zero_of_off
  rw [h]; exact not_or.mpr ⟨hu, hv⟩

lemma Ribbon.CompatibleFrame.split [T2Space M.X] {j k : Ribbon M} {s : Disjoint j.s k.s}
    (h : (j.union k s).CompatibleFrame w) (t : CompactFraming M w) :
    ∃ u v, CompactFraming M u ∧ CompactFraming M v ∧ j.CompatibleFrame u ∧ k.CompatibleFrame v ∧ w =
      u + v := by
  obtain ⟨u, v, tu, tv, su, sv, eu, ev, e⟩ :=
    t.split h.supp j.compact.isClosed k.compact.isClosed s
  refine ⟨u, v, tu, tv, ⟨su, ?_⟩, ⟨sv, ?_⟩, e⟩

  · intro x hx
    rw [eu hx, ← union_left s hx]
    exact h.good x (.inl hx)
  · intro x hx
    rw [ev hx, ← union_right s hx]
    exact h.good x (.inr hx)

end

end OAI.Geometry.Skein.FramedCurve
