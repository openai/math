module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step
public import Mathlib.Data.Fintype.List

/-!
# Positioning ribbons in windows

For slot-finite calculations with stars of a fixed shape. A
pose fixes the root and the ordered list of leaves (cut order).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

open Log BSD.Bound

variable {I J : Type}

/-- Star positions in an index set. Nodes are leaves, ordered. -/
@[ext] structure NodePose (I : Type) where
  root : I
  nodes : List I
  nodup : (root :: nodes).Nodup

namespace NodePose

variable (p : NodePose I)

theorem nodup_nodes : p.nodes.Nodup := (List.nodup_cons.mp p.nodup).2

@[simp] theorem root_notMem_nodes : p.root ∉ p.nodes := (List.nodup_cons.mp p.nodup).1

@[instance_reducible] def leaves : Finset I := ⟨p.nodes,p.nodup_nodes⟩

@[simp] theorem val_leaves : p.leaves.val = ↑p.nodes := rfl

theorem mem_leaves (a : I) : a ∈ p.leaves ↔ a ∈ p.nodes := Iff.rfl

@[simp] theorem root_notMem_leaves : p.root ∉ p.leaves := p.root_notMem_nodes

theorem ne_root {a : I} (h : a ∈ p.leaves) : a ≠ p.root := fun e => p.root_notMem_leaves (e ▸ h)

instance [Fintype I] : Fintype (NodePose I) :=
  Fintype.ofInjective (fun p => (⟨p.root :: p.nodes,p.nodup⟩ : {l : List I // l.Nodup}))
    (fun _ _ h =>
      have e := List.cons.inj (congrArg Subtype.val h)
      NodePose.ext e.1 e.2)


@[instance_reducible] def map (e : I ↪ J) : NodePose J :=
  ⟨e p.root,p.nodes.map e,p.nodup.map e.injective⟩

@[simp] theorem root_map (e : I ↪ J) : (p.map e).root = e p.root := rfl

@[simp] theorem nodes_map (e : I ↪ J) : (p.map e).nodes = p.nodes.map e := rfl

@[simp] theorem leaves_map (e : I ↪ J) : (p.map e).leaves = p.leaves.map e := rfl

@[simp] theorem map_refl : p.map (.refl _) = p :=
  NodePose.ext rfl (List.map_id _)

theorem map_trans {K : Type} (e : I ↪ J) (f : J ↪ K) :
    (p.map e).map f = p.map (e.trans f) :=
  NodePose.ext rfl List.map_map


theorem of_finset (a : I) (s : Finset I) (ha : a ∉ s) :
    ∃ p : NodePose I, p.root = a ∧ p.leaves = s := by
  let p : NodePose I := ⟨a,s.toList,by simp [ha,s.nodup_toList]⟩
  refine ⟨p,rfl,?_⟩
  ext; simp [p,mem_leaves]

open Classical in
/-- Restrict to leaves in `s`. -/
@[instance_reducible] def keep (s : Set I) : NodePose I where
  root := p.root
  nodes := p.nodes.filter (· ∈ s)
  nodup := List.nodup_cons.mpr ⟨by simp,p.nodup_nodes.filter _⟩

@[simp] theorem root_keep (s) : (p.keep s).root = p.root := rfl

@[simp] theorem mem_leaves_keep (s a) :
    a ∈ (p.keep s).leaves ↔ a ∈ p.leaves ∧ a ∈ s := by
  simp [keep,mem_leaves]

@[instance_reducible]
def cons (a : I) (ha : a ≠ p.root) (hb : a ∉ p.leaves) : NodePose I where
  root := p.root
  nodes := a :: p.nodes
  nodup := by simp [ha.symm,(p.mem_leaves a).not.mp hb,p.nodup_nodes]

@[simp] theorem root_cons (a ha hb) : (p.cons a ha hb).root = p.root := rfl

@[simp] theorem nodes_cons (a ha hb) : (p.cons a ha hb).nodes = a :: p.nodes := rfl

theorem leaves_cons (a ha hb) : (p.cons a ha hb).leaves = p.leaves.cons a hb := rfl

end NodePose


variable {C : Context}

theorem Ribbon.Valid.block {X : Ribbon} (h : X.Valid C) : C.Block (X.axes C) :=
  ⟨h.finite,h.subset⟩

namespace WX

variable (W : WX C)

abbrev Pose := NodePose W.I

/-- A family of ribbons in the window. -/
structure Sample (X : W.α → Ribbon) : Prop where
  ctrl : Ribbon.Ctrl C W.b.u X
  weight : W.b.Light ∨ ∀ i, (X i).coeff.length = 0
  axes : ∀ i, (X i).axes C ⊆ W.range i

variable {W} {V : WX C} {X : W.α → Ribbon}

namespace Sample

theorem valid (h : W.Sample X) (i) : (X i).Valid C := h.ctrl.valid i

theorem geo (h : W.Sample X) : Ribbon.Geo W.b.u X := h.ctrl.toGeo


/-- Constructor without footprint bounds. -/
theorem make (g : Ribbon.Geo W.b.u X) (hx : ∀ i, (X i).Valid C)
    (hw : W.b.Light ∨ ∀ i, (X i).coeff.length = 0)
    (ha : ∀ i, (X i).axes C ⊆ W.range i) :
    W.Sample X := by
  refine ⟨⟨g,hx,?_⟩,hw,ha⟩
  refine (Poly.const _ (Fintype.card W.I)).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity),Nat.cast_le]
  have H : (X i).support C.R.ref ⊆ Finset.univ.map (W.k i) := by
    intro a ha'
    obtain ⟨j,rfl⟩ := ha i ((hx i).mem_support.mp ha')
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  simpa using Finset.card_le_card H

theorem of_cover {X : Ribbon} (hx : X.Valid C) {i}
    (h : W.Covers (X.axes C) i) :
    W.Sample (fun _ => X) := by
  have := h.one
  exact ⟨.const _ hx,.inl (Budget.light_finite _), fun j => Subsingleton.elim i j ▸ h.subset⟩

theorem step (h : W.Sample X) (s : W.Step V) : V.Sample (fun j => X (s.r j)) :=
  ⟨h.ctrl.reindex _ s.linLe.lin,
    h.weight.imp (fun hw => hw.reindex s.linLe.le) (fun hw _ => hw _),
    fun j => (h.axes _).trans (s.subset j)⟩


theorem face (h : W.Sample X) (i) :
    ((X i).star.face : Set ℝ) ⊆ W.range i :=
  ((X i).face_live _).trans (h.axes i)

theorem outside (h : W.Sample X) (i) {a} (ha : a ∉ W.range i) : (X i).base a = C.R.ref :=
  by_contradiction fun e => ha (h.axes i (.inr e))

theorem keep_of (h : W.Sample X) (t : W.α → Set ℝ)
    (hp : ∀ i, ∀ a ∈ (X i).leaves, a ∉ t i → 0 ≤ (X i).width a) :
    W.Sample (fun i => (X i).keep (t i)) :=
  ⟨h.ctrl.keep_of t hp,h.weight,fun i => ((X i).live_keep ..).trans (h.axes i)⟩

end Sample


namespace Pose

/-- Positions at an index. -/
structure At (p : W.Pose) (i : W.α) (X : Ribbon) : Prop where
  root : W.k i p.root = X.star.root
  leaves : p.leaves.map (W.k i) = X.leaves

/-- Positions. -/
structure Fits (p : W.Pose) (X : W.α → Ribbon) : Prop where
  root : ∀ i, W.k i p.root = (X i).star.root
  leaves : ∀ i, p.leaves.map (W.k i) = (X i).leaves

/-- Sample with positions. -/
structure Lays (p : W.Pose) (X : W.α → Ribbon) : Prop extends W.Sample X, p.Fits X


variable {p : W.Pose}

theorem fits_iff : p.Fits X ↔ ∀ i, p.At i (X i) :=
  ⟨fun h i => ⟨h.root i, h.leaves i⟩,fun h => ⟨fun i => (h i).root,fun i => (h i).leaves⟩⟩


namespace Fits

theorem atIndex (h : p.Fits X) (i) : p.At i (X i) :=
  fits_iff.mp h i

theorem step (h : p.Fits X) (s : W.Step V) :
    Fits (W := V) (p.map s.e) (fun j => X (s.r j)) where
  root _ := by simp [h.root]
  leaves _ := by rw [NodePose.leaves_map,Finset.map_map,s.e_trans,h.leaves]

theorem pull (h : p.Fits X) {β : Type} (r : β → W.α) (b : Budget β) :
    p.Fits (W := W.pull r b) (fun j => X (r j)) :=
  ⟨fun _ => h.root _,fun _ => h.leaves _⟩

theorem mem_leaves (h : p.Fits X) (i a) :
    W.k i a ∈ (X i).leaves ↔ a ∈ p.leaves := by
  rw [← h.leaves i, Finset.mem_map]
  simp

theorem mem_face (h : p.Fits X) (i a) :
    W.k i a ∈ (X i).star.face ↔ a = p.root ∨ a ∈ p.leaves := by
  rw [← (X i).insert_leaves, Finset.mem_insert,h.mem_leaves, ← h.root]
  simp


theorem root_unique (h : p.Fits X) {q : W.Pose} (h' : q.Fits X) [Nonempty W.α] :
    p.root = q.root :=
  let i : W.α := Classical.ofNonempty
  (W.k i).injective ((h.root i).trans (h'.root i).symm)

theorem leaves_unique (h : p.Fits X) {q : W.Pose} (h' : q.Fits X) [Nonempty W.α] :
    p.leaves = q.leaves := by
  let i : W.α := Classical.ofNonempty
  ext a
  rw [← h.mem_leaves i, ← h'.mem_leaves i]

theorem perm (h : p.Fits X) {q : W.Pose} (h' : q.Fits X) [Nonempty W.α] :
    p.nodes.Perm q.nodes :=
  Multiset.coe_eq_coe.mp (congrArg Finset.val (h.leaves_unique h'))

theorem change (h : p.Fits X) {q : W.Pose} (r : p.root = q.root) (l : p.leaves = q.leaves) :
    q.Fits X :=
  ⟨fun i => by rw [← r,h.root], fun i => by rw [← l,h.leaves]⟩

theorem of_star (h : p.Fits X) {Y : W.α → Ribbon} (hY : ∀ i, (X i).star = (Y i).star) :
    p.Fits Y :=
  ⟨fun i => by rw [h.root,hY], fun i => by rw [h.leaves]; simp [Ribbon.leaves,hY]⟩


theorem keep (h : p.Fits X) (s : Set W.I) (t : W.α → Set ℝ)
    (e : ∀ i, ∀ a ∈ p.leaves, W.k i a ∈ t i ↔ a ∈ s) :
    Fits (W := W) (p.keep s) (fun i => (X i).keep (t i)) where
  root := h.root
  leaves i := by
    ext b
    rw [Ribbon.mem_leaves,Ribbon.leaf_keep,← Ribbon.mem_leaves,← h.leaves]
    simp only [Finset.mem_map,NodePose.mem_leaves_keep]
    exact ⟨by
        rintro ⟨a,⟨ha,hs⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩,(e i a ha).mpr hs⟩,
      by
        rintro ⟨⟨a,ha,rfl⟩,ht⟩
        exact ⟨a,⟨ha,(e i a ha).mp ht⟩,rfl⟩⟩

end Fits


namespace Lays

theorem step (h : p.Lays X) (s : W.Step V) :
    Lays (W := V) (p.map s.e) (fun j => X (s.r j)) :=
  ⟨h.toSample.step s, h.toFits.step s⟩

theorem pull (h : p.Lays X) {β : Type} (r : β → W.α) (b : Budget β)
    (hb : (W.b.comp r).LinLe b) :
    p.Lays (W := W.pull r b) (fun j => X (r j)) :=
  ⟨h.toSample.step (W.pullStep r b hb), h.toFits.pull r b⟩


theorem spoke (h : p.Lays X) {a} (ha : a ∈ p.leaves) :
    Spoke.Ctrl W.b.u (fun i => (X i).star.spoke (W.k i a)) :=
  h.geo.spoke fun i => (h.mem_leaves i a).mpr ha

theorem keep_of (h : p.Lays X) (s : Set W.I) (t : W.α → Set ℝ)
    (e : ∀ i, ∀ a ∈ p.leaves, W.k i a ∈ t i ↔ a ∈ s)
    (hp : ∀ i, ∀ a ∈ (X i).leaves, a ∉ t i → 0 ≤ (X i).width a) :
    Lays (W := W) (p.keep s) (fun i => (X i).keep (t i)) :=
  ⟨h.toSample.keep_of t hp,h.toFits.keep s t e⟩

end Lays
end Pose


theorem Sample.poseAt (h : W.Sample X) (i) : ∃ p : W.Pose, p.At i (X i) := by
  obtain ⟨a,ha⟩ := h.face i (X i).star.root_mem
  let s := Finset.univ.filter fun j => W.k i j ∈ (X i).leaves
  have na : a ∉ s := by simp [s,ha,Ribbon.leaves]
  obtain ⟨p,rfl,hl⟩ := NodePose.of_finset a s na
  refine ⟨p,ha,?_⟩
  rw [hl]
  ext j
  simp only [Finset.mem_map,s,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨by rintro ⟨_,hj,rfl⟩; exact hj, fun hj => ?_⟩
  obtain ⟨k,rfl⟩ := h.face i ((X i).mem_leaves.mp hj).1
  exact ⟨_,hj,rfl⟩


/-- Pick positions on a finite partition (or any family of pulls where the
positions are constant). -/
theorem Sample.subdivide (h : W.Sample X) :
    ∃ f : W.α → W.Pose, ∀ {β : Type} (r : β → W.α) (b : Budget β),
    (W.b.comp r).LinLe b → ∀ p : W.Pose, (∀ j, f (r j) = p) →
    p.Lays (W := W.pull r b) (fun j => X (r j)) := by
  choose f hf using h.poseAt
  refine ⟨f,fun r b hb p e =>
    ⟨h.step (W.pullStep r b hb), Pose.fits_iff.mpr fun j => ?_⟩⟩
  have hj : p.At (r j) (X (r j)) := e j ▸ hf _
  exact ⟨hj.root,hj.leaves⟩

/-- Pick positions for a singleton window. -/
theorem Sample.lays [Subsingleton W.α] (h : W.Sample X) (i : W.α) :
    ∃ p : W.Pose, p.Lays X := by
  obtain ⟨p,hp⟩ := h.poseAt i
  exact ⟨p,h,Pose.fits_iff.mpr fun j => Subsingleton.elim i j ▸ hp⟩

theorem Covers.lays {X : Ribbon} {i} (h : W.Covers (X.axes C) i) (hx : X.Valid C) :
    ∃ p : W.Pose, p.Lays (fun _ => X) := by
  have := h.one
  exact (Sample.of_cover hx h).lays i

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
