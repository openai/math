module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Affix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-! Foliage of any fan in key slots. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio CMP
variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K] in
lemma side_nonneg (w) : 0 ≤ side K w :=
  by simpa [side] using Seam.flip_mono (Win.run_nonneg K w)

omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
lemma side_compact (w) : HasCompactSupport (side K w) :=
  Seam.compact_flip (Win.run_compact K w)

lemma side_root (x y : ℕ) (w) :
    seam x y (side K w) = (seam y x (w.run K) : Paint K) :=
  seam_turn ..

lemma add_window {T : Finset ℕ} {L : Set (Paint K)} {x y}
    (h : LoomTree (shortRoad K) T L) (hx : x ∈ T) (hy : y ∉ T)
    (w : Win) :
    LoomTree (shortRoad K) (insert y T) (insert (seam y x (w.run K)) L) := by
  rw [← side_root]
  exact h.insert_seam hx hy (side_nonneg K w) (side_compact ..)
    (by change shortRoad K y x (turn (turn (w.run K))); rw [turn_turn]; exact Win.run_compact ..)


lemma fan_loom (X : Fan) : LoomTree (shortRoad K) X.face (X.cut K) := by
  let f := fun i => (seam i X.root ((X.win i).run K) : Paint K)
  suffices ∀ (L : Finset ℕ), X.root ∉ L →
      LoomTree (shortRoad K) (insert X.root L) (f '' L) by
    have r := this X.leaves (Finset.notMem_erase _ _)
    rw [show insert X.root X.leaves = X.face from Finset.insert_erase X.rooted] at r
    exact r
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.coe_empty,Set.image_empty]
    exact .nil _
  | @insert y L hy ih =>
    intro h
    simp only [Finset.mem_insert,not_or] at h
    rw [Finset.coe_insert,Set.image_insert_eq,Finset.insert_comm]
    exact add_window K (ih h.2) (Finset.mem_insert_self ..)
      (by simpa [Ne.symm h.1] using hy) _

variable {J : Finset ℕ}

lemma Edge.fan_cut (e : Edge J) (w) :
    (e.fan w).cut K = {e.cut K w} :=
  Fan.edge_cut (Edge.fan_leaves ..)

lemma Edge.loom (e : Edge J) (w) :
    LoomTree (shortRoad K) {e.x.val,e.y.val} {e.cut K w} := by
  rw [← Edge.fan_cut]
  exact fan_loom K (e.fan w)

lemma Board.fan_cut (b : Board) (e : Edge J) :
    (e.fan (b.win e)).cut K = b.rim K e := e.fan_cut ..

lemma Board.rim_loom (b : Board) (e : Edge J) :
    LoomTree (shortRoad K) {e.x.val,e.y.val} (b.rim K e) := Edge.loom ..


namespace Board.Triangle
variable (t : Triangle J) (b : Board)

lemma cut :
    (t.tree b).cut K =
    {t.i.cut K (b.pane t.i t.p), t.k.cut K (b.pane t.k t.q)} := by
  unfold Fan.cut Edge.cut
  rw [t.leaves]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
  rw [t.win_i,t.win_k,side_root,side_root,← t.root]
  rfl

lemma insert_i :
    (t.tree b).cut K = insert (t.i.cut K (b.pane t.i t.p))
      ((t.k.fan (b.pane t.k t.q)).cut K) := by
  rw [t.cut K,Edge.fan_cut]

lemma insert_k :
    (t.tree b).cut K = insert (t.k.cut K (b.pane t.k t.q))
      ((t.i.fan (b.pane t.i t.p)).cut K) := by
  rw [t.cut K,Edge.fan_cut,Set.pair_comm]

lemma fresh_i : t.i.y.val ∉ (t.k.fan (b.pane t.k t.q)).face := by
  simp [← t.root,t.i.ne.symm,t.leaves_ne]

lemma fresh_k : t.k.y.val ∉ (t.i.fan (b.pane t.i t.p)).face := by
  simp [t.root,t.k.ne.symm,t.leaves_ne.symm]

lemma face_i : (t.tree b).face =
    insert t.i.y.val (t.k.fan (b.pane t.k t.q)).face := by
  rw [Edge.fan_face,← t.root,Finset.insert_comm]
  rfl

lemma face_k : (t.tree b).face =
    insert t.k.y.val (t.i.fan (b.pane t.i t.p)).face := by
  rw [t.face_i,Edge.fan_face,Edge.fan_face,← t.root]
  ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

end Board.Triangle

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
