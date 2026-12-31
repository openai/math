module

public import OAI.Geometry.PlaneColoring.Cover.PostEdges

/-!
# The post rule

Conflicting pre-edges (one at a crown) require a jump and an arc edge at this
jump. If both ends of the arc survive, it's a wheel arc, so the edges share a
wheel center. Virtuals yield no conflicts; to compare one to another, simply
pair off corresponding steps of their length-three paths (arcs with arcs and
jumps with jumps).
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}

namespace Token

/-- Shared wheel center. -/
def Shared (s t u v : H.Token) : Prop :=
  (s.Center ∧ s = u) ∨ (t.Center ∧ t = v)

theorem Shared.symm (h : Shared s t u v) : Shared u v s t := by
  rcases h with ⟨hc,rfl⟩|⟨hc,rfl⟩
  · exact .inl ⟨hc,rfl⟩
  · exact .inr ⟨hc,rfl⟩

variable [H.Knots] [H.Shapes]

omit [H.Knots] in
private theorem share_side (S : H.Shape) (hk : k ∈ S.sides) (us : u.Posted)
    (hu : u.At y S.center) (hy : y ∈ k.trace) (hs : s.At k.x S.center) :
    s.Center ∧ s = u := by
  obtain ⟨W,rfl,rfl⟩ := us.of_meet S hu (S.side_K hk hy)
  have hk' : k ∈ W.verts := W.sides_eq ▸ hk
  obtain rfl := hs.unique (W.boss_vertex hk')
  exact ⟨center_boss W,rfl⟩

theorem Jump.share (j : Jump x a b s t) (g : Gate y a b u v)
    (hu : u.Posted) (hv : v.Posted) (h : s.nu u ≠ t.nu v) : Shared s t u v := by
  obtain ⟨k,rfl,hy,-⟩ := j.clash g h
  obtain ⟨S,hk,-⟩ := Shapes.side k
  rcases (pair_mem j.pair).mp (S.center_side hk) with rfl | rfl
  · exact .inl (share_side S hk hu g.left hy j.left)
  · exact .inr (share_side S hk hv g.right hy j.right)

theorem Gate.share [H.Good] [H.HasParity]
    (g : Gate x a b s t) (g' : Gate y a b u v) (hc : H.Crown x)
    (hs : s.Posted) (ht : t.Posted) (hu : u.Posted) (hv : v.Posted)
    (h : s.nu u ≠ t.nu v) : Shared s t u v := by
  rcases g.split with hl|j
  · exact ((g.jump_of_clash g' hc hl h).share g hs ht (clash_symm h)).symm
  · exact j.share g' hu hv h

private theorem base_compare (P : H.Pod) (g : Gate y P.fill P.center u v)
    (hu : u.Posted) : P.E.nu u = P.boss.nu v := by
  by_contra hn
  obtain rfl := P.E_arc.center_of_clash g.left g.right hn
  refine hu.not_pod P.partner ?_ (P.partner.sg_vertex P.partner.root_mem)
  rw [P.partner_root, P.partner_center]
  exact g.left

private theorem bridge (h : P.Twin Q) :
    Jump P.root.x P.fill P.center Q.boss P.boss :=
  h.symm.boss.symm ▸ P.R_jump

theorem Virtual.compare_gate (e : Virtual s t) (g : Gate y s.color t.color u v)
    (hu : u.Posted) (hv : v.Posted) : s.nu u = t.nu v := by
  obtain ⟨P,Q,_,h,rfl,rfl⟩ := e
  rw [P.E_color, Q.E_color, ← h.center] at g
  have g' : Gate y Q.fill Q.center v u := by rw [← h.center, ← h.fill]; exact g.symm
  rw [base_compare P g hu, base_compare Q g' hv]
  symm
  by_contra hn
  rcases (bridge h).share g hu hv hn with ⟨hc,_⟩|⟨hc,_⟩
  · exact erased Q hc.posted
  · exact erased P hc.posted

private theorem Virtual.path (e : Virtual s t) (ha : s.color = a) (hb : t.color = b) :
    ∃ k x l p q, Arc k a b s p ∧ Jump x a b q p ∧ Arc l b a t q := by
  obtain ⟨P,Q,_,h,rfl,rfl⟩ := e
  rw [← ha, ← hb, P.E_color, Q.E_color, ← h.center]
  refine ⟨_,_,Q.base,_,_,P.E_arc,bridge h,?_⟩
  rw [h.center, h.fill]
  exact Q.E_arc

theorem Virtual.compare (e : Virtual s t) (f : Virtual u v)
    (ha : s.color = u.color) (hb : t.color = v.color) : s.nu u = t.nu v := by
  obtain ⟨_,_,_,_,_,a,j,c⟩ := e.path ha hb
  obtain ⟨_,_,_,_,_,a',j',c'⟩ := f.path rfl rfl
  rw [a.compare a', c.compare c', j.compare j']

/-- Post rule. -/
theorem Special.share [H.Good] [H.HasParity]
    (e : Special s t) (f : Step u v) (hne : s.color ≠ t.color)
    (ha : s.color = u.color) (hb : t.color = v.color)
    (h : s.nu u ≠ t.nu v) : Shared s t u v := by
  have hf := f.old_or_virtual (by rwa [← ha, ← hb])
  cases e with
  | corner g hc _ hs ht =>
    rw [ha,hb] at g
    rcases hf with ⟨_,g'⟩|w
    · exact g.share g' hc hs ht f.posted f.symm.posted h
    · exact (clash_symm h (w.compare_gate g hs ht)).elim
  | aa a => exact (hne a.color).elim
  | virtual w =>
    exfalso
    apply h
    rcases hf with ⟨_,g⟩|v
    · rw [← ha, ← hb] at g
      exact w.compare_gate g f.posted f.symm.posted
    · exact w.compare v ha hb

end Token
end OAI.Geometry.PlaneColoring.Cover
