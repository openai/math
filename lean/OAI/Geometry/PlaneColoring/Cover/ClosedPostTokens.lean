module

public import OAI.Geometry.PlaneColoring.Cover.SurgeryGeometry
public import OAI.Geometry.PlaneColoring.Cover.Token.ConflictRule
import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircleSides

/-!
# Exterior occurrences and post tokens
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}

section Boss

/-- Center token of a pod or wheel (before erasures). -/
def Cell.boss (S : H.Cell) : H.Token :=
  H.tok (Classical.choose S.connected_frontier.nonempty) S.center

variable [H.Shapes]

namespace Cell
variable (S : H.Cell)

theorem boss_front (hx : x ∈ frontier S.K) : S.boss.At x S.center := by
  have hm : ∀ z ∈ frontier S.K, S.center ∈ H.M z :=
    fun _ hz => H.mem_M.mpr (Shapes.center_front _ hz)
  have hy := Classical.choose_spec S.connected_frontier.nonempty
  exact (H.at_tok (hm _ hy)).extend S.connected_frontier.isPreconnected hm hy hx

theorem boss_color : S.boss.color = S.center := by
  obtain ⟨_,hx⟩ := S.connected_frontier.nonempty
  exact (S.boss_front hx).col

theorem boss_vertex (hk : k ∈ S.verts) : S.boss.At k.x S.center :=
  S.boss_front (Shapes.vertex_front S hk)

theorem boss_firm : S.boss.Firm := by
  obtain ⟨k,hk⟩ := S.nonempty_verts
  exact (S.boss_vertex hk).firm k.crown

theorem boss_side (hk : k ∈ S.sides) (hx : x ∈ k.trace) : S.boss.At x S.center :=
  S.boss_front (S.side_front hk hx)

theorem sg_vertex (hk : k ∈ S.verts) : k.x ∈ S.K :=
  S.closed.frontier_subset (Shapes.vertex_front S hk)

end Cell

theorem Token.At.confined {S : H.Cell} (h : s.At x S.center) (hx : x ∈ S.K) : s.locus ⊆ S.K :=
  ShapeGeometry.propagate s.conn ⟨x,h.loc,hx⟩ S.closed fun _ _ hy =>
    (Shapes.confined S hy).mono fun _ hh hz => hh (h.col ▸ s.subset hz)

theorem Cell.boss_sub (S : H.Cell) : S.boss.locus ⊆ S.K := by
  obtain ⟨k,hk⟩ := S.nonempty_verts
  exact (S.boss_vertex hk).confined (S.sg_vertex hk)

namespace Token

omit [H.Shapes] in
theorem kept_ground (hx : x ∈ H.ground) (hs : x ∈ S.K) : S.Kept := by
  cases S with
  | wheel W => exact Shape.kept_wheel _
  | pod P =>
    by_contra h
    obtain ⟨W,hW⟩ := P.not_kept.mp h
    exact hx _ (Shape.kept_wheel W) (hW hs)

omit [H.Shapes] in
theorem ground_front (hx : x ∈ H.ground) (hs : x ∈ S.K) : x ∈ frontier S.K :=
  ⟨subset_closure hs, hx _ (kept_ground hx hs)⟩

theorem front_ground (hs : S.Kept) (hx : x ∈ frontier S.K) : x ∈ H.ground := by
  intro T ht
  by_cases h : T = S
  · subst T; exact hx.2
  · exact fun h' => Set.disjoint_left.mp (Shapes.disjoint ht hs h) h'
      (S.closed.frontier_subset hx)

theorem vertex_ground (hs : S.Kept) (hk : k ∈ S.verts) : k.x ∈ H.ground :=
  front_ground hs (Shapes.vertex_front _ hk)

theorem front_unique (hs : S.Kept) (T : H.Shape) (h : frontier S.K ⊆ T.K) : S = T := by
  by_contra hn
  obtain ⟨x,hx⟩ := S.connected_frontier.nonempty
  obtain ⟨k,hk,-⟩ := S.front_iff.mp hx
  refine k.trace_infinite ((Shapes.finite_contact hn).subset fun y hy => ?_)
  have hy' := S.side_front hk hy
  exact ⟨hy', ground_front (front_ground hs hy') (h hy')⟩

theorem boss_inj (S T : H.Shape) (h : S.boss = T.boss) : S = T := by
  have sub (S T : H.Shape) (h : S.boss = T.boss) : frontier S.K ⊆ T.K :=
    fun _ hx => T.boss_sub (h ▸ (S.boss_front hx).loc)
  cases T with
  | pod P =>
    by_contra hn
    exact Shapes.pod_front_ne hn (sub _ _ h)
  | wheel W =>
    exact (front_unique (Shape.kept_wheel W) S (sub _ _ h.symm)).symm

end Token

end Boss

namespace Token

/-- Exterior occurrence. -/
structure Occ (s : H.Token) (x : ℂ) : Prop where
  loc : x ∈ s.locus
  ext : H.Exterior x s.color

/-- Wheel center. -/
def Center (s : H.Token) : Prop :=
  ∃ W : H.Wheel, W.boss = s

def Posted (s : H.Token) : Prop :=
  (∃ x, Occ s x) ∨ Center s

theorem Occ.at_color (h : Occ s x) : s.At x s.color := at_loc h.loc

theorem At.occ (h : s.At x a) (he : H.Exterior x a) : Occ s x :=
  ⟨h.loc, h.col.symm ▸ he⟩

theorem Occ.posted (h : Occ s x) : Posted s := .inl ⟨x,h⟩
theorem Center.posted (h : Center s) : Posted s := .inr h
theorem center_boss (W : H.Wheel) : Center W.boss := ⟨W,rfl⟩

theorem Occ.ne_center_color (h : Occ s x) (S : H.Shape) (hx : x ∈ S.K) : s.color ≠ S.center :=
  h.ext.ne S (kept_ground h.ext.ground hx) hx

variable [H.Shapes]

theorem Center.firm (h : Center s) : s.Firm := by
  obtain ⟨_,rfl⟩ := h
  exact Cell.boss_firm _

theorem Occ.ne_boss (h : Occ s x) (S : H.Shape) : s ≠ S.boss := by
  rintro rfl
  exact h.ne_center_color S (S.boss_sub h.loc) S.boss_color

theorem Occ.not_center (h : Occ s x) : ¬Center s :=
  fun ⟨W,e⟩ => h.ne_boss (.wheel W) e.symm

/-- No post token of the center color occurs inside this shape, except the wheel center. -/
theorem Posted.of_meet (h : Posted s) (S : H.Shape) (ha : s.At x S.center) (hx : x ∈ S.K) :
    ∃ W, S = .wheel W ∧ s = W.boss := by
  have hs := ha.confined hx
  rcases h with ⟨y,hy⟩|⟨W,rfl⟩
  · exact (hy.ne_center_color S (hs hy.loc) ha.col).elim
  · have h' := front_unique (Shape.kept_wheel W) S (fun _ hy => hs (W.boss_front hy).loc)
    exact ⟨W,h'.symm,rfl⟩

theorem Posted.not_pod (h : Posted s) (P : H.Pod) (ha : s.At x P.center) : x ∉ P.K := by
  intro hx
  obtain ⟨_,e,-⟩ := h.of_meet (.pod P) ha hx
  exact Shape.pod_ne_wheel e

theorem erased (P : H.Pod) : ¬Posted P.boss :=
  fun h => h.not_pod P (P.boss_vertex P.root_mem) (P.sg_vertex P.root_mem)

/-- The only post token near a wheel center is itself; use the disk test. -/
theorem Center.eq_of_near (h : Center s) (ht : Posted t) (hn : s.nu t = true) : t = s := by
  obtain ⟨W,rfl⟩ := h
  obtain ⟨x,hx⟩ := t.nonempty
  have hxK : x ∈ W.K := W.disk_test.mpr fun i =>
    near_le (nu_near_symm hn) hx (W.boss_vertex (W.vert_mem i)).loc
  obtain ⟨V,e,e'⟩ := ht.of_meet (.wheel W) ⟨hx,(nu_color hn).symm.trans W.boss_color⟩ hxK
  obtain rfl := Shape.wheel_inj.mp e
  exact e'

/-! ## Side occurrences -/

theorem exterior_side (hs : S.Kept) (hk : k ∈ S.sides) (hx : x ∈ k.trace)
    (ha : a ∈ H.narrow k.x) (hne : a ≠ S.center) : H.Exterior x a :=
  ⟨front_ground hs (S.side_front hk hx), k.covers hx ha,
    fun _ ht => Shapes.contact_side hs ht hk hx ha hne⟩

omit [H.Shapes] in
/-- The non-center token along this side. -/
def side (k : H.Knot) : H.Token :=
  Classical.epsilon fun t => ∀ S : H.Shape, k ∈ S.sides → Arc k S.center t.color S.boss t

theorem side_arc [H.Knots] (S : H.Shape) (hk : k ∈ S.sides) :
    Arc k S.center (side k).color S.boss (side k) := by
  have : ∃ b, H.narrow k.x = {S.center,b} := by
    obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp k.crown.narrow_card
    rcases (pair_mem e).mp (S.center_side hk) with h | h
    · exact ⟨b,h.symm ▸ e⟩
    · exact ⟨a,h.symm ▸ e.trans (Finset.pair_comm ..)⟩
  obtain ⟨b,e⟩ := this
  obtain ⟨x,hx⟩ := k.trace_infinite.nonempty
  have hb := H.at_tok (k.covers hx (pair_right e))
  exact Classical.epsilon_spec (p := fun t : H.Token =>
    ∀ T : H.Shape, k ∈ T.sides → Arc k T.center t.color T.boss t)
    ⟨H.tok x b, fun T hT => by
      obtain rfl := (Shapes.side k).unique hk hT
      rw [hb.col]
      exact (S.boss_side hk hx).arc hb hx e⟩ S hk

theorem side_arc' [H.Knots] (S : H.Shape) (hk : k ∈ S.sides)
    (e : H.narrow k.x = {S.center,b}) : Arc k S.center b S.boss (side k) := by
  have h := side_arc S hk
  obtain ⟨_,rfl⟩|⟨_,he⟩ := Palette.pair_eq (h.pair.symm.trans e)
  · exact h
  · exact (h.ne he.symm).elim

theorem occ_side [H.Knots] (hs : S.Kept) (hk : k ∈ S.sides) (hx : x ∈ k.trace) :
    Occ (side k) x := by
  have h := side_arc S hk
  exact (h.right hx).occ (exterior_side hs hk hx (pair_right h.pair) h.ne.symm)

theorem ground_occ [H.Knots] (hx : x ∈ H.ground) : ∃ s : H.Token, s.Occ x := by
  by_cases h : ∃ S : H.Shape, x ∈ S.K
  · obtain ⟨S,hS⟩ := h
    obtain ⟨k,hk,hxk⟩ := S.front_iff.mp (ground_front hx hS)
    exact ⟨_,occ_side (kept_ground hx hS) hk hxk⟩
  · obtain ⟨a,ha⟩ := H.cover x
    have ha' := H.mem_M.mpr ha
    exact ⟨_, (H.at_tok ha').occ ⟨hx,ha',fun S _ hS => (h ⟨S,hS⟩).elim⟩⟩

theorem exists_posted [H.Knots] : ∃ s : H.Token, Posted s := by
  have : H.ground.Nonempty := by
    by_cases h : ∃ S : H.Shape, S.Kept
    · obtain ⟨S,hs⟩ := h
      obtain ⟨x,hx⟩ := S.connected_frontier.nonempty
      exact ⟨x, front_ground hs hx⟩
    · exact ⟨0,fun S hs => (h ⟨S,hs⟩).elim⟩
  obtain ⟨_,hx⟩ := this
  obtain ⟨_,ho⟩ := ground_occ hx
  exact ⟨_,ho.posted⟩

theorem unique_single (S : H.Shape) (hk : k ∈ S.verts) (hd : ¬H.Double k.x)
    (T : H.Shape) (ht : k.x ∈ frontier T.K) : S = T := by
  obtain ⟨l,hl,he⟩ := Shapes.crown_vertex _ k.crown ht
  exact Shapes.vertex_eq hk hl he.symm hd

theorem exterior_single (hs : S.Kept) (hk : k ∈ S.verts) (hd : ¬H.Double k.x)
    (ha : a ∈ H.M k.x) (hne : a ≠ S.center) : H.Exterior k.x a := by
  have hg := vertex_ground hs hk
  refine ⟨hg, ha, fun T _ ht => ?_⟩
  obtain rfl := unique_single S hk hd T (ground_front hg ht)
  exact hne

theorem ground_unique (hx : x ∈ H.ground) (S T : H.Shape) (hs : x ∈ S.K) (ht : x ∈ T.K)
    (he : S.center = T.center) : S = T :=
  boss_inj _ _ ((S.boss_front (ground_front hx hs)).unique
    (he.symm ▸ T.boss_front (ground_front hx ht)))

/-! ## Topology -/

theorem closed_occ : IsClosed {p : H.Token × ℂ | p.1.Occ p.2} := by
  refine isClosed_iff_frequently.mpr fun p h => ?_
  change ∃ᶠ q in 𝓝 p, Occ q.1 q.2 at h
  have hl : p.2 ∈ p.1.locus :=
    isClosed_iff_frequently.mp isClosed_locus p (h.mono fun _ hq => hq.loc)
  have ht := continuous_snd.tendsto p
  have hg := H.isClosed_ground.mem_of_frequently_of_tendsto (h.mono fun _ hq => hq.ext.ground) ht
  refine ⟨hl, hg, (at_loc hl).mem, fun S _ hs he => ?_⟩
  obtain ⟨q,hq,eq,hc⟩ := (h.and_eventually (((continuous_fst.tendsto p).eventually
    (lc_color.eventually_eq _)).and (ht.eventually (Shapes.confined _ hs)))).exists
  exact hq.ne_center_color S (hc ((eq.trans he) ▸ q.1.subset hq.loc)) (eq.trans he)

omit [H.Shapes] in
theorem closed_of_firm [H.Good] [H.HasParity] {A : Set H.Token} (h : ∀ s ∈ A, Firm s) :
    IsClosed A := by
  refine isClosed_iff_frequently.mpr fun s hs => ?_
  obtain ⟨K,hK,hsK⟩ := exists_compact_mem_nhds s
  have hf : (A ∩ K).Finite :=
    (finite_firm hK).subset fun _ ht => ⟨ht.2,h _ ht.1⟩
  exact (isClosed_iff_frequently.mp hf.isClosed s (hs.and_eventually hsK)).1

theorem closed_posted [H.Good] [H.HasParity] : IsClosed {s : H.Token | s.Posted} := by
  have hb : HasCompactBounds (Occ (H := H)) :=
    bounds.mono fun _ _ h => h.loc
  have hc : IsClosed {s : H.Token | s.Center} :=
    closed_of_firm fun _ h => Center.firm h
  exact (hb.isClosed_exists closed_occ).union hc

end Token
end OAI.Geometry.PlaneColoring.Cover
