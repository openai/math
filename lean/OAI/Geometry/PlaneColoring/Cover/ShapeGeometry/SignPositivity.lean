module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.ConstantSignTracks

/-!
# Positivity of the sign

If cross-track distances are at least one, the unit rays from even to odd (or
from odd to even) have pairwise nonnegative dot products. Take one such view
direction. On every odd-centered arc, height in this view increases from start
to end. But by the sign rule every even vertex starts one such arc.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Spokes

open scoped RealInnerProductSpace

private lemma acute {x y u v : ℂ} (a : dist x u ≤ 1) (b : dist y v ≤ 1)
    (c : 1 ≤ dist x v) (d : 1 ≤ dist u y) :
    0 ≤ ⟪x-y,u-v⟫ := by
  have id : 2*⟪x-y,u-v⟫ = dist x v ^ 2 + dist u y ^ 2 - dist x u ^ 2 - dist y v ^ 2 := by
    simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  have e := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (a.trans c)
  have f := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (b.trans d)
  linarith only [id,e,f]

private def height (t : ℝ) (x : ℂ) : ℝ := ⟪ray (t+3/2), x⟫

private lemma higher (a : ShortArc) (x : ℂ) (t : ℝ)
    (pos : ∀ b, 0 ≤ ⟪ray t, a.tip x b - x⟫) :
    height t (a.tip x false) < height t (a.tip x true) := by
  change height t (x + ray a.start) < height t (x + ray a.stop)
  unfold height
  rw [inner_add_right, inner_add_right, add_lt_add_iff_left]
  obtain ⟨s,⟨hs,hs'⟩,e⟩ :=
    exists_ray_eq_Ico (a.start-3) (norm_ray t)
  rw [ray_add, ← e, ← ray_add]
  have aux (b) (h : |s - a.ends b| ≤ 3) : - (3/2) ≤ s - a.ends b ∧ s - a.ends b ≤ 3/2 := by
    rw [← abs_le, ← not_lt, ← inner_ray_neg h, e, not_lt]
    simpa only [ShortArc.tip, add_sub_cancel_left] using pos b
  have lo : -(3/2) ≤ s - a.start ∧ s-a.start ≤ 3/2 :=
    aux false (show |s-a.start| ≤ 3 from abs_le.mpr ⟨by linarith only [hs], by linarith only [hs']⟩)
  have lt : a.start < a.stop := by unfold ShortArc.stop; linarith only [a.pos]
  have hi : -(3/2) ≤ s-a.stop ∧ s-a.stop ≤ 3/2 :=
    aux true (show |s-a.stop| ≤ 3 by rw [abs_le]; unfold ShortArc.stop; constructor <;>
      linarith only [lo.1, lo.2, a.pos, a.short])
  have h₁ : 0 ≤ s+3/2 - a.start := by linarith only [lo.1]
  have h₂ : 0 ≤ s+3/2 - a.stop := by linarith only [hi.1]
  rw [inner_ray_lt_iff]
  · rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
    linarith only [lt]
  · rw [abs_of_nonneg h₁]; linarith only [lo.2]
  · rw [abs_of_nonneg h₂]; linarith only [hi.2]

variable {H : Cover} (S : Spokes H) [H.Knots]

private lemma sign {k l} (hk : k ∈ S.all) (adj : k.Adj l) :
    H.NPos k.x l.x ↔ S.g.pos 0 := by
  obtain ⟨i,rfl⟩ := hk
  rcases (S.g.adj_iff ..).mp adj with rfl|rfl
  · exact S.constant i 0
  · rw [adj.ntie.toCTie.npos_symm]
    simpa only [Cover.Chain.pos, sub_add_cancel] using S.constant (i-1) 0

variable [H.Good] [H.HasParity] [H.Ribbon]

lemma positive : S.g.pos 0 := by
  rcases S.dichotomy with h|⟨neg,d⟩
  · exact h.1
  exfalso
  obtain ⟨t,e⟩ := exists_ray_eq (show ‖(S.g 0).x - (S.g 1).x‖ = 1 by
    rw [← dist_eq_norm]; exact (S.g.adj 0).dist_eq)
  obtain ⟨k,hk,m⟩ := exists_max_image (S.nodes 0) (fun k => height t k.x)
    (S.finite.subset S.nodes_sub) ⟨_,0,rfl,rfl⟩
  let l := k.nbr false
  have adj : k.Adj l := k.adj_nbr false
  have start : k.x = l.tip false := by
    obtain ⟨c,hc⟩ := adj.2
    have npos := mt (S.sign (S.nodes_sub hk) adj).mp neg
    rw [k.pos_iff l (k.nbr_x false) hc,not_ne_iff] at npos
    exact npos.symm ▸ hc
  have hl : l ∈ S.nodes 1 := S.adj_node rfl hk adj
  have tip (b) : l.nbr b ∈ S.nodes 0 := S.adj_node rfl hl (l.adj_nbr b)
  refine (m _ (tip true)).not_gt ?_
  rw [start, l.nbr_x]
  apply higher
  intro b
  rw [e, ← show (l.nbr b).x = l.arc.tip l.x b from l.nbr_x b]
  have one := S.track_odd (k:=S.g 1) ⟨1,rfl,rfl⟩
  have odd := S.track_odd hl
  have even := S.track_even (tip b)
  exact acute (S.diam_one S.zero even) (S.diam_zero one odd) (d _ S.zero _ odd) (d _ even _ one)

lemma diameter {x y} (hx : x ∈ S.ring) (hy : y ∈ S.ring) : dist x y ≤ 1 := by
  obtain ⟨_,d⟩ := S.dichotomy.resolve_right (fun h => h.1 S.positive)
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact S.diam_zero hx hy
  · exact (dist_comm _ _).trans_le (d _ hy _ hx)
  · exact d _ hx _ hy
  · exact S.diam_one hx hy

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Spokes
