module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.SignPositivity
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.DiskTangency
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The convex body of a wheel

We take the disk formula as definition, recovering equality along the traces
via extremality of the endpoints in any cap intersection. Connectedness of
the frontier forces the period of the walk to be odd.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Spokes

lemma conn_boundary {K : Set ℂ} (conv : Convex ℝ K)
    (int : (interior K).Nonempty) (comp : IsCompact K) : IsConnected (frontier K) := by
  obtain ⟨h,_,_,e⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall conv int comp.isBounded
  have : Metric.sphere 0 1 = range ray := by
    ext z
    rw [Metric.mem_sphere,dist_zero_right]
    refine ⟨exists_ray_eq, ?_⟩
    rintro ⟨_,rfl⟩; exact norm_ray _
  rw [← h.isConnected_image,e,this]
  exact isConnected_range continuous_ray

variable {H : Cover} (S : Spokes H) {x : ℂ} {k l : Knot H}

def K := ⋂ k ∈ S.all, Metric.closedBall k.x 1

lemma convex : Convex ℝ S.K := convex_iInter₂ fun _ _ => convex_closedBall ..

lemma compact : IsCompact S.K :=
  (isCompact_closedBall (S.g 0).x 1).of_isClosed_subset
    (isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall)
    (iInter₂_subset (S.g 0) (mem_range_self _))

lemma mem : x ∈ S.K ↔ ∀ k ∈ S.all, dist x k.x ≤ 1 := mem_iInter₂

variable [H.Knots] [H.Good] [H.HasParity]

lemma int : x ∈ interior S.K ↔ ∀ k ∈ S.all, dist x k.x < 1 := by
  rw [K,S.finite.interior_biInter]
  simp only [mem_iInter₂, interior_closedBall', Metric.mem_ball]

variable [H.Ribbon]

lemma subset : S.ring ⊆ S.K :=
  fun _ hx => S.mem.mpr fun _ hk => S.diameter hx (S.ring_node hk)

lemma nonemptyInt : (interior S.K).Nonempty := by
  have h (i) := S.mem.mp (S.subset (S.ring_node (mem_range_self i)))
  have ne : (S.g 0).x ≠ (S.g 1).x := dist_ne_zero.mp ((S.g.adj 0).dist_eq ▸ one_ne_zero)
  exact ⟨_,S.int.mpr fun k hk => dist_mid_lt (h 0 k hk) (h 1 k hk) ne⟩

lemma tight (hk : k ∈ S.all) (hx : x ∈ S.K) (hd : dist x k.x = 1) : x ∈ k.trace := by
  refine cap_tips (fun b => ?_) hx hd
  change Terminal k.x S.K (k.tip b)
  rw [← k.nbr_x]
  have h := (k.adj_nbr b).symm
  have hn := S.adj_mem hk h.symm
  obtain ⟨l,adj,ne,_⟩ := h.sh_other
  exact ⟨S.subset (S.ring_node hn), h.dist_eq, l.x, ne.symm,
    fun _ hg => S.mem.mp hg _ (S.adj_mem hn adj), adj.dist_eq⟩

lemma inj : InjOn Knot.x S.all := by
  intro k hk l hl e
  have t := (k.adj_nbr false).mem
  exact k.eq_of_trace e t (S.tight hl (S.subset (S.ring_side hk t))
    (by rw [← e]; exact (k.adj_nbr false).symm.dist_eq))

lemma front : x ∈ frontier S.K ↔ ∃ k ∈ S.all, x ∈ k.trace := by
  constructor
  · intro hx
    have h := S.compact.isClosed.frontier_subset hx
    by_contra g
    refine hx.2 (S.int.mpr fun k hk => lt_of_le_of_ne (S.mem.mp h k hk) fun e => ?_)
    exact g ⟨_,hk,S.tight hk h e⟩
  · rintro ⟨k,hk,t⟩
    exact ⟨subset_closure (S.subset (S.ring_side hk t)),
      fun g => (S.int.mp g k hk).ne ((dist_comm _ _).trans (k.arc.dist_mem t))⟩

def cell : Cell H where
  K := S.K
  center := S.center
  verts := S.all
  sides := S.all
  inside _ := true
  compact := S.compact
  regular :=
    (S.convex.closure_interior_eq_closure_of_nonempty_interior S.nonemptyInt).trans
      S.compact.isClosed.closure_eq
  connected_interior := S.convex.interior.isConnected S.nonemptyInt
  connected_frontier := conn_boundary S.convex S.nonemptyInt S.compact
  finite_verts := S.finite
  finite_sides := S.finite
  nonempty_verts := ⟨_,mem_range_self 0⟩
  inj_verts := S.inj
  front_iff := S.front
  incident adj := ⟨(S.adj_mem · adj),(S.adj_mem · adj.symm)⟩
  center_side := S.center_mem
  side_constraint hk _ hx := S.mem.mp hx _ hk
  tight := S.tight
  local_constraints _ := Eventually.of_forall fun _ h => S.mem.mpr h

lemma ring_conn : IsConnected S.ring := by
  have e : S.ring = frontier S.K := by
    ext x
    simp only [S.front, ring,track,mem_union,mem_iUnion,S.all_eq,exists_prop,or_and_right,
      exists_or]
  rw [e]
  exact S.cell.connected_frontier

lemma nodes_meet : ∃ k, k ∈ S.nodes 0 ∧ k ∈ S.nodes 1 := by
  obtain ⟨x,_,a,b⟩ := isPreconnected_closed_iff.mp S.ring_conn.isPreconnected _ _
    (S.closed 0) (S.closed 1) Subset.rfl ⟨_,.inl S.three,S.three⟩ ⟨_,.inr S.zero,S.zero⟩
  simp only [track,mem_iUnion,exists_prop] at a b
  obtain ⟨k,hk,h₁⟩ := a
  obtain ⟨l,hl,h₂⟩ := b
  rcases k.arc.body_or_tip h₁ with g|⟨b,rfl⟩
  · have e : k.x = l.x := by
      by_contra ne
      have d := S.diameter (S.ring_node (S.nodes_sub hk)) (S.ring_node (S.nodes_sub hl))
      exact side_ne (S.cell.sh_body_side (S.nodes_sub hk) (S.nodes_sub hl) ne d g)
        ((dist_comm _ _).trans (l.arc.dist_mem h₂))
    exact ⟨_, hk,(S.inj (S.nodes_sub hk) (S.nodes_sub hl) e).symm ▸ hl⟩
  · have n : k.nbr b ∈ S.nodes 1 := S.adj_node rfl hk (k.adj_nbr b)
    have adj := S.cell.sh_incident (S.nodes_sub n) (S.nodes_sub hl)
      (by rw [k.nbr_x]; exact h₂)
    exact ⟨_,S.adj_node rfl hl adj.symm,n⟩

lemma odd : Odd S.g.period := by
  obtain ⟨_,⟨i,hi,rfl⟩,j,hj,e⟩ := S.nodes_meet
  change i%2 = 0 at hi
  change j%2 = 1 at hj
  have d := (S.g.eq_iff_dvd j i).mp e
  rw [Nat.odd_iff]
  by_contra h
  have : (2:ℤ) ∣ j-i := dvd_trans (by omega) d
  omega

lemma five : 5 ≤ S.g.period := by
  by_contra h
  have d := (Ribbon.triple_dists S.g 0).1
  have odd := Nat.odd_iff.mp S.odd
  have e : S.g 3 = S.g 0 := by
    rw [S.g.eq_iff_dvd]
    rcases show S.g.period = 1 ∨ S.g.period = 3 by omega with e|e <;> rw [e] <;> decide
  exact (dist_pos.mp d) (congrArg Knot.x e.symm)

def wheel : WheelBase H where
  toCell := S.cell
  n := S.g.period
  vert := S.g
  label := S.label
  n_odd := S.odd
  n_ge := S.five
  verts_eq := rfl
  sides_eq := rfl
  vert_eq := S.g.eq_iff_modEq _ _
  adj := S.g.adj
  narrow := S.P
  wide := S.R
  inside_vert _ := rfl
  disk_test := S.mem.trans forall_mem_range

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Spokes
