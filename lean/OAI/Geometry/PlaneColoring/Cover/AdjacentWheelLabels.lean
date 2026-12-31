module

public import OAI.Geometry.PlaneColoring.Cover.Knot.ArcTests
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.ChainInduction

/-!
# Wheel facts before identification of the label graph
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover}

namespace ShapeGeometry

variable {a b c : Color}

end ShapeGeometry

open ShapeGeometry

namespace WheelBase

variable (W : WheelBase H) {i j : ℤ} {x y : ℂ}

local notation "v" => W.vert
local notation "L" => W.label
local notation "a" => W.center

lemma sh_prev (i) : (v i).Adj (v (i-1)) := by simpa using (W.adj (i-1)).symm

lemma sh_P (i) : (v i).P = {a,L i} := W.narrow i
lemma sh_R (i) : (v i).R = {L (i-1), L (i+1)} := W.wide i

lemma sh_center (i) : a ∈ (v i).P := (W.sh_P i).symm ▸ pair_left ..
lemma sh_label (i) : L i ∈ (v i).P := (W.sh_P i).symm ▸ pair_right ..

lemma sh_label_eq (e : v i = v j) : L i = L j :=
  pair_unique (by rw [← W.sh_P, ← W.sh_P, e])

lemma sh_adj_disjoint (h : (v i).Adj (v j)) : Disjoint (v i).trace (v j).trace :=
  disjoint_left.mpr fun _ ti tj => ((v j).arc.dist_lt h.symm.mem tj).ne ((v i).sh_dist ti)

lemma sh_front (i) : (v i).x ∈ frontier W.K :=
  W.side_front (W.vert_side _) (W.adj i).symm.mem

lemma sh_vertex_mem (i) : (v i).x ∈ W.K := W.closed.frontier_subset (W.sh_front i)

lemma sh_convex : Convex ℝ W.K := by
  have e : W.K = ⋂ i, Metric.closedBall (v i).x 1 :=
    by ext; rw [W.disk_test,mem_iInter]; rfl
  rw [e]
  exact convex_iInter fun _ => convex_closedBall ..

lemma sh_terminal (ne : ∀ i, (v i).x ≠ y)
    (hx : x ∈ frontier W.K) (d : dist x y = 1) : Terminal y W.K x := by
  obtain ⟨k,hk,t⟩ := W.front_iff.mp hx
  rw [W.sides_eq,W.verts_eq] at hk
  obtain ⟨i,rfl⟩ := hk
  exact ⟨W.closed.frontier_subset hx,d,_,(ne i).symm,fun _ hz => W.disk_test.mp hz i,
    (dist_comm _ _).trans ((v i).sh_dist t)⟩

lemma sh_isolation (ha : y ∈ H a) (outside : y ∉ W.K) (hx : x ∈ W.K) : 1 ≤ dist x y := by
  rw [dist_comm]
  refine ge_of_front W.compact (fun h => outside (interior_subset h)) (fun z hz => ?_) x hx
  by_contra! near
  obtain ⟨i,far⟩ := not_forall.mp (mt W.disk_test.mpr outside)
  exact H.straddle W.connected_frontier.2 W.sh_center_front
    ⟨_,hz,near⟩ ⟨_,W.sh_front i,not_le.mp far⟩ ha

variable [H.Knots]

lemma sh_lt (non : ¬(v i).Adj (v j)) : dist (v i).x (v j).x < 1 :=
  lt_of_le_of_ne (W.disk_test.mp (W.sh_vertex_mem i) j) fun e =>
    non (W.sh_incident (W.vert_mem i) (W.vert_side j)
      (W.tight (W.vert_side _) (W.sh_vertex_mem _) e))

lemma sh_ne (i) : a ≠ L i :=
  Finset.card_pair_eq_two_iff.mp (by rw [← W.sh_P]; exact (v i).crown.narrow_card)

lemma sh_flank (i) : L (i-1) ≠ L (i+1) :=
  Finset.card_pair_eq_two_iff.mp (by rw [← W.sh_R]; exact (v i).crown.wide_card)

lemma sh_two (i) : Two (v i) (v (i-1)) (v (i+1)) :=
  ⟨W.sh_prev i,W.adj i,fun e => W.sh_flank i (W.sh_label_eq e)⟩

lemma sh_adj_wide (h : (v i).Adj (v j)) : L j ∈ (v i).R := by
  rw [W.sh_R,pair_mem]
  exact ((W.sh_two i).only h).imp W.sh_label_eq W.sh_label_eq

lemma sh_adj_ne (h : (v i).Adj (v j)) : L i ≠ L j :=
  fun e => Finset.disjoint_left.mp (v i).crown.narrow_disjoint
    (W.sh_label i) (e.symm ▸ W.sh_adj_wide h)

lemma sh_step_legal (h : (v i).Adj (v j)) : H.Legal (v i).x {a,L i,L j} := by
  rw [Finset.pair_comm (L i) (L j),Finset.insert_comm,← W.sh_P]
  exact (v i).crown.legal_insert (W.sh_adj_wide h)

lemma sh_step_card (h : (v i).Adj (v j)) : ({a,L i,L j}:Palette).card = 3 :=
  Palette.card_triple (W.sh_ne i) (W.sh_ne j) (W.sh_adj_ne h)

end WheelBase
end OAI.Geometry.PlaneColoring.Cover
