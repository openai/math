module

public import OAI.Geometry.PlaneColoring.Cover.KnotPartition
public import OAI.Geometry.PlaneColoring.Cover.AdjacentWheelLabels
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.DiskTangency

/-!
# Double junctions

At a vertex shared by two distinct shapes their two knots are antipodal;
the shapes are confined to opposite tangent disks. Any neighbor of one of
the knots is strictly far from the other shape, except from the vertex
itself. A wheel and pod cannot meet here by wheel isolation.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open ShapeGeometry

variable {H : Cover} {S T : Shape H} {k l : Knot H}

lemma Pod.sh_double_vertex (P : Pod H) (hk : k ∈ P.verts)
    (d : H.Double k.x) : k = P.root := by
  rw [P.verts_eq] at hk
  rcases hk with h|⟨b,rfl⟩
  · exact h
  · exact (P.ear_single b d).elim

lemma Shape.sh_center_double (hk : k ∈ S.verts) (d : H.Double k.x) : S.center ∈ k.P := by
  cases S with
  | wheel W =>
    change k ∈ W.verts at hk
    rw [W.verts_eq] at hk
    obtain ⟨i,rfl⟩ := hk
    exact W.sh_center i
  | pod P =>
    obtain rfl := P.sh_double_vertex hk d
    unfold Knot.P
    exact P.root_narrow.symm ▸ pair_left ..

lemma Shape.sh_disk_double (hk : k ∈ S.verts) (d : H.Double k.x)
    {s} (adj : k.Adj s) : S.K ⊆ Metric.closedBall s.x 1 := by
  have side := (S.incident adj).mp hk
  suffices S.inside s = true by
    have sub := S.side_constraint side
    rw [this] at sub; exact sub
  cases S with
  | wheel W =>
    change s ∈ W.sides at side
    rw [W.sides_eq,W.verts_eq] at side
    obtain ⟨i,rfl⟩ := side
    exact W.inside_vert i
  | pod P =>
    obtain rfl := P.sh_double_vertex hk d
    have t := P.double_typeI d
    change s ∈ P.sides at side
    rw [P.sides_eq] at side
    rcases side with rfl|⟨b,rfl⟩
    · exact ((P.roots_typeI t).1.ne adj.dist_eq.symm).elim
    · exact (P.inside_leg b).trans t

lemma Shape.sh_contact_avoid [H.Knots] [H.Good] [H.HasParity]
    (finite : (S.K ∩ T.K).Finite) (side : k ∈ S.sides)
    {x} (t : x ∈ k.trace) (hit : x ∈ T.K) : T.center ∉ k.P := by
  intro ha
  have sub := propagate (k.arc.isConnected_trace _).isPreconnected ⟨x,t,hit⟩ T.closed
    (fun _ _ hx => (T.sh_confined hx).mono fun _ g hy => g (k.trace_subset_color ha hy))
  exact k.trace_infinite (finite.subset (subset_inter (S.side_K side) sub))

namespace ShapeGeometry

structure Junction (S T : Shape H) (k l : Knot H) : Prop where
  ne : S ≠ T
  left : k ∈ S.verts
  right : l ∈ T.verts
  point : k.x = l.x

namespace Junction

variable (h : Junction S T k l)
include h

lemma symm : Junction T S l k := ⟨h.ne.symm,h.right,h.left,h.point.symm⟩
lemma knot_ne : k ≠ l := Shape.sh_different_vertex h.ne h.left h.right
lemma double : H.Double k.x := k.double_of_ne h.point h.knot_ne

lemma center : S.center ∈ k.P := Shape.sh_center_double h.left h.double

lemma other : T.center ∈ k.P := by
  unfold Knot.P
  rw [h.point]
  exact h.symm.center

variable [H.Knots] {x : ℂ}

lemma left_mem : k.x ∈ S.K := S.sh_vertex h.left
lemma right_mem : k.x ∈ T.K := h.point.symm ▸ h.symm.left_mem

lemma far {s} (adj : k.Adj s) (mem : x ∈ T.K) (ne : x ≠ k.x) :
    1 < dist x s.x := by
  obtain ⟨b,e⟩ := adj.1
  have reflect : (l.nbr b).x = k.x + (k.x-s.x) := by
    rw [l.nbr_x,e]
    unfold Knot.tip
    rw [l.arc_eq_antipode h.symm.point h.symm.knot_ne,← h.point,ShortArc.antipode_tip]
  have sep : dist (l.nbr b).x s.x = 2 := by
    rw [reflect,dist_eq_norm,show k.x+(k.x-s.x)-s.x=(2:ℂ)*(k.x-s.x) by ring,
      norm_mul,← dist_eq_norm,adj.dist_eq]
    norm_num
  have sub := Shape.sh_disk_double h.right h.symm.double (l.adj_nbr b)
  exact tangent_far (r:=1) (x:=(l.nbr b).x) (by rw [sep]; norm_num)
    (sub h.right_mem) adj.dist_eq.le (sub mem) ne

lemma singleton (hx : x ∈ S.K) (hy : x ∈ T.K) : x = k.x := by
  by_contra ne
  exact (h.far (k.adj_nbr false) hy ne).not_ge
    (Shape.sh_disk_double h.left h.double (k.adj_nbr false) hx)

variable [H.Good] [H.HasParity]

lemma center_ne : S.center ≠ T.center := by
  intro e
  have finite : (S.K ∩ T.K).Finite :=
    (finite_singleton k.x).subset (fun _ p => h.singleton p.1 p.2)
  have side := S.sh_vnbr h.left false
  exact Shape.sh_contact_avoid finite side (k.adj_nbr false).symm.mem h.right_mem
    (e ▸ S.center_side side)

/-- Identifies center colors from any description of the narrow pair. -/
lemma read {a : Color} (e : k.P = {S.center,a}) : T.center = a :=
  (pair_mem.mp (e ▸ h.other)).resolve_left h.center_ne.symm

end Junction

namespace Junction

variable [H.Knots] {W V : Wheel H}

lemma repeat_vertex (h : Junction S (.wheel V) k l)
    {u : Knot H} (hu : u ∈ S.verts) (col : V.center ∈ u.P) (d : dist k.x u.x < 1) : u = k := by
  have hv := H.mem_M.mp (u.crown.narrow_subset col)
  have inside : u.x ∈ V.K :=
    of_not_not fun outside => d.not_ge (V.sh_isolation hv outside h.right_mem)
  exact S.inj_verts hu h.left (h.singleton (S.sh_vertex hu) inside)

variable [H.Good] [H.HasParity]

lemma pod_wheel {P : Pod H} (h : Junction (.pod P) (.wheel V) k l) : False := by
  obtain rfl := P.sh_double_vertex h.left h.double
  have col : V.center ∈ (P.ear false).P := by
    have : V.center = P.fill := h.read P.root_narrow
    rw [this]
    unfold Knot.P
    rw [P.ear_narrow]; exact pair_left ..
  have d := (P.leg false).arc.dist_lt (P.leg_root false).mem (P.leg_ear false).mem
  exact (P.root_ne_ear false).symm (h.repeat_vertex (P.ear_mem false) col d)

lemma five (h : Junction (.wheel W) (.wheel V) k l) : W.n = 5 ∧ W.period = 5 := by
  obtain ⟨i,rfl⟩ : k ∈ range W.vert := W.verts_eq ▸ (show k ∈ W.verts from h.left)
  let j : ℤ := i+W.period
  have rep : W.label i = W.label j := W.label_eq.mpr (by simp [Int.ModEq,j])
  have col : V.center = W.label j :=
    (show V.center = W.label i from h.read (W.sh_P i)).trans rep
  have e := h.repeat_vertex (u:=W.vert j) (W.vert_mem _)
    (col.symm ▸ W.sh_label j)
    (W.sh_lt (fun a => W.sh_adj_ne a rep))
  have dvd : W.n ∣ W.period := by
    simpa only [Int.modEq_iff_dvd,j,add_sub_cancel_left, Int.natCast_dvd_natCast] using
      W.vert_eq.mp e.symm
  have eq := Nat.dvd_antisymm dvd W.period_dvd
  have := W.n_ge
  rcases W.period_cases with p|p <;> omega

end Junction
end ShapeGeometry
end OAI.Geometry.PlaneColoring.Cover
