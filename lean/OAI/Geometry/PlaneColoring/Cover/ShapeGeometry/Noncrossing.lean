module

public import OAI.Geometry.PlaneColoring.Cover.BoundaryContacts
public import OAI.Geometry.PlaneColoring.Cover.NearestPodPoint

/-!
# Noncrossing and possible nesting

If one frontier meets another interior, propagate the closure of this part
along the whole frontier. It follows a pod is strictly inside a wheel. Otherwise,
the shapes can only meet on their frontiers.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

variable {H : Cover}

/-- The only possible nesting direction for two shapes. -/
def Nest (S T : Shape H) : Prop :=
  ∃ P W, S = .pod P ∧ T = .wheel W ∧ P.K ⊆ interior W.K

namespace Nest

variable {S T : Shape H}

lemma subset (h : Nest S T) : S.K ⊆ interior T.K := by
  obtain ⟨_,_,rfl,rfl,n⟩ := h; exact n

lemma not_kept (h : Nest S T) : ¬S.Kept := by
  obtain ⟨_,_,rfl,rfl,n⟩ := h; exact fun k => k ⟨_,rfl,_,n⟩

lemma not_pod {P : Pod H} : ¬Nest S (.pod P) := by
  rintro ⟨_,_,_,e,_⟩
  exact Shape.pod_ne_wheel e

lemma not_wheel {W : Wheel H} : ¬Nest (.wheel W) S :=
  fun h => h.not_kept (Shape.kept_wheel W)

variable [H.Knots] [H.Good] [H.HasParity]

/-- If S's frontier enters T, all its points do, except for possible contacts at
non-crowns witnessed by some exterior-side constraint of T. -/
private lemma along (ne : S ≠ T) (hit : (frontier S.K ∩ interior T.K).Nonempty) :
    ∀ x ∈ frontier S.K, x ∈ interior T.K ∨
      (¬H.Crown x ∧ ∃ l ∈ T.sides, T.inside l = false) := by
  let A := closure (frontier S.K ∩ interior T.K)
  have sub : A ⊆ T.K :=
    closure_minimal (inter_subset_right.trans interior_subset) T.closed
  have front : frontier S.K ⊆ A := by
    obtain ⟨_,m⟩ := hit
    refine propagate S.connected_frontier.2 ⟨_,m.1,subset_closure m⟩ isClosed_closure ?_
    intro x hx a
    by_cases i : x ∈ interior T.K
    · exact (isOpen_interior.eventually_mem i).mono
        (fun y iy hy => subset_closure ⟨hy,iy⟩)
    obtain ⟨_,_,loc⟩ := Shape.sh_limit_contact ne (mem_closure_iff_frequently.mp a) hx
      ⟨subset_closure (sub a),i⟩
    filter_upwards [loc] with y g hy
    by_cases e : y = x
    · exact e.symm ▸ a
    exact subset_closure ⟨hy,g hy e⟩
  intro x hx
  have a := front hx
  by_cases i : x ∈ interior T.K
  · exact .inl i
  obtain ⟨nc,out,_⟩ := Shape.sh_limit_contact ne (mem_closure_iff_frequently.mp a) hx
    ⟨subset_closure (sub a),i⟩
  exact .inr ⟨nc,out⟩

lemma of_front (ne : S ≠ T) (hit : (frontier S.K ∩ interior T.K).Nonempty) : Nest S T := by
  have along := along ne hit
  cases T with
  | pod P =>
    obtain ⟨k,hk⟩ := S.nonempty_verts
    exfalso
    have ins := (along _ (S.sh_vertex_front hk)).resolve_right (fun e => e.1 k.crown)
    exact P.sh_no_crown ins k.crown
  | wheel W =>
    have front : frontier S.K ⊆ interior W.K := by
      refine fun _ hx => (along _ hx).resolve_right ?_
      rintro ⟨_,l,m,d⟩
      change l ∈ W.sides at m
      rw [W.sides_eq,W.verts_eq] at m
      obtain ⟨i,rfl⟩ := m
      have := (W.inside_vert i).symm.trans d
      contradiction
    cases S with
    | wheel V =>
      -- Unit distance in the interior, impossible.
      exfalso
      have atV (i) := front (V.sh_front i)
      have sub : W.K ⊆ Metric.closedBall (V.vert 0).x 1 :=
        fun _ hx => W.sh_diam hx (interior_subset (atV 0))
      have := interior_mono sub (atV 1)
      rw [interior_closedBall', Metric.mem_ball] at this
      exact this.ne (V.adj 0).symm.dist_eq
    | pod P =>
      have sub : P.K ⊆ W.K := by
        refine fun x hx => W.disk_test.mpr (fun i => ?_)
        rw [dist_comm]
        exact le_of_front P.compact
          (fun _ hy => W.sh_diam (W.sh_vertex_mem i) (interior_subset (front hy))) x hx
      refine ⟨P,W,rfl,rfl,fun x hx => ?_⟩
      by_cases i : x ∈ interior P.K
      · exact interior_mono sub i
      exact front ⟨subset_closure hx,i⟩

lemma of_front_subset (ne : S ≠ T) (sub : frontier S.K ⊆ T.K) : Nest S T := by
  apply of_front ne
  by_contra g
  exact S.sh_front_infinite ((Shape.sh_finite_contact ne).subset
    (fun x hx => ⟨hx,subset_closure (sub hx), fun i => g ⟨x,hx,i⟩⟩))

lemma gap (ne : S ≠ T) (no : ¬Nest S T) (no' : ¬Nest T S) : Disjoint (interior S.K) T.K := by
  refine disjoint_left.mpr fun x i m => ?_
  have sub : interior S.K ⊆ T.K := by
    intro y hy
    by_contra n
    obtain ⟨z,j,f⟩ := switch_front S.connected_interior.2 ⟨x,i,m⟩ ⟨y,hy,n⟩
    exact no' (of_front ne.symm ⟨z,f,j⟩)
  have inside := closure_minimal sub T.closed
  rw [S.regular] at inside
  exact no (of_front_subset ne (S.closed.frontier_subset.trans inside))

lemma gap_front (ne : S ≠ T) (no : ¬Nest S T) (no' : ¬Nest T S)
    {x} (s : x ∈ S.K) (t : x ∈ T.K) : x ∈ frontier S.K :=
  ⟨subset_closure s,fun i => disjoint_left.mp (gap ne no no') i t⟩

lemma finite (ne : S ≠ T) (no : ¬Nest S T) (no' : ¬Nest T S) : (S.K ∩ T.K).Finite :=
  (Shape.sh_finite_contact ne).subset fun _ p =>
    ⟨gap_front ne no no' p.1 p.2, gap_front ne.symm no' no p.2 p.1⟩

end Nest

variable [H.Knots] [H.Good] [H.HasParity]
variable {S T : Shape H}

omit [H.Knots] [H.Good] [H.HasParity] in
lemma kept_no_nest (ks : S.Kept) : ¬Nest S T := fun h => h.not_kept ks

lemma disjoint_kept (ks : S.Kept) (kt : T.Kept) (ne : S ≠ T) :
    Disjoint (interior S.K) T.K :=
  Nest.gap ne (kept_no_nest ks) (kept_no_nest kt)

lemma disjoint_pod {P Q : Pod H} (ne : P ≠ Q) :
    Disjoint (interior P.K) Q.K :=
  Nest.gap (Shape.pod_inj.not.mpr ne) Nest.not_pod Nest.not_pod

lemma pod_front_ne {P : Pod H} (ne : S ≠ .pod P) : ¬frontier S.K ⊆ P.K :=
  fun sub => Nest.not_pod (Nest.of_front_subset ne sub)

lemma kept_finite (ks : S.Kept) (kt : T.Kept) (ne : S ≠ T) :
    (S.K ∩ T.K).Finite :=
  Nest.finite ne (kept_no_nest ks) (kept_no_nest kt)

lemma contact_side (ks : S.Kept) (kt : T.Kept) {s} (side : s ∈ S.sides)
    {x} (t : x ∈ s.trace) {a} (ha : a ∈ s.P) (other : a ≠ S.center)
    (mem : x ∈ T.K) : a ≠ T.center := by
  rintro rfl
  have ne : S ≠ T := by rintro rfl; exact other rfl
  exact Shape.sh_contact_avoid (kept_finite ks kt ne) side t mem ha

lemma contact_open {s x} (ks : S.Kept) (kt : T.Kept) (ne : S ≠ T)
    (side : s ∈ S.sides) (body : x ∈ s.body) (mem : x ∈ T.K) :
    S.center ≠ T.center ∧
      ∃ t ∈ T.sides, ∃ a, x ∈ t.body ∧
        H.M x = {S.center,T.center,a} ∧
        s.P = {S.center,a} ∧ t.P = {T.center,a} := by
  have m := S.side_K side (s.sh_body_trace body)
  obtain ⟨t,side',body'⟩ := Shape.sh_body (Nest.gap_front ne.symm
    (kept_no_nest kt) (kept_no_nest ks) mem m) (s.body_not_crown body)
  have n := Shape.sh_contact_avoid (kept_finite ks kt ne) side (s.sh_body_trace body) mem
  have n' := Shape.sh_contact_avoid (kept_finite kt ks ne.symm) side' (t.sh_body_trace body') m
  obtain ⟨a,sa,ta⟩ := Knot.sh_shared body body'
  have an : S.center ≠ a := by rintro rfl; exact n' ta
  have an' : T.center ≠ a := by rintro rfl; exact n sa
  have neq : S.center ≠ T.center := fun e => n (e ▸ S.center_side side)
  have p := Palette.eq_pair (p:=s.P) s.crown.narrow_card (S.center_side side) sa an
  have q := Palette.eq_pair (p:=t.P) t.crown.narrow_card (T.center_side side') ta an'
  refine ⟨neq,t,side',a,body',?_,p,q⟩
  have union : s.P ∪ t.P = {S.center,T.center,a} := by
    rw [p,q,Finset.insert_union,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
      (pair_right ..))]
  exact (Knot.sh_open_colors body body'
    (by rw [union,Palette.card_triple neq an an'])).2.trans union

lemma wheel_test (W : Wheel H) (i) :
    ∃ x ∈ (W.vert i).body, H.M x = {W.center,W.label i} ∧
      ∀ S : Shape H, x ∈ S.K → S = .wheel W := by
  obtain ⟨x,body,p⟩ := (W.vert i).sh_pair_point
  refine ⟨x,body,p.trans (W.sh_P i),fun S m => ?_⟩
  by_contra ne
  have t := (W.vert i).sh_body_trace body
  have notI := (W.side_front (W.vert_side _) t).2
  have no : ¬Nest S (.wheel W) := fun h => notI (h.subset m)
  have sf := Nest.gap_front ne no Nest.not_wheel m (W.side_K (W.vert_side _) t)
  apply Shape.sh_contact_avoid (Nest.finite (Ne.symm ne) Nest.not_wheel no) (W.vert_side i) t m
  rw [← p]
  exact H.mem_M.mpr (S.sh_center_front sf)

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
