module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.RadialChamber
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.PodPairPattern

/-!
# Constructing the two pod cells

Apply the chamber construction to the six-cycle.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

lemma closure_body (a : ShortArc) (x : ℂ) : closure (a.body x) = a.trace x := by
  refine Set.Subset.antisymm
    (closure_minimal (a.body_subset x) (a.isCompact_trace x).isClosed) ?_
  unfold ShortArc.trace
  rw [← closure_Ioo a.lt.ne]
  exact (continuous_const.add continuous_ray).continuousOn.image_closure

namespace Pattern

variable {H : Cover} (P : Pattern H) {s t v : Knot H} {z : ℂ}

open Classical in
def inside (s : Knot H) := if s = P.base then !P.i else P.i

lemma inside_base : P.inside P.base = !P.i := ite_eq_left rfl

def roof : Set ℂ := ⋃ b, (P.leg b).trace

def span : Set ℂ := insert P.root.x (⋃ b, (P.leg b).body)

lemma connected_span : IsConnected P.span := by
  let f b := insert P.root.x (P.leg b).body
  have c (b) : IsConnected (f b) := by
    refine ((P.leg b).arc.isConnected_body _).subset_closure (subset_insert _ _) ?_
    rw [closure_body]
    exact insert_subset (P.r b).symm.mem ((P.leg b).arc.body_subset _)
  have e : P.span = f false ∪ f true := by
    ext; simp [f,span,or_assoc]
  rw [e]
  exact IsConnected.union ⟨P.root.x, mem_insert _ _, mem_insert _ _⟩ (c _) (c _)

lemma compact_roof : IsCompact P.roof :=
  isCompact_iUnion fun b => (P.leg b).arc.isCompact_trace _

lemma span_closure : closure P.span = P.roof := by
  refine Set.Subset.antisymm (closure_minimal ?_ P.compact_roof.isClosed)
    (iUnion_subset fun b => ?_)
  · exact insert_subset (mem_iUnion.mpr ⟨false,(P.r false).symm.mem⟩)
      (iUnion_mono fun b => (P.leg b).arc.body_subset _)
  · rw [Knot.trace, ← closure_body]
    exact closure_mono fun _ hz => .inr (mem_iUnion.mpr ⟨b,hz⟩)

variable [H.Knots]

abbrev sides := P.swap.verts

lemma base_side : P.base ∈ P.sides := P.swap.root_vert
lemma leg_side (b) : P.leg b ∈ P.sides := P.swap.ear_vert b

lemma inside_leg (b) : P.inside (P.leg b) = P.i :=
  ite_eq_right (P.swap.leg_two b).ne.symm

def frame : Frame :=
  ⟨P.base.x, fun b => (P.leg b).x,
    fun b => (P.swap.leg_two b).ne_x,
    fun b => (P.swap.leg_two b).lt⟩

lemma region_iff :
    z ∈ P.frame.region P.i ↔ ∀ s ∈ P.sides, z ∈ closedSide s.x (P.inside s) := by
  show (_ ∧ _) ↔ ∀ s ∈ insert P.base (range P.leg), _
  simp only [forall_mem_insert, forall_mem_range, inside_base, inside_leg]
  rfl

variable [H.Ribbon]

lemma vertex_cmp (hv : v ∈ P.verts) (hs : s ∈ P.sides) :
    v.x ∈ s.trace ∨ v.x ∈ side s.x (P.inside s) := by
  change s ∈ insert P.base (range P.leg) at hs
  rcases hv with rfl|⟨b,rfl⟩ <;> rcases hs with rfl|⟨c,rfl⟩
  · rw [P.inside_base]; exact .inr P.root_dist.1
  · exact .inl (P.r c).symm.mem
  · exact .inl (P.e b).symm.mem
  · by_cases ne : b = c
    · subst c; exact .inl (P.m b).mem
    rw [P.inside_leg]
    exact .inr (P.ear_side ne)

omit [H.Knots] [H.Ribbon] in
private lemma cmp_closed (h : z ∈ s.trace ∨ z ∈ side s.x (P.inside s)) :
    z ∈ closedSide s.x (P.inside s) :=
  h.elim (fun hz => side_eq ((dist_comm _ _).trans (s.arc.dist_mem hz))) (fun hz => side_sub hz)

lemma tip_cmp (ht : t ∈ P.sides) (hs : s ∈ P.sides) (b) :
    t.tip b ∈ s.trace ∨ t.tip b ∈ side s.x (P.inside s) := by
  rw [← t.nbr_x]
  exact P.vertex_cmp (P.swap.opposite ht (t.adj_nbr b)) hs

lemma body_cmp (ht : t ∈ P.sides) (hs : s ∈ P.sides) (ne : t ≠ s) (hz : z ∈ t.body) :
    z ∈ side s.x (P.inside s) :=
  body_side (a := t.arc) (fun g => ne (P.swap.inj_verts ht hs g)) (P.swap.verts_dist ht hs).le
    (fun b => P.cmp_closed (P.tip_cmp ht hs b)) hz

lemma trace_cmp (ht : t ∈ P.sides) (hs : s ∈ P.sides) (hz : z ∈ t.trace) :
    z ∈ s.trace ∨ z ∈ side s.x (P.inside s) := by
  by_cases e : t = s
  · subst s; exact .inl hz
  rcases t.arc.body_or_tip hz with g|⟨b,rfl⟩
  · exact .inr (P.body_cmp ht hs e g)
  · exact P.tip_cmp ht hs b

lemma trace_region (ht : t ∈ P.sides) (hz : z ∈ t.trace) : z ∈ P.frame.region P.i :=
  P.region_iff.mpr (fun _ hs => P.cmp_closed (P.trace_cmp ht hs hz))

def chamber : Chamber where
  toFrame := P.frame
  i := P.i
  a := P.base.arc
  roof := P.roof
  span := P.span
  base_region _ hz := P.trace_region P.base_side hz
  tips b := by
    change P.swap.root.tip b ∈ P.roof
    rcases (P.swap.root_two (b:=false) (c:=true) (by decide)).tips b with h|h <;> rw [h]
    · exact mem_iUnion.mpr ⟨false,(P.m false).mem⟩
    · exact mem_iUnion.mpr ⟨true,(P.m true).mem⟩
  roof_region := iUnion_subset (fun b _ hz => P.trace_region (P.leg_side b) hz)
  roof_leg h := by
    obtain ⟨b,h⟩ := mem_iUnion.mp h
    exact ⟨b, (dist_comm _ _).trans ((P.leg b).arc.dist_mem h)⟩
  compact_roof := P.compact_roof
  span_conn := P.connected_span
  span_closure := P.span_closure
  span_away h := by
    rcases h with rfl|h
    · exact side_ne P.root_dist.1
    obtain ⟨b,h⟩ := mem_iUnion.mp h
    exact side_ne (P.body_cmp (P.leg_side b) P.base_side (P.swap.leg_two b).ne.symm h)

lemma front :
    z ∈ frontier P.chamber.K ↔ ∃ s ∈ P.sides, z ∈ s.trace := by
  rw [P.chamber.frontier_K]
  change z ∈ P.base.trace ∪ ⋃ b, (P.leg b).trace ↔
    ∃ s ∈ insert P.base (range P.leg), z ∈ s.trace
  simp

lemma tight (hs : s ∈ P.sides) (hz : z ∈ P.chamber.K) (d : dist z s.x = 1) :
    z ∈ s.trace := by
  have sub : P.chamber.K ⊆ closedSide s.x (P.inside s) :=
    fun _ h => P.region_iff.mp h.1 _ hs
  have ni : z ∉ interior P.chamber.K := fun g =>
    side_ne (interior_side ▸ interior_mono sub g) d
  obtain ⟨t,ht,h⟩ := P.front.mp ⟨subset_closure hz,ni⟩
  exact (P.trace_cmp ht hs h).resolve_right (fun g => side_ne g d)

variable {P} {a b : Color} {w : Bool → Color}

def Labels.pod (h : P.Labels a b w) : PodBase H where
  K := P.chamber.K
  center := a
  verts := P.verts
  sides := P.sides
  inside := P.inside
  compact := P.chamber.compact_K
  regular := P.chamber.regular
  connected_interior := P.chamber.connected_interior
  connected_frontier := P.chamber.connected_frontier
  finite_verts := (finite_range _).insert _
  finite_sides := (finite_range _).insert _
  nonempty_verts := ⟨_,P.root_vert⟩
  inj_verts := P.inj_verts
  front_iff := P.front
  incident ad := ⟨fun hv => P.opposite hv ad, fun hs => P.swap.opposite hs ad.symm⟩
  center_side := by
    rintro s (rfl|⟨t,rfl⟩)
    · change a ∈ P.swap.root.P
      rw [h.swap.root]; exact pair_right ..
    · change a ∈ (P.leg t).P
      rw [h.leg]; exact pair_left ..
  side_constraint hs _ hz := P.region_iff.mp hz.1 _ hs
  tight := P.tight
  local_constraints hz := (P.chamber.local_region hz).mono
    (fun _ hy hw => hy (P.region_iff.mpr hw))
  typeI := P.i
  root := P.root
  ear := P.ear
  base := P.base
  leg := P.leg
  fill := b
  wide := w
  wild t := (h.swap.around t).2.choose
  verts_eq := rfl
  sides_eq := rfl
  root_ne_ear t := (P.leg_two t).ne
  ear_inj := P.ear_inj
  base_adj t := (P.e t).symm
  leg_root t := (P.r t).symm
  leg_ear := P.m
  root_narrow := h.root
  root_wide := h.wide
  ear_narrow t := (h.around t).1
  ear_wide t := (h.swap.around t).2.choose_spec
  inside_base := P.inside_base
  inside_leg := P.inside_leg
  chamber_full := P.chamber.full
  roots_typeI hi := by
    have d := P.root_dist
    rw [hi] at d
    exact d
  ear_single := P.ear_single
  double_typeI d := (P.sr false).mp ((P.r false).ntie.pos_of_double d)

lemma exists_pair (P : Pattern H) : ∃ Q : PodCore H, Q.root = P.root := by
  obtain ⟨_,_,_,h⟩ := P.labels
  exact ⟨⟨h.pod,h.swap.pod,⟨rfl,rfl,rfl,rfl,rfl,P.disjoint⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,P.disjoint.symm⟩⟩,rfl⟩

end Pattern
end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
