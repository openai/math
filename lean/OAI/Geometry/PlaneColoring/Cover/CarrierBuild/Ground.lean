module

public import OAI.Geometry.PlaneColoring.Cover.SurgeryGeometry
public import OAI.Geometry.PlaneColoring.Cover.KnotRules

/-! Kept geometry on the ground. -/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {S T : Shape H} {x : ℂ}

/-- Ground points which get a disk in the carrier. -/
def corners (H : Cover) : Set ℂ := H.ground ∩ {x | H.Crown x}

lemma inside_of_not_ground (hx : x ∉ H.ground) :
    ∃ S : Shape H, S.Kept ∧ x ∈ interior S.K := by
  contrapose! hx
  exact hx

lemma ground_front (hg : x ∈ H.ground) (hS : S.Kept) (hx : x ∈ S.K) :
    x ∈ frontier S.K :=
  S.closed.frontier_eq ▸ (show x ∈ S.K \ interior S.K from ⟨hx,hg S hS⟩)

lemma exists_side (S : Shape H) : Nonempty S.sides := by
  obtain ⟨x,hx⟩ := S.connected_frontier.nonempty
  obtain ⟨k,hk,_⟩ := S.front_iff.mp hx
  exact ⟨⟨k,hk⟩⟩

lemma kept_of_ground (hg : x ∈ H.ground) (hx : x ∈ S.K) : S.Kept := by
  rintro ⟨P,rfl,W,h⟩
  exact hg _ (Shape.kept_wheel W) (h hx)

lemma body_of_trace {k : Knot H} (hx : x ∈ k.trace) (hn : ¬H.Crown x) : x ∈ k.body := by
  rcases k.arc.body_or_tip hx with h|⟨b,rfl⟩
  · exact h
  · exact (hn (k.tips b)).elim

variable [H.Shapes]

lemma shape_unique (hS : S.Kept) (hT : T.Kept) (hx : x ∈ interior S.K) (hy : x ∈ T.K) :
    S = T := by
  by_contra h
  exact disjoint_left.mp (Shapes.disjoint hS hT h) hx hy

lemma ground_of_front (hS : S.Kept) (hx : x ∈ frontier S.K) : x ∈ H.ground := by
  intro T hT hxt
  obtain rfl := shape_unique hT hS hxt (S.closed.frontier_subset hx)
  rw [T.closed.frontier_eq] at hx
  exact hx.2 hxt

lemma ground_center (hg : x ∈ H.ground) (hx : x ∈ S.K) : S.center ∈ H.M x :=
  H.mem_M.mpr (Shapes.center_front S.toCell (ground_front hg (kept_of_ground hg hx) hx))

lemma corner_of_vertex (hS : S.Kept) {k} (hk : k ∈ S.verts) : k.x ∈ corners H :=
  ⟨ground_of_front hS (Shapes.vertex_front _ hk),k.crown⟩

lemma vertex_of_corner (hc : x ∈ corners H) (hx : x ∈ S.K) :
    ∃ k ∈ S.verts, k.x = x :=
  Shapes.crown_vertex _ hc.2 (ground_front hc.1 (kept_of_ground hc.1 hx) hx)

lemma wheel_vertex (W : Wheel H) (hc : x ∈ corners H) (hx : x ∈ W.K) :
    ∃ i, (W.vert i).x = x := by
  obtain ⟨k,hk,rfl⟩ := vertex_of_corner (S := .wheel W) hc hx
  change k ∈ W.verts at hk
  rw [W.verts_eq] at hk
  obtain ⟨i,rfl⟩ := hk
  exact ⟨i,rfl⟩

lemma corner_shape [H.Knots] (hc : x ∈ corners H) :
    ∃ S : Shape H, S.Kept ∧ x ∈ S.K := by
  have h : H.Crown x := hc.2
  obtain ⟨k,rfl⟩ := h.exists_knot
  obtain ⟨S,hk,_⟩ := Shapes.vertex k
  have hx := S.closed.frontier_subset (Shapes.vertex_front _ hk)
  exact ⟨S,kept_of_ground hc.1 hx,hx⟩

lemma exposed_exterior {q : Palette} (hg : x ∈ H.ground)
    (he : ∀ a ∈ q, H.Exterior x a) : H.Exposed x q := by
  intro k hx hs
  obtain ⟨S,hk,_⟩ := Shapes.side k
  have h := S.side_K hk (k.arc.body_subset _ hx)
  exact (he _ (hs (S.center_side hk))).ne S (kept_of_ground hg h) h rfl

omit [H.Shapes] in
lemma exposed_crown [H.Knots] (hc : H.Crown x) (q) : H.Exposed x q := by
  intro k hx
  exact (k.body_not_crown hx hc).elim

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
