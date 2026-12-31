module

public import OAI.Geometry.PlaneColoring.Cover.ShapeCells
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.ChainInduction

/-!
# Which shape does a knot belong to?

Each shape uses its component (its vertices and sides together). Canonical
choice of representatives ensures each knot occurs as vertex in at most one
shape; likewise as side. We can work with non-canonical representatives in the
construction on each chain, then apply `sh_from_chain`.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {k l : Knot H}

namespace ShapeCore

variable {C D : ShapeCore H}

private def pick (s : Set (Knot H)) (h : ∃ C : ShapeCore H, block C = s) :=
  Classical.choose h

private lemma pick_eq {s} (h : ∃ C : ShapeCore H, block C = s)
    (e : block C = s) : Canonical C ↔ pick s h = C := by
  subst s; exact Iff.rfl

lemma sh_canonical_exists (C : ShapeCore H) :
    ∃ D : ShapeCore H, D.Canonical ∧ block D = block C := by
  have h : ∃ D : ShapeCore H, block D = block C := ⟨C,rfl⟩
  have e : block (pick _ h) = block C := Classical.choose_spec h
  exact ⟨_,(pick_eq h e).mpr rfl,e⟩

lemma sh_canonical_unique (hc : Canonical C) (hd : Canonical D)
    (e : block C = block D) : C = D :=
  let h : ∃ R : ShapeCore H, block R = block D := ⟨_,e⟩
  ((pick_eq h e).mp hc).symm.trans ((pick_eq h rfl).mp hd)

end ShapeCore

namespace Shape

abbrev sh_core (S : Shape H) : ShapeCore H :=
  Sum.map Wheel.toWheelCore Pod.toPodCore S.kind

abbrev sh_block (S : Shape H) := S.verts ∪ S.sides

def sh_flip (S : Shape H) : Shape H :=
  Sum.elim wheel (fun P => pod P.partner) S.kind

variable (S : Shape H)

lemma sh_core_block : S.sh_core.block = S.sh_block := by
  cases S with
  | wheel W =>
    change W.verts = W.verts ∪ W.sides
    rw [W.sides_eq,union_self]
  | pod P =>
    change P.verts ∪ P.partner.verts = P.verts ∪ P.sides
    rw [P.partner_verts]

lemma sh_core_inj : Function.Injective (sh_core (H:=H)) := by
  intro S T h
  cases S <;> cases T
  · rename_i W W'
    have e : W.toWheelCore = W'.toWheelCore := Sum.inl.inj h
    cases W; cases W'; cases e; rfl
  · cases h
  · cases h
  · rename_i P P'
    have e : P.toPodCore = P'.toPodCore := Sum.inr.inj h
    cases P; cases P'; cases e; rfl

lemma sh_flip_flip : S.sh_flip.sh_flip = S := by cases S <;> rfl

lemma sh_flip_verts : S.sh_flip.verts = S.sides := by
  cases S with
  | wheel W => exact W.sides_eq.symm
  | pod P => exact P.partner_verts

lemma sh_flip_sides : S.sh_flip.sides = S.verts := by
  rw [← sh_flip_verts,sh_flip_flip]

lemma sh_flip_block : S.sh_flip.sh_block = S.sh_block := by
  unfold sh_block
  rw [sh_flip_verts,sh_flip_sides,union_comm]

lemma sh_canonical : S.sh_core.Canonical ∨ S.sh_flip.sh_core.Canonical := by
  cases S with
  | wheel W => exact .inl W.canonical
  | pod P => exact P.canonical

lemma sh_block_adj (h : k.Adj l) : k ∈ S.sh_block ↔ l ∈ S.sh_block := by
  rw [sh_block,mem_union,mem_union,S.incident h, S.incident h.symm, or_comm]

lemma sh_block_chain (g : H.Chain) {i} (hi : g i ∈ S.sh_block) (j) : g j ∈ S.sh_block :=
  ShapeGeometry.step_ind (P := fun n => g n ∈ S.sh_block) (fun n => S.sh_block_adj (g.adj n)) hi j

/-- Every adjacency-invariant predicate is constant on the block. -/
lemma sh_block_const {F : Knot H → Prop} (f : ∀ {k l}, k.Adj l → (F k ↔ F l))
    (hk : k ∈ S.sh_block) (hl : l ∈ S.sh_block) (fk : F k) : F l := by
  cases S with
  | wheel W =>
    change k ∈ W.verts ∪ W.sides at hk
    change l ∈ W.verts ∪ W.sides at hl
    rw [W.sides_eq,union_self,W.verts_eq] at hk hl
    obtain ⟨i,rfl⟩ := hk
    obtain ⟨j,rfl⟩ := hl
    exact ShapeGeometry.step_ind (P := fun n => F (W.vert n)) (fun n => f (W.adj n)) fk j
  | pod P =>
    have ear (b) : F (P.ear b) ↔ F P.root :=
      (f (P.leg_ear b).symm).trans (f (P.leg_root b))
    have e {v} (hv : v ∈ P.verts ∪ P.sides) : F v ↔ F P.root := by
      rw [P.verts_eq,P.sides_eq] at hv
      rcases hv with (rfl|⟨b,rfl⟩)|(rfl|⟨b,rfl⟩)
      · exact Iff.rfl
      · exact ear _
      · exact (f (P.base_adj false)).trans (ear false)
      · exact f (P.leg_root b)
    exact (e hl).mpr ((e hk).mp fk)

variable {S} {T : Shape H}

lemma sh_block_eq (hs : k ∈ S.sh_block) (ht : k ∈ T.sh_block) : S.sh_block = T.sh_block :=
  Set.Subset.antisymm
    (fun _ h => S.sh_block_const (F := (· ∈ T.sh_block)) T.sh_block_adj hs h ht)
    (fun _ h => T.sh_block_const (F := (· ∈ S.sh_block)) S.sh_block_adj ht h hs)

private lemma eq_if_canonical (hs : S.sh_core.Canonical) (ht : T.sh_core.Canonical)
    (e : S.sh_block = T.sh_block) : S = T :=
  sh_core_inj (ShapeCore.sh_canonical_unique hs ht
    (S.sh_core_block.trans (e.trans T.sh_core_block.symm)))

private lemma eq_or_flip (e : S.sh_block = T.sh_block) : S = T ∨ S.sh_flip = T := by
  rcases S.sh_canonical with s|s <;> rcases T.sh_canonical with t|t
  · exact .inl (eq_if_canonical s t e)
  · right
    rw [eq_if_canonical s t (e.trans T.sh_flip_block.symm), sh_flip_flip]
  · exact .inr (eq_if_canonical s t (S.sh_flip_block.trans e))
  · left
    have f := eq_if_canonical s t (S.sh_flip_block.trans (e.trans T.sh_flip_block.symm))
    rw [← S.sh_flip_flip, f, sh_flip_flip]

lemma sh_vertex_unique (hs : k ∈ S.verts) (ht : k ∈ T.verts) : S = T := by
  have e := sh_block_eq (S:=S) (T:=T) (.inl hs) (.inl ht)
  rcases eq_or_flip e with h|rfl
  · exact h
  cases S with
  | wheel => rfl
  | pod P => exact (disjoint_left.mp P.disjoint_partner hs ht).elim

lemma sh_side_unique (hs : k ∈ S.sides) (ht : k ∈ T.sides) : S = T := by
  rw [← sh_flip_verts] at hs ht
  rw [← S.sh_flip_flip, sh_vertex_unique hs ht, sh_flip_flip]

lemma sh_different_vertex (ne : S ≠ T)
    (hs : k ∈ S.verts) (ht : l ∈ T.verts) : k ≠ l := by
  rintro rfl
  exact ne (sh_vertex_unique hs ht)

lemma sh_vertex_eq (hs : k ∈ S.verts) (ht : l ∈ T.verts)
    (e : k.x = l.x) (single : ¬H.Double k.x) : S = T := by
  by_contra ne
  exact single (k.double_of_ne e (sh_different_vertex ne hs ht))

lemma sh_as_shape (C : ShapeCore H) : ∃ S : Shape H, S.sh_block = C.block := by
  obtain ⟨D,d,e⟩ := ShapeCore.sh_canonical_exists C
  have : ∃ S : Shape H, S.sh_core = D := by
    cases D with
    | inl W => exact ⟨wheel ⟨W,d⟩,rfl⟩
    | inr P => exact ⟨pod ⟨P,.inl d⟩,rfl⟩
  obtain ⟨S,rfl⟩ := this
  exact ⟨S,S.sh_core_block.symm.trans e⟩

end Shape

namespace ShapeGeometry

class Tiled (H : Cover) : Prop where
  vertex (k : Knot H) : ∃ S : Shape H, k ∈ S.verts

lemma sh_from_chain [H.Knots]
    (h : ∀ g : H.Chain, ∃ (C : ShapeCore H) (i : ℤ), g i ∈ C.block) : Tiled H := by
  constructor
  intro k
  obtain ⟨g,rfl⟩ : ∃ g : H.Chain, g 0 = k := Walk.exists_zero k
  obtain ⟨C,i,m⟩ := h g
  obtain ⟨S,e⟩ := Shape.sh_as_shape C
  rw [← e] at m
  rcases S.sh_block_chain g m 0 with a|b
  · exact ⟨S,a⟩
  · exact ⟨S.sh_flip,S.sh_flip_verts.symm ▸ b⟩

lemma Tiled.exists_unique_vertex [Tiled H] (k : Knot H) :
    ∃! S : Shape H, k ∈ S.verts := by
  obtain ⟨S,m⟩ := Tiled.vertex k
  exact ⟨S,m,fun _ n => Shape.sh_vertex_unique n m⟩

lemma Tiled.side [Tiled H] (k : Knot H) : ∃! S : Shape H, k ∈ S.sides := by
  obtain ⟨S,m⟩ := Tiled.vertex k
  rw [← S.sh_flip_sides] at m
  exact ⟨_,m,fun _ n => Shape.sh_side_unique n m⟩

variable (H) [H.Good] [H.HasParity] [H.Knots]

lemma finite_knots {B : Set ℂ} (h : IsCompact B) :
    {k : Knot H | k.x ∈ B}.Finite := by
  refine Set.Finite.of_finite_fibers Knot.x ((Crown.finite H h).subset ?_)
    (fun x _ => (Knot.finite_fiber H x).subset inter_subset_right)
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨k.crown,hk⟩

lemma locallyFinite : LocallyFinite (fun S : Shape H => S.K) := by
  choose v hv using fun S : Shape H => S.nonempty_verts
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
    Set.Finite.of_injOn (f:=v) ?_ ?_ (finite_knots H (isCompact_closedBall x 2))⟩
  · rintro S ⟨y,yK,b⟩
    have d := S.sh_diam (S.sh_vertex (hv S)) yK
    exact (dist_triangle (v S).x y x).trans
      (by simpa [one_add_one_eq_two] using (add_le_add d (Metric.mem_closedBall.mp b)))
  · exact fun S _ T _ e => Shape.sh_vertex_unique (e ▸ hv S) (hv T)

end ShapeGeometry
end OAI.Geometry.PlaneColoring.Cover
