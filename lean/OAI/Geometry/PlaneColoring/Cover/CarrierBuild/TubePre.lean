module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.TubeShape
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Ground

/-! First carrier stage: collars, over physical coordinates. -/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Params

abbrev Outer (H : Cover) := {S : Shape H // S.Kept}

variable {H : Cover} {P : Post} (p : Params H) (G : H.Surgery P)
  {S : Shape H} {x : ℂ} {t : P.Token}

/-- Cores of kept shapes. -/
def cores : Set ℂ := {x | ∃ S : Shape H, S.Kept ∧ x ∈ p.core S}

def Side (x : ℂ) (t : P.Token) : Prop :=
  ∃ S : Shape H, S.Kept ∧ ∃ i, x ∈ p.collar S i ∧ t = G.side i

def Fill (x : ℂ) (t : P.Token) : Prop :=
  ∃ S : Shape H, S.Kept ∧ x ∈ p.core S ∧ t = G.fill S

def Pre (x : ℂ) (t : P.Token) : Prop :=
  p.Fill G x t ∨ p.Side G x t ∨ P.Occ t x

lemma pre_some (x : ℂ) : ∃ t, p.Pre G x t := by
  by_cases hg : x ∈ H.ground
  · obtain ⟨t, ht⟩ := G.ground_occ hg
    exact ⟨t,.inr (.inr ht)⟩
  obtain ⟨S,hS,hx⟩ := inside_of_not_ground hg
  rcases p.cover (interior_subset hx) with h | ⟨i,h⟩
  · exact ⟨_,.inl ⟨S,hS,h,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨S,hS,i,h,rfl⟩)⟩

lemma cores_of_fill (h : p.Fill G x t) : x ∈ p.cores :=
  let ⟨S,hS,hx,_⟩ := h; ⟨S,hS,hx⟩

variable [H.Shapes]

lemma closed_cores : IsClosed p.cores :=
  closed_union (Shapes.locallyFinite H)
    (fun S => (isClosed_const).inter (p.compact_core S).isClosed)
    (fun _ _ h => h.2.1)

lemma closed_fill : IsClosed {q : ℂ × P.Token | p.Fill G q.1 q.2} :=
  closed_union ((Shapes.locallyFinite H).preimage_continuous continuous_fst)
    (fun S => isClosed_const.inter (((p.compact_core S).isClosed.preimage continuous_fst).inter
      (isClosed_eq continuous_snd continuous_const)))
    (fun _ _ h => h.2.1.1)

lemma closed_side : IsClosed {q : ℂ × P.Token | p.Side G q.1 q.2} := by
  unfold Side
  refine closed_union ((Shapes.locallyFinite H).preimage_continuous continuous_fst) ?_ ?_
  · intro S
    have : Finite S.sides := S.finite_sides
    exact isClosed_const.inter (closed_union_finite (fun i =>
      ((p.closed_collar S i).preimage continuous_fst).inter
        (isClosed_eq continuous_snd continuous_const)))
  · rintro S _ ⟨_,i,hx,_⟩
    exact hx.1

lemma closed_pre : IsClosed {q : ℂ × P.Token | p.Pre G q.1 q.2} :=
  (p.closed_fill G).union ((p.closed_side G).union (P.isClosed_occ.preimage continuous_swap))

def shapes : ZoneMaps (Outer H) ℂ where
  zone S := interior S.val.K
  move S := (p.maps S.val).glue
  open_zone _ := isOpen_interior
  unique := fun i j _ hi hj =>
    Subtype.ext (shape_unique i.prop j.prop hi (interior_subset hj))
  locallyFinite :=
    ((Shapes.locallyFinite H).comp_injective Subtype.val_injective).subset
      (fun _ => interior_subset)
  outside := fun _ _ => p.glue_outside
  continuous_move S := (p.maps S.val).continuous

/-- First projection, collapsing collars to arcs. -/
def preProj : ℂ → ℂ := p.shapes.glue

lemma continuous_pre : Continuous p.preProj := p.shapes.continuous

lemma ground_eq (hx : x ∈ H.ground) : p.preProj x = x :=
  p.shapes.off (fun S => hx S.val S.prop)

lemma proj_in (hS : S.Kept) (hx : x ∈ S.K) :
    p.preProj x = (p.maps S).glue x :=
  p.shapes.onClosure (i := ⟨S,hS⟩) (by
    change x ∈ closure (interior S.K)
    rwa [S.regular])

lemma pre_close (x) : dist x (p.preProj x) < p.ε := by
  by_cases hg : x ∈ H.ground
  · rw [p.ground_eq hg,dist_self]
    exact p.pos
  · obtain ⟨S,hS,hx⟩ := inside_of_not_ground hg
    rw [p.proj_in hS (interior_subset hx)]
    exact p.glue_close S x

lemma pre_taper {v} (hv : H.Crown v) (x) : dist x (p.preProj x) ≤ dist x v ^ 2 := by
  by_cases hg : x ∈ H.ground
  · rw [p.ground_eq hg,dist_self]
    exact sq_nonneg _
  · obtain ⟨S,hS,hx⟩ := inside_of_not_ground hg
    rw [p.proj_in hS (interior_subset hx)]
    exact p.glue_taper S hv x

lemma proj_shape (hS : S.Kept) (hx : x ∈ S.K) : p.preProj x ∈ S.K := by
  rw [p.proj_in hS hx]
  exact p.glue_mem_K hx

lemma proj_collar (hS : S.Kept) {i} (hx : x ∈ p.collar S i) :
    p.preProj x ∈ i.val.trace := by
  rw [p.proj_in hS hx.1]
  exact p.glue_collar hx

lemma proj_core (hS : S.Kept) : p.preProj '' p.core S = S.K :=
  (image_congr (fun _ hx => p.proj_in hS hx.1)).trans (p.glue_core_image S)

lemma fill_or_occ (h : p.Pre G x t) : p.Fill G x t ∨ P.Occ t (p.preProj x) := by
  rcases h with h | ⟨S,hS,i,hx,rfl⟩ | h
  · exact Or.inl h
  · exact Or.inr (G.side_occ hS i.prop _ (p.proj_collar hS hx))
  · rw [p.ground_eq (G.exterior h).ground]
    exact Or.inr h

lemma pos_pre (h : p.Pre G x t) : P.Pos t (p.preProj x) := by
  rcases p.fill_or_occ G h with ⟨S,hS,hx,rfl⟩ | h
  · exact G.fill_pos hS _ (p.proj_shape hS hx.1)
  · exact P.occ_pos h

lemma pre_boss (W : Wheel H) : p.Pre G x (G.boss W) ↔ x ∈ p.core (.wheel W) := by
  constructor
  · intro h
    rcases p.fill_or_occ G h with ⟨S,hS,hx,e⟩ | h
    · obtain rfl := G.boss_fill W hS e.symm
      exact hx
    · exact (G.center_not_occ (G.boss_center W) h).elim
  · exact fun hx => Or.inl ⟨_,Shape.kept_wheel W,hx,(G.wheel_fill W).symm⟩

lemma interior_pre (hS : S.Kept) (hx : x ∈ interior S.K) :
    ∃ i : S.sides, ∀ t, p.Pre G x t →
      (t = G.fill S ∧ x ∈ p.core S) ∨ t = G.side i := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j, x ∈ p.collar S j → j = i := by
    by_cases h : ∃ i, x ∈ p.collar S i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ hj => p.collar_unique hx hj hi⟩
    · obtain ⟨i⟩ := exists_side S
      exact ⟨i,fun j hj => (h ⟨j,hj⟩).elim⟩
  refine ⟨i,?_⟩
  rintro t (⟨T,hT,h,rfl⟩ | ⟨T,hT,j,h,rfl⟩ | h)
  · obtain rfl := shape_unique hS hT hx h.1
    exact Or.inl ⟨rfl,h⟩
  · obtain rfl := shape_unique hS hT hx h.1
    exact Or.inr (by rw [hi j h])
  · exact ((G.exterior h).ground S hS hx).elim

lemma fresh_pre (hx : x ∉ p.cores) {u}
    (h : p.Pre G x t) (h' : p.Pre G x u) (he : P.color t = P.color u) : t = u :=
  P.occ_unique
    ((p.fill_or_occ G h).resolve_left (fun hf => hx (p.cores_of_fill G hf)))
    ((p.fill_or_occ G h').resolve_left (fun hf => hx (p.cores_of_fill G hf)))
    he

variable [H.Knots]

lemma corners_subset : corners H ⊆ p.cores := by
  intro x hc
  obtain ⟨S,hS,hx⟩ := corner_shape hc
  exact ⟨S,hS,p.core_of_crown hx hc.2⟩

lemma not_cores (hg : x ∈ H.ground) (hn : ¬H.Crown x) : x ∉ p.cores := by
  rintro ⟨S,hS,hx⟩
  exact hn (p.crown_of_core hx (hg S hS))

lemma ground_pre (hg : x ∈ H.ground) (hn : ¬H.Crown x) :
    p.Pre G x t ↔ P.Occ t x :=
  ⟨fun h => by
    have := (p.fill_or_occ G h).resolve_left
      (fun hf => p.not_cores hg hn (p.cores_of_fill G hf))
    rwa [p.ground_eq hg] at this,
   fun h => Or.inr (Or.inr h)⟩

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Params
