module

public import OAI.Topology.DisjointGluing
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Topology
public import OAI.Geometry.PlaneColoring.Tube.CarrierStrip
public import OAI.Geometry.PlaneColoring.Cover.WheelsAndPods
public import OAI.Geometry.PlaneColoring.Cover.KnotRules

/-! Tapered collars on a single shape. -/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology Metric
open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

/-- A small tolerance and reminder that crowns form a closed set. -/
structure Params (H : Cover) where
  ε : ℝ
  pos : 0 < ε
  crowns : IsClosed {x | H.Crown x}

namespace Params
variable {H : Cover} (p : Params H) {x y : ℂ}

def zone (S : Shape H) (i : S.sides) : Set ℂ :=
  interior {x | x ∈ S.K ↔ x ∈ closedSide i.val.x (S.inside i.val)} ∩
    {x | 1/2 < dist x i.val.x} ∩
    {x | H.Crown x}ᶜ ∩
    ⋂ j : {j : S.sides // j ≠ i},
      {x | infDist x i.val.trace < infDist x j.val.val.trace}

def strip (S : Shape H) (i : S.sides) : Tube.Strip p.ε where
  c := i.val.x
  sign := if S.inside i.val then -1 else 1
  sign_eq := by split <;> simp
  zone := zone S i
  open_zone := by
    have : Finite S.sides := S.finite_sides
    exact ((isOpen_interior.inter (isOpen_lt continuous_const
      (continuous_id.dist continuous_const))).inter p.crowns.isOpen_compl).inter
        (isOpen_iInter_of_finite (fun _ =>
          isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)))
  half_lt := fun _ hx => hx.1.1.2
  pos := p.pos

variable {S : Shape H} {i j : S.sides}

lemma zone_lt (hx : x ∈ zone S i) (hne : j ≠ i) :
    infDist x i.val.trace < infDist x j.val.trace :=
  mem_iInter.mp hx.2 ⟨j,hne⟩

lemma zone_unique (hx : x ∈ zone S i) (hy : x ∈ zone S j) : i = j := by
  by_contra h
  exact (zone_lt hx (Ne.symm h)).not_gt (zone_lt hy h)

lemma zone_nonCrown (hx : x ∈ zone S i) : ¬H.Crown x := hx.1.2

lemma zone_trace (hx : x ∈ zone S i) (hy : x ∈ j.val.trace) : j = i := by
  by_contra h
  have := zone_lt hx h
  rw [infDist_zero_of_mem hy] at this
  exact this.not_ge infDist_nonneg

lemma mem_zone [H.Knots] [H.Shapes] (hx : x ∈ i.val.body) : x ∈ zone S i := by
  obtain ⟨hu,he⟩ := Shapes.side_open S i.prop x hx
  have htr := i.val.arc.body_subset _ hx
  refine ⟨⟨⟨?_,?_⟩, i.val.body_not_crown hx⟩, ?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (he.mono fun _ => iff_of_eq)
  · change 1/2 < dist x _
    rw [dist_comm,i.val.arc.dist_mem htr]
    norm_num
  · apply mem_iInter.mpr
    rintro ⟨j,hj⟩
    change infDist x _ < infDist x j.val.trace
    rw [infDist_zero_of_mem htr]
    exact ((j.val.arc.isCompact_trace _).isClosed.notMem_iff_infDist_pos
      (j.val.arc.isConnected_trace _).nonempty).mp
      (fun hm => hj (Subtype.ext (hu _ j.prop hm)))

lemma d_side :
    0 ≤ (p.strip S i).d x ↔ x ∈ closedSide i.val.x (S.inside i.val) := by
  simp only [Tube.Strip.d,strip,closedSide]
  split
  · rw [neg_one_mul,neg_nonneg,sub_nonpos]; rfl
  · rw [one_mul,sub_nonneg]; rfl

lemma zone_d (hx : x ∈ zone S i) :
    x ∈ S.K ↔ 0 ≤ (p.strip S i).d x := by
  rw [p.d_side]
  have := interior_subset hx.1.1.1
  exact this

lemma d_K (hx : x ∈ S.K) (i : S.sides) : 0 ≤ (p.strip S i).d x :=
  p.d_side.mpr (S.side_constraint i.prop hx)

lemma trace_iff (hx : x ∈ S.K) : x ∈ i.val.trace ↔ (p.strip S i).d x = 0 := by
  rw [Tube.Strip.d_zero_iff]
  exact ⟨fun h => (dist_comm ..).trans (i.val.arc.dist_mem h),S.tight i.prop hx⟩

def maps (S : Shape H) : ZoneMaps S.sides ℂ where
  zone := zone S
  move i := (p.strip S i).move
  open_zone i := (p.strip S i).open_zone
  unique := fun _ _ _ => zone_unique
  locallyFinite := by
    have : Finite S.sides := S.finite_sides
    exact locallyFinite_of_finite _
  outside := fun i _ => (p.strip S i).outside
  continuous_move i := (p.strip S i).continuous

lemma glue_mem_zone :
    (p.maps S).glue x ∈ zone S i ↔ x ∈ zone S i :=
  (p.maps S).mem_iff (fun i _ => (p.strip S i).inside)

lemma glue_eq (hx : x ∈ zone S i) : (p.maps S).glue x = (p.strip S i).move x :=
  (p.maps S).onZone hx

lemma glue_outside (hx : x ∉ interior S.K) : (p.maps S).glue x = x := by
  by_cases hz : ∃ i, x ∈ zone S i
  · obtain ⟨i,hi⟩ := hz
    rw [p.glue_eq hi]
    apply (p.strip S i).fixed
    by_cases hk : x ∈ S.K
    · obtain ⟨k,hk',htr⟩ := S.front_iff.mp (S.closed.frontier_eq ▸ (show x ∈ S.K \ interior S.K from ⟨hk,hx⟩))
      have h := zone_trace (j := ⟨k,hk'⟩) hi htr
      subst i
      exact ((p.trace_iff hk).mp htr).le
    · exact le_of_not_ge (fun h => hk ((p.zone_d hi).mpr h))
  · exact (p.maps S).off (not_exists.mp hz)

lemma glue_mem_K (hx : x ∈ S.K) : (p.maps S).glue x ∈ S.K := by
  by_cases hz : ∃ i, x ∈ zone S i
  · obtain ⟨i,hi⟩ := hz
    rw [p.zone_d (p.glue_mem_zone.mpr hi),p.glue_eq hi]
    exact (p.strip S i).d_move_nonneg (p.d_K hx i)
  · rwa [(p.maps S).off (not_exists.mp hz)]

lemma glue_close (S : Shape H) (x) : dist x ((p.maps S).glue x) < p.ε := by
  by_cases hz : ∃ i, x ∈ zone S i
  · obtain ⟨i,hi⟩ := hz
    rw [p.glue_eq hi]
    exact (p.strip S i).close x
  · rw [(p.maps S).off (not_exists.mp hz),dist_self]
    exact p.pos

lemma glue_taper (S : Shape H) (hy : H.Crown y) (x) :
    dist x ((p.maps S).glue x) ≤ dist x y ^ 2 := by
  by_cases hz : ∃ i, x ∈ zone S i
  · obtain ⟨i,hi⟩ := hz
    rw [p.glue_eq hi]
    exact (p.strip S i).taper (fun h => zone_nonCrown h hy) x
  · rw [(p.maps S).off (not_exists.mp hz),dist_self]
    exact sq_nonneg _

def core (S : Shape H) : Set ℂ :=
  S.K ∩ {x | ∀ i : S.sides, (p.strip S i).w x ≤ (p.strip S i).d x}

def collar (S : Shape H) (i : S.sides) : Set ℂ :=
  S.K ∩ {x | (p.strip S i).d x ≤ (p.strip S i).w x}

lemma compact_core (S : Shape H) : IsCompact (p.core S) := by
  apply S.compact.inter_right
  rw [ofPred_forall]
  exact isClosed_iInter (fun i =>
    isClosed_le (p.strip S i).continuous_w (p.strip S i).continuous_d)

lemma closed_collar (S : Shape H) (i : S.sides) : IsClosed (p.collar S i) :=
  S.closed.inter (isClosed_le (p.strip S i).continuous_d (p.strip S i).continuous_w)

lemma cover (hx : x ∈ S.K) : x ∈ p.core S ∨ ∃ i, x ∈ p.collar S i := by
  by_cases h : ∀ i : S.sides, (p.strip S i).w x ≤ (p.strip S i).d x
  · exact Or.inl ⟨hx,h⟩
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact Or.inr ⟨i,hx,le_of_not_ge hi⟩

lemma core_no_zone (hx : x ∈ S.K) (hz : ∀ i, x ∉ zone S i) : x ∈ p.core S :=
  ⟨hx, fun i => ((p.strip S i).w_zero (hz i)).le.trans (p.d_K hx i)⟩

lemma core_of_crown (hx : x ∈ S.K) (hc : H.Crown x) : x ∈ p.core S :=
  p.core_no_zone hx fun _ h => zone_nonCrown h hc

lemma crown_of_core [H.Knots] [H.Shapes] (hx : x ∈ p.core S) (hn : x ∉ interior S.K) :
    H.Crown x := by
  have hf : x ∈ frontier S.K := by rw [S.closed.frontier_eq]; exact ⟨hx.1,hn⟩
  obtain ⟨k,hk,htr⟩ := S.front_iff.mp hf
  rcases k.arc.body_or_tip htr with h | ⟨b,rfl⟩
  · let i : S.sides := ⟨k,hk⟩
    have hz : x ∈ zone S i := mem_zone h
    have := hx.2 i
    rw [(p.trace_iff (i := i) hx.1).mp htr] at this
    exact ((p.strip S i).w_pos hz).not_ge this |>.elim
  · exact k.tips b

lemma collar_no_zone (hx : x ∈ p.collar S i) (hz : x ∉ zone S i) : x ∈ i.val.trace := by
  apply (p.trace_iff hx.1).mpr
  exact (hx.2.trans ((p.strip S i).w_zero hz).le).antisymm (p.d_K hx.1 i)

lemma collar_zone (hx : x ∈ p.collar S i) (hi : x ∈ interior S.K) : x ∈ zone S i := by
  by_contra hz
  have hf := S.side_front i.prop (p.collar_no_zone hx hz)
  rw [S.closed.frontier_eq] at hf
  exact hf.2 hi

lemma collar_unique (hi : x ∈ interior S.K) (hx : x ∈ p.collar S i)
    (hy : x ∈ p.collar S j) : i = j :=
  zone_unique (p.collar_zone hx hi) (p.collar_zone hy hi)

lemma glue_collar (hx : x ∈ p.collar S i) : (p.maps S).glue x ∈ i.val.trace := by
  by_cases hz : x ∈ zone S i
  · rw [p.trace_iff (p.glue_mem_K hx.1),p.glue_eq hz]
    exact (p.strip S i).d_move_collar (p.d_K hx.1 i) hx.2
  · have htr := p.collar_no_zone hx hz
    have hf := S.side_front i.prop htr
    rw [S.closed.frontier_eq] at hf
    rwa [p.glue_outside hf.2]

lemma glue_inj (S : Shape H) : InjOn (p.maps S).glue (p.core S) := by
  intro x hx y hy e
  have hz (i : S.sides) : x ∈ zone S i ↔ y ∈ zone S i := by
    rw [← p.glue_mem_zone,e,p.glue_mem_zone]
  by_cases h : ∃ i, x ∈ zone S i
  · obtain ⟨i, hi⟩ := h
    rw [p.glue_eq hi,p.glue_eq ((hz i).mp hi)] at e
    exact (p.strip S i).inj (hx.2 i) (hy.2 i) hi e
  · have hx' := not_exists.mp h
    rwa [(p.maps S).off hx', (p.maps S).off (fun i => mt (hz i).mpr (hx' i))] at e

lemma glue_core_image (S : Shape H) : (p.maps S).glue '' p.core S = S.K := by
  apply Subset.antisymm (image_subset_iff.mpr (fun _ hx => p.glue_mem_K hx.1))
  intro y hy
  by_cases h : ∃ i, y ∈ zone S i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨x,hx,hw,e⟩ := (p.strip S i).onto (p.d_K hy i) hi
    have hk := (p.zone_d hx).mpr (((p.strip S i).w_nonneg x).trans hw)
    refine ⟨x,⟨hk,fun j => ?_⟩, (p.glue_eq hx).trans e⟩
    rcases eq_or_ne i j with rfl|hne
    · exact hw
    · rw [(p.strip S j).w_zero (fun hz => hne (zone_unique hx hz))]
      exact p.d_K hk j
  · exact ⟨y,p.core_no_zone hy (not_exists.mp h),(p.maps S).off (not_exists.mp h)⟩

lemma connected_core (S : Shape H) : IsConnected (p.core S) := by
  refine connected_of_image
    (proper_of_close (p.maps S).continuous (p.glue_close S)).isClosedMap
    (p.compact_core S).isClosed ?_ ?_
  · rw [p.glue_core_image, ← S.regular]
    exact S.connected_interior.closure
  · intro y _
    apply Subsingleton.isPreconnected
    rintro a ⟨ha,(ea : _ = y)⟩ b ⟨hb,(eb : _ = y)⟩
    exact p.glue_inj S ha hb (ea.trans eb.symm)

end Params
end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
