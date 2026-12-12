module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Lift
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Cut

/-!
# Extending to closed affine sets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)
open OAI.NumberTheory.Transcendence.Analytic _root_.AlgebraicGeometry.PSpace

variable {S : Type} [Var S] {special : Set S → Prop}
variable {n : ℕ} {j : S → CP (Fin n)}

open Family

private lemma as_open {s : Set S} (h : ZLC s) : ∃ u, ZO u ∧ zcl s ∩ u = s := by
  obtain ⟨u,c,hu,hc,rfl⟩ := h
  exact ⟨u,hu,(subset_inter inter_subset_right (inter_subset_left.trans
    (zcl_minimal inter_subset_right hc))).antisymm (subset_inter subset_zcl inter_subset_left)⟩

namespace AffineCorrespondence

variable (b : AffineCorrespondence special j)

lemma rep {x} (hx : x ∈ b.Q) : Rep (j (b.f x)) (b.T.snd x) := by
  rw [← b.norm hx]; exact (b.chart hx).rep

lemma slice_mem {x} (hx : x ∈ b.Q) {D : Set (CP (Fin n))} :
    b.T.snd x ∈ slice b.i D ↔ j (b.f x) ∈ D := by
  constructor
  · rintro ⟨⟨_,hp,h⟩,-⟩
    exact h.unique (b.rep hx) ▸ hp
  · exact fun h => ⟨⟨_,h,b.rep hx⟩,by rw [← b.norm hx]; exact (b.chart hx).normVec_self⟩

variable {Y Z : Set S}

lemma preimage_slice (hj : Imm j) :
    b.Q ∩ b.T.snd ⁻¹' slice b.i (j '' Y) = b.Q ∩ b.f ⁻¹' Y := by
  ext x
  rw [mem_inter_iff,mem_inter_iff]
  exact and_congr_right fun hx => (b.slice_mem hx).trans (hj.injective.mem_set_image)

def envelope (Y : Set S) :=
  zcl b.Q ∩ b.T.snd ⁻¹' zcl (slice b.i (j '' Y))

lemma envelope_sub : b.envelope Y ⊆ b.T.space 1 (FI.of (Fin n)) :=
  inter_subset_left.trans (zcl_minimal b.sub b.spec.zc_space)

lemma extend (hj : Imm j) (hy : ZLC Y) {W} (h : b.T.Opt (b.Q ∩ b.f ⁻¹' Y) W) :
    b.T.Opt (b.envelope Y) (zcl W) := by
  obtain ⟨u,hu,qu⟩ := as_open b.lc
  obtain ⟨v,hv,ev⟩ := as_open ((hy.image hj).slice b.i)
  have open' := hu.inter (hv.preimage (b.T.morph_snd (r := 1) (J := FI.of (Fin n))))
  apply OptimalFor.extend_closed _ b.T.amp_stable open'
    (zc_zcl.inter (zc_zcl.preimage b.T.morph_snd))
  rw [inter_inter_inter_comm,← preimage_inter,qu,ev,b.preimage_slice hj]
  exact h

lemma slice_f {W} (h : W ⊆ b.Q) :
    slice b.i (j '' (b.f '' W)) = b.T.snd '' W := by
  ext v
  constructor
  · rintro ⟨⟨_, ⟨_,⟨x,hx,rfl⟩,rfl⟩, hv⟩, hi⟩
    exact ⟨x,hx,(b.norm (h hx)).symm.trans (normVec_eq hv hi).2⟩
  · rintro ⟨x,hx,rfl⟩; exact (b.slice_mem (h hx)).mpr ⟨_,⟨_,hx,rfl⟩,rfl⟩

variable [DegreeEstimates]

lemma degree_le (hj : Imm j) (hz : ZI Z)
    {W} (hi : ZI W) (h : W ⊆ b.Q) (e : zcl (b.f '' W) = zcl Z) :
    projDegree (j '' Z) ≤ deg (zcl W) := by
  have he : zcl (j '' Z) = zcl (j '' (b.f '' W)) := by
    rw [← zcl_image_zcl hj.morph, ← e,zcl_image_zcl hj.morph]
  have k : slice b.i (zcl (j '' Z)) = zcl (b.T.snd '' zcl W) := by
    rw [he,slice_zcl,b.slice_f h,zcl_image_zcl b.T.morph_snd]
  have ne : (slice b.i (j '' Z)).Nonempty := by
    by_contra! q
    have m := ((hi.zcl.nonempty.image b.T.snd).mono subset_zcl).ne_empty
    apply m
    rw [← k,slice_zcl,q,zcl_empty]
  rw [← DegreeEstimates.slice_eq (hz.image hj.morph) ne,k]
  exact DegreeEstimates.projection Sum.inr hi.zcl zc_zcl

lemma slice_cut (hj : Imm j) (hy : ZI Y) :
    Cut (zcl (slice b.i (j '' Y))) (projDegree (j '' Y)) := by
  rcases (slice b.i (j '' Y)).eq_empty_or_nonempty with e|ne
  · rw [e,zcl_empty]; exact Cut.empty
  · have h := hy.image hj.morph
    rw [← DegreeEstimates.slice_eq h ne,slice_zcl]
    exact DegreeEstimates.cut (h.slice ne).zcl zc_zcl
