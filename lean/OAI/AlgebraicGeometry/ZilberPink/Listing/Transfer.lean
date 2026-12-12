module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.TileProblems
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Output
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Project

/-!
# Transfer from tiles

Each bridge supplies sound candidates which cover a specified
part of the optima. Even though different exists_legendre spaces
are in play, only finitely many fixed bridges are needed.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open OAI.NumberTheory.Transcendence.Analytic

variable {S : Type} [Var S] [QForm S]
  {special : Set S → Prop} {n : ℕ} {j : S → CP (Fin n)}

variable (b : AffineCorrespondence special j)

def pull (X : Set S) := b.Q ∩ b.f ⁻¹' X

omit [QForm S] in
lemma pull_eq (hj : Imm j) (X : Set S) :
    pull b X = b.Q ∩ b.T.toCP b.i ⁻¹' (j '' X) := by
  ext x
  refine and_congr_right fun hx => ?_
  rw [mem_preimage, mem_preimage, b.toCP hx, hj.injective.mem_set_image]

def push (W : Set (b.T.Room n)) :=
  j ⁻¹' (b.T.toCP b.i '' W)

omit [QForm S] in
lemma push_eq (hj : Imm j) {W : Set (b.T.Room n)} (h : W ⊆ b.Q) :
    push b W = b.f '' W := by
  have : b.T.toCP b.i '' W = j '' (b.f '' W) := by
    rw [← image_comp]
    exact image_congr (fun _ hx => b.toCP (h hx))
  rw [push, this, preimage_image_eq _ hj.injective]

def label (X : Set S) (W : Set (b.T.Room n)) :=
  (zcl (push b W) ∩ X, (b.T.defectZ W).toNat)

def CoversBridge (X : Set S) (l : Finset (Set S × ℕ)) : Prop :=
  ∀ W, b.T.Opt (pull b X) W → label b X W ∈ l

omit [QForm S] in
lemma label_sound (hj : Imm j) {X : Set S} {W} (hi : ZI W)
    (h : W ⊆ pull b X) :
    ZI (label b X W).1 ∧ (label b X W).1 ⊆ X ∧
      defect special (label b X W).1 ≤ (label b X W).2 := by
  have q := h.trans (show pull b X ⊆ b.Q from inter_subset_left)
  rw [label, push_eq b hj q]
  dsimp only
  have i : ZI (b.f '' W) := by
    let := zar S; let := zar (b.T.Room n)
    exact IsIrreducible.image hi _ (b.cont.mono q)
  have e := zcl_rel (show b.f '' W ⊆ X from image_subset_iff.mpr (h.trans inter_subset_right))
  refine ⟨i.of_zcl_eq e, inter_subset_right, ?_⟩
  rw [← defect_zcl, e, defect_zcl]
  have := b.le hi q
  omega

section
variable [Code S]
variable (hj : Imm j) (q : QMorph j)
include hj q

lemma can_bridge (hd : Defined b.Q) (h : PeriodEstimates b.T) :
    Can (INPUT X, ALL _ : ZLC X,
      FIND l, Sound special X l ∧ CoversBridge b X l) := by
  obtain ⟨_, _⟩ := exists_easy b.T.I
  have : Eff (pull b) := by
    have := eff_image q
    have := eff_preimage (b.T.qmorph_toCP b.i)
    have : Eff b.Q := coded_iff.mp ⟨b.lc.zk,hd⟩
    eff_intro X
    rw [pull_eq b hj]
    eff
  have : Eff (push b) := by
    have := eff_preimage q
    have := eff_image (b.T.qmorph_toCP b.i)
    unfold push; eff
  eff_intro X lc
  have k : ZLC (pull b X) := by
    rw [pull_eq b hj]
    exact b.lc.inter ((lc.image hj).preimage (b.T.qmorph_toCP _).morph)
  have sub := (show pull b X ⊆ b.Q from inter_subset_left).trans b.sub
  eff_obtain l hl := (h.candidates _) (pull b X) k sub
  · eff
  eff_use (l.filter (fun W => ZI W ∧ W ⊆ pull b X)).image (label b X)
  · eff_apply can_finset_image_on
    · eff
    · eff
    · eff_intro W hw
      have a := (Finset.mem_filter.mp hw).2
      eff_have := (h.defectZ b.spec) W a.1 (a.2.trans sub)
      · eff
      unfold label; eff
  · constructor
    · intro p hp
      obtain ⟨W,hW,rfl⟩ := Finset.mem_image.mp hp
      have a := (Finset.mem_filter.mp hW).2
      exact label_sound b hj a.1 a.2
    · exact fun W opt => Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hl _ opt,opt.irr,opt.subset⟩)

lemma can_bridges (L : Finset (AffineCorrespondence special j))
    (h : ∀ b ∈ L, Defined b.Q ∧ PeriodEstimates b.T) :
    Can (INPUT X, ALL _ : ZLC X,
      FIND l, Sound special X l ∧ ∀ b ∈ L, CoversBridge b X l) := by
  induction L using Finset.induction_on with
  | empty =>
    eff_intro X _
    eff_use ∅
    · eff
    · simp [Sound]
  | @insert b L _ ih =>
    have hb := h b (Finset.mem_insert_self ..)
    specialize ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    eff_intro X lc
    eff_obtain l hl := (can_bridge b hj q hb.1 hb.2) X lc
    · eff
    eff_obtain m hm := ih X lc
    · eff
    eff_use l ∪ m
    · eff
    · refine ⟨fun p hp => (Finset.mem_union.mp hp).elim (hl.1 p) (hm.1 p), ?_⟩
      intro c hc W opt
      rw [Finset.mem_union]
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact .inl (hl.2 _ opt)
      · exact .inr (hm.2 c hc _ opt)

end

theorem algorithm (hj : Imm j) (q : QMorph j) (hs : SpecialSpec special)
    (hd : ∀ W, special W → Defined W)
    {P : Tile → Prop} (solve : ∀ T : Tile, T.Spec → P T → PeriodEstimates T)
    (h : AffineTransfer special j (fun b => P b.T ∧ Defined b.Q)) :
    Algorithm special j := by
  obtain ⟨L,hL,h⟩ := h
  obtain ⟨c⟩ := hasCode hj q
  apply output hs hd q
  apply can_exact_of_cover
  have a := can_bridges hj q L (fun b hb => ⟨(hL b hb).2, solve _ b.spec (hL b hb).1⟩)
  eff_intro X lc
  eff_obtain l hl := a X lc
  · eff
  eff_use l
  · eff
  · refine ⟨hl.1, fun Z opt => ?_⟩
    obtain ⟨b,hb,W,o,u,d⟩ := h X Z lc opt
    have k := hl.2 b hb W o
    rwa [label, push_eq b hj (o.subset.trans inter_subset_left), u, d, Int.toNat_natCast] at k

end OAI.AlgebraicGeometry.ZilberPink.Listing
