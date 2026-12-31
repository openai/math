module

public import OAI.NumberTheory.Langlands.AG.Wing.Body
public import OAI.NumberTheory.Langlands.AG.Wing.Slit
import OAI.NumberTheory.Langlands.AG.Wing.Stem.Open
import OAI.NumberTheory.Langlands.AG.Wing.Extended
import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.RoseProjective
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-! # Clean geometry: the two bodies -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X D : Space k} {d : ℕ}

/-- A pair of open charts comparing the section with the tautological one on a
line, through a common open containing the designated zero locus. -/
def Nib {M : QC X} (s : M.Sec) (i : D ⟶ X) (n : ℕ) : Prop :=
  ∃ (B : Space k) (_ : Body B n) (L : Line B) (W : Space k)
    (j : W ⟶ X) (g : W ⟶ L.sheaf.total),
    OpenImm j ∧ OpenImm g ∧ (∃ r, r ≫ j = i) ∧
    ∃ e : ((pull j).obj M) ≅ (pull (g ≫ L.sheaf.totalProj)).obj L.sheaf,
      Sec.map e.hom (s.pull j) = L.sheaf.taut.pull g

variable {ι : Type}

namespace Stem

open Langlands

variable (u : Stem X ι)

/-- Away from the exceptional locus. -/
lemma chart_s :
    ∃ (U V : Space k) (i : U ⟶ u.S) (j : V ⟶ X) (p : U ⟶ V),
      IsPullback i p u.s j ∧ OpenImm i ∧ OpenImm j ∧ IsIso p ∧
      Set.range (ptMap j) = (Set.range (ptMap u.c))ᶜ ∧
      Set.range (ptMap i) = (Set.range (ptMap u.ds))ᶜ := by
  let j := (X.onSet u.ideal.good).ι
  have hj : OpenImm j := openImm_onSet u.ideal.isOpen_good
  have h := u.base_pb j
  have ej : Set.range (ptMap j) = u.ideal.good := range_ptMap_onSet _
  have ej' : Set.range (ptMap j) = (Set.range (ptMap u.c))ᶜ := by
    rw [ej, c, u.ideal.defines_zeros.pt_range]; rfl
  refine ⟨_, _, _, _, _, h, hj.base h.flip, hj, u.base_iso j ej.le, ej', ?_⟩
  rw [h.range_ptMap, ej', u.ds_isPullback.range_ptMap]
  rfl

lemma closed_c : ClosedImm u.c := u.ideal.closedImm_zeros

variable [AmpleAPI] [Grass.API]

lemma projective [Finite ι] : ProjMap u.s :=
  Rose.projMap _ (free_hasRank _ _).isBundle.isFinite

variable {u} (h : u.Clean d)

namespace Clean
include h

omit [Grass.API] in
lemma body_X : Body X d := h.plain.body

omit [Grass.API] in
lemma body_C : Body u.C (d - Nat.card ι) := h.plainC.body

omit [AmpleAPI] [Grass.API] in
lemma lower : 1 ≤ Nat.card ι := by
  have := h.finite
  have := h.nonempty
  exact Nat.card_pos

omit [AmpleAPI] [Grass.API] in
lemma pos : 0 < d := lt_of_lt_of_le h.lower h.le

private lemma body_joint {B : Space k} (hb : Body B (d - Nat.card ι)) :
    Body (ProjSpace B ι) (d - 1) := by
  have := h.lower
  have := h.le
  rw [show d - 1 = (d - Nat.card ι) + (Nat.card ι - 1) by omega]
  have := h.finite
  exact hb.proj _

lemma body_D : Body u.D (d - 1) := h.body_joint h.body_C

lemma body_Q : Body u.Q d := by
  have := h.finite
  have H := h.body_C.proj (Option ι)
  let := Fintype.ofFinite ι
  rw [show Nat.card (Option ι) = Nat.card ι + 1 by simp [Nat.card_eq_fintype_card], Nat.add_sub_cancel, Nat.sub_add_cancel h.le] at H
  exact H

lemma nib_s : Nib u.stamp.sec u.ds (d-1) := by
  obtain ⟨W, B, j, g, hb, hj, hg, hh⟩ := h.chartS
  exact ⟨_, h.body_joint hb.body, (ProjSpace.O1 _ _).dual,
    W, j, g, hj, hg, hh⟩

lemma body_S [ProjB.CellAPI] : Body u.S d := by
  have := h.finite
  have := h.body_X.qp
  apply Body.cover u.projective.quasiProjMap.qp_of_target
  intro x
  by_cases hx : x ∈ Set.range (ptMap u.ds)
  · obtain ⟨_, hb, L, _, i, g, hi, hg, ⟨r, e⟩, _⟩ := h.nib_s
    have w := (hb.total L.isLine).shrink hg
    rw [Nat.sub_add_cancel h.pos] at w
    rw [← e, ptMap_comp'] at hx
    exact ⟨_, i, hi, Set.range_comp_subset_range _ _ hx, w⟩
  · obtain ⟨_, _, i, j, p, _, hi, hj, hp, _, ei⟩ := u.chart_s
    exact ⟨_, i, hi, ei.ge hx, (h.body_X.shrink hj).shrink (.of_isIso p)⟩

open Coords in
lemma nib_q : Nib (ProjSpace.coord u.C none) u.dq (d-1) := by
  obtain ⟨e, he⟩ := cone_same u.C ι
  exact ⟨u.D, h.body_D, ProjSpace.O1 u.C ι,
    _, cone _ _, 𝟙 _, cone_open _ _, OpenImm.of_isIso (𝟙 (H u.C ι).total), u.cone_joint, e, he none⟩

omit [AmpleAPI] [Grass.API] in
lemma chart_q : ∃ (U : Space k) (i : U ⟶ u.Q), OpenImm i ∧
    Set.range (ptMap i) = (Set.range (ptMap u.dq))ᶜ ∧ PreirreducibleSpace U.Pt := by
  have := h.finite
  refine ⟨_, _, ProjSpace.openImm_chart u.C (none : Option ι), ?_, (h.plainC.aff _).preirr⟩
  rw [ProjSpace.range_ptMap_chart, ← u.cuts_q.range, Sec.zeroSet_eq, compl_compl]

omit [AmpleAPI] in
lemma joint_of_bubble (hne : Nonempty u.Q.Pt) : Nonempty u.D.Pt := by
  have := h.finite
  obtain ⟨x⟩ := hne
  obtain ⟨y, _⟩ := Grass.surjective_π (free_hasRank u.C ι) h.lower (ptMap u.q x)
  exact ⟨y⟩

end Clean
end Stem
end OAI.NumberTheory.Langlands.AG.Wing
