module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Face
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Positive

/-!
# Linear algebra of faces

Faces have independent members: rank of the cost equals the number of
members. We work with `RowLE` for row-space inclusion. The cost has the
same rows as the family of all members; adjoining a new member requires
a vector outside that space.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open QMat
variable {D D' : WallDom} {F G : Face} {p q : Wall ℤ}

namespace Wall

theorem wt_rowLE (p : Wall ℤ) : p.wt.mat.RowLE p.v :=
  (mul_rowLE _ _).smul _

theorem rowSpace_wt (ht : p.t ≠ 0) : p.wt.mat.rowSpace = p.v.rowSpace :=
  (rowSpace_smul ht _).trans (rowSpace_gram _)

theorem rank_wt_le (p : Wall ℤ) : p.wt.mat.rank ≤ 1 :=
  p.wt_rowLE.rank_le.trans (rank_row_le_one _)

theorem rank_wt (ht : p.t ≠ 0) (hv : p.v ≠ 0) : p.wt.mat.rank = 1 :=
  (rank_eq_of_rowSpace_eq (rowSpace_wt ht)).trans (rank_row hv)

end Wall

theorem Face.rank_cost_le (F : Face) : F.cost.mat.rank ≤ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    rw [cost_insert hp, HMat.mat_add, Finset.card_insert_of_notMem hp, add_comm _ 1]
    exact (rank_add_le ..).trans (add_le_add p.rank_wt_le ih)

namespace WallDom

@[simp] theorem isFace_empty (D : WallDom) : D.IsFace ∅ :=
  ⟨by simp, by simp, by simp⟩

theorem Step.singleton (h : D.Step p) (ht : 0 < p.t) (hv : p.v ≠ 0) :
    D.IsFace {p} where
  step := by simpa using h
  pos := by simpa using ht
  rank := by simpa using p.rank_wt ht.ne' hv

namespace IsFace

theorem mono (h : D.IsFace F) (le : D ≤ D') : D'.IsFace F where
  step _ hp := ⟨le.ray (h.step hp).ray, le.scalar (h.step hp).scalar, (h.step hp).nonneg⟩
  pos := h.pos
  rank := h.rank

theorem of_steps (h : D.IsFace F)
    (hp : ∀ ⦃p : Wall ℤ⦄, p ∈ F → D'.Step p) :
    D'.IsFace F :=
  ⟨hp, h.pos, h.rank⟩

theorem subset (h : D.IsFace G) (le : F ⊆ G) : D.IsFace F where
  step _ hp := h.step (le hp)
  pos _ hp := h.pos (le hp)
  rank := by
    classical
    have hd : Disjoint (G \ F) F := Finset.sdiff_disjoint
    have e : G \ F ∪ F = G := Finset.sdiff_union_of_subset le
    have r := h.rank
    rw [← e, Face.cost_union hd, HMat.mat_add, Finset.card_union_of_disjoint hd] at r
    have l := rank_add_le (Face.cost (G \ F)).mat F.cost.mat
    rw [r] at l
    exact F.rank_cost_le.antisymm (by have := Face.rank_cost_le (G \ F); omega)

theorem erase [DecidableEq (Wall ℤ)] (h : D.IsFace F) (p : Wall ℤ) :
    D.IsFace (F.erase p) := h.subset (Finset.erase_subset ..)

theorem of_insert [DecidableEq (Wall ℤ)] (h : D.IsFace (insert p F)) :
    D.IsFace F := h.subset (Finset.subset_insert ..)

theorem cost_nonneg (h : D.IsFace F) : 0 ≤ F.cost :=
  Finset.sum_nonneg fun p hp => smul_nonneg (h.pos hp).le p.v.sq_nonneg

theorem cost_mono (h : D.IsFace G) (le : F ⊆ G) : F.cost ≤ G.cost :=
  Finset.sum_le_sum_of_subset_of_nonneg le (fun p hp _ => smul_nonneg (h.pos hp).le p.v.sq_nonneg)

theorem wt_le (h : D.IsFace F) (hp : p ∈ F) : p.wt ≤ F.cost := by
  rw [← Face.cost_singleton]
  exact h.cost_mono (Finset.singleton_subset_iff.mpr hp)

theorem v_ne (h : D.IsFace F) (hp : p ∈ F) : p.v ≠ 0 := by
  intro e
  have := (h.subset (Finset.singleton_subset_iff.mpr hp)).rank
  simp [Wall.wt, e] at this

theorem rowSpace_cost (h : D.IsFace F) :
    F.cost.mat.rowSpace = F.sup fun p => p.v.rowSpace := by
  unfold Face.cost
  rw [HMat.rowSpace_sum (f := Wall.wt) (fun p hp => smul_nonneg (h.pos hp).le p.v.sq_nonneg)]
  rw [← Finset.sup_eq_iSup]
  apply Finset.sup_congr rfl
  exact fun p hp => p.rowSpace_wt (h.pos hp).ne'

theorem rowLE (h : D.IsFace F) (hp : p ∈ F) : p.v.RowLE F.cost.mat := by
  rw [rowLE_iff_space_le, h.rowSpace_cost]
  exact Finset.le_sup (f := fun p : Wall ℤ => p.v.rowSpace) hp

theorem rowLE_iff {ι : Type} (h : D.IsFace F) {Z : QMat ι ℕ} :
    F.cost.mat.RowLE Z ↔ ∀ ⦃p : Wall ℤ⦄, p ∈ F → p.v.RowLE Z := by
  simp only [rowLE_iff_space_le, h.rowSpace_cost, Finset.sup_le_iff]

theorem refines_rowLE (h : D.IsFace F) (g : D'.IsFace G) (le : G.Refines F) :
    F.cost.mat.RowLE G.cost.mat := by
  rw [h.rowLE_iff]
  intro p hp
  obtain ⟨q, hq, e⟩ := le hp
  rw [← e.1]
  exact g.rowLE hq

theorem refines_card (h : D.IsFace F) (g : D'.IsFace G) (le : G.Refines F) :
    F.card ≤ G.card := by
  rw [← h.rank, ← g.rank]
  exact (h.refines_rowLE g le).rank_le

theorem subset_rowLE (h : D.IsFace G) (le : F ⊆ G) :
    F.cost.mat.RowLE G.cost.mat :=
  (h.subset le).refines_rowLE h (.of_subset le)

theorem disjoint (h : D.IsFace F) (g : D'.IsFace G)
    (hd : Disjoint F.cost.mat.rowSpace G.cost.mat.rowSpace) :
    Disjoint F G :=
  Finset.disjoint_left.mpr fun _ hp hq =>
    h.v_ne hp (disjoint_rowSpace_iff.mp hd _ (h.rowLE hp) (g.rowLE hq))

theorem notMem (h : D.IsFace F) (hv : ¬p.v.RowLE F.cost.mat) : p ∉ F :=
  fun hp => hv (h.rowLE hp)

section
variable [DecidableEq (Wall ℤ)]

theorem union (h : D.IsFace F) (g : D.IsFace G)
    (hd : Disjoint F.cost.mat.rowSpace G.cost.mat.rowSpace) :
    D.IsFace (F ∪ G) where
  step _ hp := (Finset.mem_union.mp hp).elim (h.step ·) (g.step ·)
  pos _ hp := (Finset.mem_union.mp hp).elim (h.pos ·) (g.pos ·)
  rank := by
    have dis := h.disjoint g hd
    rw [Face.cost_union dis, Finset.card_union_of_disjoint dis,
      HMat.rank_add_eq.mpr hd, h.rank, g.rank]

theorem disjoint_of_union (h : D.IsFace (F ∪ G)) (dis : Disjoint F G) :
    Disjoint F.cost.mat.rowSpace G.cost.mat.rowSpace := by
  have hF := h.subset Finset.subset_union_left
  have hG := h.subset Finset.subset_union_right
  rw [← HMat.rank_add_eq, ← Face.cost_union dis,
    h.rank, Finset.card_union_of_disjoint dis, hF.rank, hG.rank]

theorem not_rowLE_of_insert (h : D.IsFace (insert p F)) (hp : p ∉ F) :
    ¬p.v.RowLE F.cost.mat := by
  have mem := Finset.mem_insert_self p F
  intro v
  refine h.v_ne mem (disjoint_rowSpace_row.mp ?_ v)
  rw [← p.rowSpace_wt (h.pos mem).ne', ← Face.cost_singleton]
  have h' : D.IsFace ({p} ∪ F) := by simpa
  exact h'.disjoint_of_union (by simpa)

theorem not_rowLE_erase (h : D.IsFace F) (hp : p ∈ F) :
    ¬p.v.RowLE (Face.cost (F.erase p)).mat := by
  have h' : D.IsFace (insert p (F.erase p)) := by rw [Finset.insert_erase hp]; exact h
  exact h'.not_rowLE_of_insert (Finset.notMem_erase _ _)

theorem rowSpace_insert (h : D.IsFace (insert p F)) :
    (Face.cost (insert p F)).mat.rowSpace = p.v.rowSpace ⊔ F.cost.mat.rowSpace := by
  rw [h.rowSpace_cost, h.of_insert.rowSpace_cost, Finset.sup_insert]

theorem addWall (h : D.IsFace F) (hp : D.Step p) (ht : 0 < p.t)
    (hv : ¬p.v.RowLE F.cost.mat) : D.IsFace (insert p F) := by
  rw [← Finset.singleton_union]
  have nz : p.v ≠ 0 := fun e => hv (by simp [e])
  apply (hp.singleton ht nz).union h
  rw [Face.cost_singleton, p.rowSpace_wt ht.ne']
  exact disjoint_rowSpace_row.mpr (fun e => (hv e).elim)

end

theorem eq_of_rowLE (h : D.IsFace F) (hp : p ∈ F) (hq : q ∈ F)
    (le : p.v.RowLE q.v) : p = q := by
  classical
  by_contra ne
  exact h.not_rowLE_erase hp (le.trans ((h.erase p).rowLE
    (Finset.mem_erase.mpr ⟨Ne.symm ne, hq⟩)))

theorem eq_of_v_eq (h : D.IsFace F) (hp : p ∈ F) (hq : q ∈ F) (e : p.v = q.v) :
    p = q :=
  h.eq_of_rowLE hp hq (by rw [e])

end IsFace

variable [DecidableEq (Wall ℤ)]

theorem IsFace.replace (h : D.IsFace (insert p F)) (hp : p ∉ F)
    (hq : D.Step q) (ht : 0 < q.t) (e : q.v = p.v) :
    q ∉ F ∧ D.IsFace (insert q F) := by
  have hv : ¬q.v.RowLE F.cost.mat := by rw [e]; exact h.not_rowLE_of_insert hp
  exact ⟨h.of_insert.notMem hv, h.of_insert.addWall hq ht hv⟩

/-- Forward propagation to all refinements by adding and shrinking.
One can include “`H.Refines F`” in the predicate if needed. -/
theorem IsFace.refines_induction (h : D.IsFace F) (g : D.IsFace G)
    (le : G.Refines F) {P : Face → Prop}
    (base : P F)
    (add : ∀ {H p}, p ∉ H → D.IsFace (insert p H) → G.Refines (insert p H) →
      P H → P (insert p H))
    (shrink : ∀ {H p q}, p ∉ H → q ∉ H → D.IsFace (insert p H) →
      D.IsFace (insert q H) → q.Thinner p → G.Refines (insert q H) →
      P (insert p H) → P (insert q H)) : P G := by
  induction hm : (G \ F).card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    have dec {H : Face} (lt : G \ H ⊂ G \ F) (hH : D.IsFace H)
        (le' : G.Refines H) (a : P H) : P G :=
      ih _ ((Finset.card_lt_card lt).trans_eq hm) hH le' a rfl
    by_cases sub : F ⊆ G
    · by_cases sup : G ⊆ F
      · rwa [Finset.Subset.antisymm sup sub]
      obtain ⟨p, hp, ne⟩ := Finset.not_subset.mp sup
      have sub' := Finset.insert_subset hp sub
      have ref := Face.Refines.of_subset sub'
      have valid := g.subset sub'
      refine dec ?_ valid ref (add ne valid ref base)
      constructor
      · exact Finset.sdiff_subset_sdiff (by rfl) (Finset.subset_insert ..)
      · intro z
        exact (Finset.mem_sdiff.mp (z (Finset.mem_sdiff.mpr ⟨hp, ne⟩))).2
          (Finset.mem_insert_self ..)
    obtain ⟨p, hp, missing⟩ := Finset.not_subset.mp sub
    obtain ⟨q, hq, thin⟩ := le hp
    let H := F.erase p
    have e : insert p H = F := Finset.insert_erase hp
    have pn : p ∉ H := Finset.notMem_erase _ _
    have old : D.IsFace (insert p H) := e.symm ▸ h
    obtain ⟨qn, valid⟩ := old.replace pn (g.step hq) (g.pos hq) thin.1
    have ref : G.Refines (insert q H) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact ⟨_, hq, .refl _⟩
      exact le ((Finset.erase_subset ..) hr)
    refine dec ?_ valid ref (shrink pn qn old valid thin ref (by rwa [e]))
    constructor
    · intro r hr
      obtain ⟨rm, rn⟩ := Finset.mem_sdiff.mp hr
      exact Finset.mem_sdiff.mpr ⟨rm, fun rf => rn (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, rf⟩))⟩
    · intro z
      have nf : q ∉ F := fun qf => missing (h.eq_of_v_eq qf hp thin.1 ▸ hq)
      exact (Finset.mem_sdiff.mp (z (Finset.mem_sdiff.mpr ⟨hq, nf⟩))).2
        (Finset.mem_insert_self ..)

end WallDom
end OAI.NumberTheory.BSD.RADCOM
