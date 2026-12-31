module

public import OAI.NumberTheory.Langlands.CellFrame
public import OAI.NumberTheory.Langlands.Score.Bounds

/-! # Split scores on a finite cell frame -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.CellFrame

open Set Filter Topology

variable {L : Type*} [CompleteLattice L] {ι : Type*} [Finite ι] (A : CellFrame L ι)

/-- Frame score from arbitrary cell values. -/
def score (f : ι → ℝ) : Score L where
  ge t := A {i | t ≤ f i}
  ge_eq t := by
    obtain ⟨s,hs,h⟩ : ∃ s, s < t ∧ ∀ i, s ≤ f i → t ≤ f i := by
      refine (show ∀ᶠ s in 𝓝[<] t, _ from ?_).exists
      refine eventually_mem_nhdsWithin.and (eventually_all.mpr fun i => ?_)
      rcases le_or_gt t (f i) with hi | hi
      · exact Eventually.of_forall fun _ _ => hi
      · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hi)).mono
          fun _ hc h' => (hc.not_ge h').elim
    exact le_antisymm
      (le_iInf₂ fun _ hc => A.mono (fun _ hx => hc.le.trans hx))
      (iInf₂_le_of_le s hs (A.mono (fun i => h i)))
  iSup_ge_eq_top := by
    obtain ⟨c,h⟩ := (finite_range f).bddBelow
    apply top_unique
    exact le_iSup_of_le c ((A.univ).symm.trans_le (A.mono (fun i _ => h (mem_range_self i))))
  iInf_ge_eq_bot := by
    obtain ⟨c,h⟩ := (finite_range f).bddAbove
    obtain ⟨d,hd⟩ := exists_gt c
    apply bot_unique
    refine iInf_le_of_le d ?_
    rw [← A.empty]
    exact A.mono fun i hi => (hd.not_ge (le_trans hi (h (mem_range_self i)))).elim

theorem step (f : ι → ℝ) : (A.score f).FiniteStep :=
  (finite_range A).subset (range_subset_iff.mpr fun _ => mem_range_self _)

variable [Ranked L] [CutOK L]

/-- Frame score as point of the cone. -/
def point (f : ι → ℝ) : Score2 L := ⟨A.score f, (A.step f).bounded.l2⟩

theorem ge_point (f : ι → ℝ) (t : ℝ) :
    (A.point f).ge t = A {i | t ≤ f i} := rfl

theorem gt_point (f : ι → ℝ) (t : ℝ) :
    (A.point f).gt t = A {i | t < f i} := by
  refine le_antisymm (iSup₂_le fun _ hc => A.mono (fun _ hi => hc.trans_le hi)) ?_
  rw [← (finite_univ.subset (subset_univ {i | t < f i})).coe_toFinset, ← sup_cell]
  refine Finset.sup_le fun i hi => le_iSup₂_of_le (f i) (by simpa using hi) ?_
  rw [ge_point]
  exact A.cell_le (le_refl (f i))

@[simp] theorem point_push {κ : Type*} [Finite κ] (p : ι → κ) (f : κ → ℝ) :
    (A.push p).point f = A.point (f ∘ p) := rfl

end OAI.NumberTheory.Langlands.CellFrame
