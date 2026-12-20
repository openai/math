module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Scalar degree on block decompositions

Whole degree summing over blocks implies additivity of degree on cuts split
over the blocks, and monotonicity under grading.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L]
variable {ι : Type*} [Fintype ι]

/-- Whole degree is given by adding over the blocks. -/
structure SplitsBlocks (D : Degree L) (b : Blocks L ι) : Prop where
  reg (i : ι) : D.reg (b.block i)
  top : D.d ⊤ = ∑ i, D.d (b.block i)

namespace SplitsBlocks

variable {D : Degree L} {b : Blocks L ι}

-- First some elementary facts that do not require total equality.

lemma reg_iSup {a : ι → L} (h : ∀ i, D.reg (a i)) : D.reg (⨆ i, a i) := by
  classical
  suffices hh : ∀ s : Finset ι, D.reg (s.sup a) by
    simpa [Finset.sup_eq_iSup] using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact D.reg_sup (h i) ih

lemma sum_le_of_le_block (b : Blocks L ι) {a : ι → L}
    (h : ∀ i, D.reg (a i)) (hle : ∀ i, a i ≤ b.block i) :
    ∑ i, D.d (a i) ≤ D.d (⨆ i, a i) := by
  classical
  suffices hh : ∀ s : Finset ι, D.reg (s.sup a) ∧ ∑ i ∈ s, D.d (a i) ≤ D.d (s.sup a) by
    simpa [Finset.sup_eq_iSup] using (hh Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsm : s.sup a ≤ b.mask ↑s :=
      Finset.sup_le fun i hi => (hle i).trans (b.block_le_mask hi)
    have hbot : a i ⊓ s.sup a = ⊥ :=
      le_bot_iff.mp <| (inf_le_inf (hle i) hsm).trans (by simp [b.block_inf_mask, hi])
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hdeg := D.supermod (h i) ih.1
    rw [hbot, d_bot, zero_add] at hdeg
    exact ⟨D.reg_sup (h i) ih.1, (add_le_add le_rfl ih.2).trans hdeg⟩

variable (h : D.SplitsBlocks b)
include h

lemma reg_mask (s : Set ι) : D.reg (b.mask s) := by
  classical
  rw [b.mask_eq_glue]
  unfold Blocks.glue
  apply reg_iSup
  intro i
  dsimp only
  split
  · simpa using h.reg i
  · simp

section
variable [LinearOrder ι] {x : L}

lemma reg_piece (hx : D.reg x) (i : ι) : D.reg (b.block i ⊓ b.grade x) := by
  rw [b.block_inf_grade]
  exact D.reg_inf (h.reg i) (D.reg_sup (h.reg_mask _) hx)

lemma reg_grade (hx : D.reg x) : D.reg (b.grade x) := by
  rw [← (b.split_grade x)]
  exact reg_iSup (h.reg_piece hx)

lemma le_sum_grade (hx : D.reg x) :
    D.d x ≤ ∑ i, D.d (b.block i ⊓ b.grade x) := by
  let f (s : Set ι) := D.d (b.mask s ⊔ x)
  calc
    D.d x =
        ∑ i, (D.d (b.block i) - (f (Set.Iic i) - f (Set.Iio i))) := by
          rw [Finset.sum_sub_distrib, ← h.top, Blocks.sum_prefix_diff f]; simp [f]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have e := D.supermod (h.reg i) (D.reg_sup (h.reg_mask (Set.Iio i)) hx)
      dsimp only [f]
      rw [b.mask_Iic, sup_assoc, b.block_inf_grade]
      exact sub_le_iff_le_add.mpr (by rw [← add_sub_assoc]; exact le_sub_iff_add_le.mpr e)

lemma le_grade (hx : D.reg x) : D.d x ≤ D.d (b.grade x) := by
  rw [← b.split_grade x]
  exact (h.le_sum_grade hx).trans
    (sum_le_of_le_block b (h.reg_piece hx) (fun _ => inf_le_left))

end

lemma d_split {x : L} (hx : D.reg x) (hs : b.Split x) :
    D.d x = ∑ i, D.d (b.block i ⊓ x) := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine le_antisymm (by simpa only [hs.grade] using h.le_sum_grade hx) ?_
  have hsum := sum_le_of_le_block b (fun i => D.reg_inf (h.reg i) hx) (fun _ => inf_le_left)
  exact hsum.trans_eq (congrArg _ hs)

lemma d_mask (s : Set ι) [DecidablePred (· ∈ s)] :
    D.d (b.mask s) = ∑ i, if i ∈ s then D.d (b.block i) else 0 := by
  rw [h.d_split (h.reg_mask s) (b.split_mask s)]
  simp [b.block_inf_mask, apply_ite D.d]

lemma d_iSup {a : ι → L} (ha : ∀ i, D.reg (a i)) (hle : ∀ i, a i ≤ b.block i) :
    D.d (⨆ i, a i) = ∑ i, D.d (a i) := by
  have e : (⨆ i, a i) = b.glue a := (iSup_congr fun i => inf_eq_right.mpr (hle i)).symm
  rw [h.d_split (reg_iSup ha) (e ▸ b.split_glue a), e]
  exact Finset.sum_congr rfl fun i _ => by rw [b.block_inf_glue, inf_eq_right.mpr (hle i)]

lemma coarsen {κ : Type*} [Fintype κ] (p : ι → κ) :
    D.SplitsBlocks (b.coarsen p) := by
  classical
  refine ⟨fun _ => h.reg_mask _, ?_⟩
  simp_rw [Blocks.coarsen_block, h.d_mask]
  rw [Finset.sum_comm]
  simpa using h.top

end SplitsBlocks
end OAI.NumberTheory.BSD.Degree
