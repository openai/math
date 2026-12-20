module
public import OAI.NumberTheory.BSD.C09.Wave.AsProfile
public import OAI.NumberTheory.BSD.C08.Diag.Cost
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace OAI.NumberTheory.BSD

variable {G : PhaseGroup}

/-- Regularity of a chosen short band indicator. -/
def Cost.Bands (C : Cost G) : Prop :=
  C.Regular (Profile.box (Z.t ⁻¹' Ioo 0 (1/8)) 1)

namespace Profile

abbrev cellI (i : ℤ) : Set ℝ :=
  Ioo ((i:ℝ)/64) (((i:ℝ)+1)/64)

/-- Piece of a profile on the i-th log-frequency cell. -/
def cell (P : Profile G) (i : ℤ) : Profile G :=
  P.cut (Z.t ⁻¹' cellI i)

variable (P : Profile G) (i : ℤ)

theorem cell_apply (z : Z G) :
    P.cell i z = if z.t ∈ cellI i then P z else 0 := by
  have hm : MeasurableSet ((Z.t : Z G → ℝ) ⁻¹' cellI i) :=
    measurableSet_Ioo.preimage Z.continuous_t.measurable
  rw [cell, cut_apply _ _ hm]
  by_cases h : z.t ∈ cellI i <;> simp [h]

theorem cell_le : P.cell i ≤ P := cut_le _ _

theorem cell_on : (P.cell i).On (Z.t ⁻¹' cellI i) := cut_on _ _

theorem Lsc.cell {P : Profile G} (h : P.Lsc) : (P.cell i).Lsc :=
  h.cut (isOpen_Ioo.preimage Z.continuous_t)

theorem cellI_left {i j : ℤ} {x y : ℝ} (h : i < j)
    (hx : x ∈ cellI i) (hy : y ∈ cellI j) : x < y := by
  have : (i:ℝ) + 1 ≤ j := by exact_mod_cast (Int.add_one_le_iff.mpr h)
  cash only [this, hx.2, hy.1]

theorem cellI_unique {i j : ℤ} {x : ℝ}
    (h : x ∈ cellI i) (h' : x ∈ cellI j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij|hij
  · exact lt_irrefl _ (cellI_left hij h h')
  · exact lt_irrefl _ (cellI_left hij h' h)

theorem ae_exists_cellI : ∀ᵐ z ∂κ G, ∃ i, z.t ∈ cellI i := by
  have h (i : ℤ) : ∀ᵐ z ∂κ G, z.t ≠ (i:ℝ)/64 := by
    rw [ae_iff]
    simp only [not_not]
    change κ G (Z.t ⁻¹' {(i:ℝ)/64}) = 0
    simp
  filter_upwards [ae_all_iff.mpr h] with z hz
  refine ⟨⌊64 * z.t⌋, ?_, ?_⟩
  · cash [hz ⌊64 * z.t⌋]
  · cash

theorem finite_cells : {i | P.cell i ≠ 0}.Finite := by
  have hc := P.compact.image Z.continuous_t
  obtain ⟨a, ha⟩ := hc.bddBelow
  obtain ⟨b, hb⟩ := hc.bddAbove
  refine (finite_Icc ⌊64*a-1⌋ ⌈64*b⌉).subset ?_
  intro i hi
  obtain ⟨z, hz⟩ : ∃ z, P.cell i z ≠ 0 := by
    by_contra! h
    exact hi (ext h)
  have hu : 0 < P z :=
    (((P.cell i).nonneg z).lt_of_ne' hz).trans_le (P.cell_le i z)
  have hmem : z.t ∈ Z.t '' tsupport P :=
    ⟨z, subset_tsupport _ hu.ne', rfl⟩
  have hz' : z.t ∈ cellI i := P.cell_on i hz
  constructor
  · have : (⌊64*a-1⌋ : ℝ) ≤ (i:ℝ) := by cash only [ha hmem, hz'.2]
    exact_mod_cast this
  · have : (i:ℝ) ≤ ⌈64*b⌉ := by cash only [hb hmem, hz'.1]
    exact_mod_cast this

/-- Evaluation of any finite sum of cell pieces. -/
theorem sum_cell_apply (s : Finset ℤ) (z : Z G) :
    (∑ i ∈ s, P.cell i) z = if ∃ i ∈ s, z.t ∈ cellI i then P z else 0 := by
  rw [sum_apply]
  split
  · obtain ⟨i,hi,h⟩ := ‹∃ _, _›
    rw [Finset.sum_eq_single_of_mem i hi, cell_apply, ite_eq_left h]
    intro j _ hne
    exact (cell_apply ..).trans (ite_eq_right (fun h' => hne (cellI_unique h' h)))
  · rename_i h
    exact Finset.sum_eq_zero fun i hi =>
      (cell_apply ..).trans (ite_eq_right (fun h' => h ⟨i,hi,h'⟩))

theorem exists_ae_eq_sum_cell :
    ∃ s : Finset ℤ, P =ᵐ[κ G] (∑ i ∈ s, P.cell i).toFun := by
  refine ⟨P.finite_cells.toFinset, ?_⟩
  filter_upwards [ae_exists_cellI] with z hz
  obtain ⟨i,h⟩ := hz
  rw [sum_cell_apply]
  by_cases hz : P z = 0
  · simp [hz]
  have hi : P.cell i ≠ 0 := by
    have := P.cell_apply i z
    rw [ite_eq_left h] at this
    intro he
    rw [he] at this
    exact hz this.symm
  rw [ite_eq_left ⟨i, P.finite_cells.mem_toFinset.mpr hi, h⟩]

theorem sum_cell_le (s : Finset ℤ) : (∑ i ∈ s, P.cell i) ≤ P := by
  intro z
  rw [sum_cell_apply]
  split
  · exact le_rfl
  · exact P.nonneg z

theorem sum_cell_apart {i : ℤ} {s : Finset ℤ} (hi : i ∉ s) (z : Z G) :
    (∑ j ∈ s, P.cell j) z * P.cell i z = 0 := by
  rw [sum_cell_apply]
  split
  · obtain ⟨j,hj,h⟩ := ‹∃ _, _›
    have hz : z.t ∉ cellI i := fun hx => hi (cellI_unique h hx ▸ hj)
    rw [cell_apply, ite_eq_right hz, mul_zero]
  · rw [zero_mul]

theorem sum_cell_insert {i : ℤ} {s : Finset ℤ} (hi : i ∉ s) :
    (∑ j ∈ insert i s, P.cell j) = (∑ j ∈ s, P.cell j) ⊔ P.cell i := by
  rw [Finset.sum_insert hi]
  ext z
  rw [add_apply, sup_apply]
  rcases mul_eq_zero.mp (P.sum_cell_apart hi z) with h | h
  · rw [h, add_zero, max_eq_right (Profile.nonneg _ _)]
  · rw [h, zero_add, max_eq_left (Profile.nonneg _ _)]

end Profile

namespace Cost.Good
variable {C : Cost G} {P : Profile G}

theorem regular_sum_cell (hC : C.Good) (s : Finset ℤ)
    (h : ∀ i, C.Regular (P.cell i)) : C.Regular (∑ i ∈ s, P.cell i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hC.regular_zero
  | @insert i s hi ih =>
    rw [Profile.sum_cell_insert _ hi]
    exact hC.regular_sup ih (h _)

theorem regular_of_cells (hC : C.Good) (hl : P.Lsc)
    (h : ∀ i, C.Regular (P.cell i)) : C.Regular P := by
  obtain ⟨s,he⟩ := P.exists_ae_eq_sum_cell
  exact hC.regular_congr_ae (hC.regular_sum_cell s h) hl he.symm

end Cost.Good

class WaveBudgetRule : Prop where
  regular_cell_profile {G : PhaseGroup} {C : Cost G}
      (hC : C.Good) (hb : C.Bands) (P : WaveSum) (i : ℤ) :
    C.Regular ((P.profile G).cell i)
  budget {G : PhaseGroup} {C : Cost G} (hC : C.Good) (hb : C.Bands) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : WaveSum) (s : Finset ℤ),
      (∑ i ∈ s, (C.price ((P.profile G).cell i) +
        ((P.profile G).cell i * (P.profile G).cell i).comass)) ≤ K * P.err ^ 2

theorem WaveBudgetRule.regular_profile [WaveBudgetRule] {C : Cost G}
    (hC : C.Good) (hb : C.Bands) (P : WaveSum) : C.Regular (P.profile G) :=
  hC.regular_of_cells (P.lsc_profile G) (regular_cell_profile hC hb P)

end OAI.NumberTheory.BSD
