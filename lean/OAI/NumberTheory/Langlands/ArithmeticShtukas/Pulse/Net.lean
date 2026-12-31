module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation

/-! Closing the elementary lattice input in `Roll`. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma grid_of_basis (Λ : Period ι)
    (d : GL ι ℚ) (hd : ∀ x, lin d x ∈ Λ.rat ↔ x ∈ (std ι).rat) :
    Grid Λ (∑ i, ‖Λ.phys (lin d (Pi.single i 1))‖) := by
  have hmem i : lin d (Pi.single i 1) ∈ Λ.rat := by
    rw [hd, mem_rat_std]
    intro j; exact ⟨if j = i then 1 else 0, by simp [Pi.single_apply, apply_ite]⟩
  let g (i) : Λ.rat := ⟨_, hmem i⟩
  let e := Fintype.equivFin ι
  refine ⟨?_, _, g ∘ e.symm, ?_, ?_⟩
  · intro y
    let L := lin ((std ι).trans Λ d)
    obtain ⟨x, rfl⟩ := L.surjective y
    let z : ι → ℚ := fun i => (⌊x i⌋ : ℤ)
    refine ⟨lin d z, (hd z).mpr (mem_rat_std.mpr fun i => ⟨_,rfl⟩), ?_⟩
    have hf t : Λ.phys (lin d t) = L (place ℝ t) := by
      rw [(std ι).phys_lin, phys_apply, real_std, lin_one]
    rw [hf, dist_eq_norm, ← map_sub]
    have h : x - place ℝ z =
        ∑ i, Int.fract (x i) • place ℝ (Pi.single i 1) := by
      ext
      simp [Finset.sum_apply, place_apply, z, Pi.single_apply, apply_ite]
    rw [h, map_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [hf, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    apply top_unique
    intro x _
    have h : ∃ z : ι → ℤ, x = ∑ i, z i • g i := by
      rcases x with ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (lin d).surjective x
      choose z hz using mem_rat_std.mp ((hd y).mp hx)
      refine ⟨z, Subtype.ext ?_⟩
      change lin d y = Λ.rat.subtype _
      rw [map_sum]
      simp only [map_zsmul, g, AddSubgroup.coe_subtype]
      simp only [← map_zsmul, ← map_sum]
      congr 1
      ext
      simp [Finset.sum_apply, Pi.single_apply, hz]
    obtain ⟨z, rfl⟩ := h
    apply sum_mem
    intro i _
    apply zsmul_mem; exact AddSubgroup.subset_closure (Set.mem_range_self i)
  · exact (e.symm.sum_comp fun i => ‖Λ.phys (g i)‖).le

instance : GridAPI ι where
  grid Λ := by
    obtain ⟨d, hd⟩ := exists_match Λ
    let e := (Fintype.equivFin ι).symm
    refine ⟨_, fun i => lin d (Pi.single (e i) 1), fun Λ' h => ?_⟩
    rw [e.sum_comp (fun i => ‖Λ'.phys (lin d (Pi.single i 1))‖)]
    apply grid_of_basis
    intro x
    rw [h, hd.rat]
  gauge {Λ Λ'} d hf hr _ h := by
    have hmatch : Λ.Match Λ' d := by
      intro p hp
      exact (same_iff_lat_eq _ _).mp (hf ⟨p, hp.out⟩)
    intro x
    obtain ⟨y, hy, hdist⟩ := h x
    refine ⟨lin d y, hmatch.rat.mpr hy, ?_⟩
    rw [Λ.phys_lin, show Λ.trans Λ' d = 1 from hr, lin_one]
    exact hdist

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
