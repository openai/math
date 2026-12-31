module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Displaced
import OAI.NumberTheory.Langlands.LFieldConjugations

/-! Paying for coarse masks on a short seam. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

public theorem DisplacementGuard.maskCostly {A : Fabric R (Paint K)}
    (h : DisplacementGuard A) : MaskCostly A where
  guard := by
    classical
    intro i j hij e l r b he F S g hg
    let s := Finset.univ.filter fun c : F.G => ∃ x y, e x ≠ 0 ∧ e y ≠ 0 ∧
      color K F x ∈ S ∧ color K F y ∉ S ∧ c = color K F x * (color K F y)⁻¹
    refine h.guard hij (he.tint _) (he.tint _) (F := F) (s := s) ⟨?_,?_⟩ ⟨hg.nonneg,?_,?_⟩
    · intro h
      obtain ⟨_,x,y,_,_,hx,hy,hc⟩ := Finset.mem_filter.mp h
      exact hy ((mul_inv_eq_one.mp hc.symm) ▸ hx)
    · intro x y hx hy
      apply Finset.mem_filter.mpr
      simp only [Seam.tint_apply] at hx hy
      split at hx <;> [skip; contradiction]
      split at hy <;> [skip; contradiction]
      exact ⟨Finset.mem_univ _,x,y,hx,hy,‹_›,‹_›,rfl⟩
    · intro x v hx
      have hr := x.rational_place F.toLField
      rw [hx] at hr
      have hp := hg.finite (v := v.restrict (algebraMap ℚ F)) hr.symm
      rw [FinPlace.p_restrict, ← F.sum_contact v] at hp
      have hb := he.thick
      refine le_trans ?_ hp
      exact mul_le_mul (by linarith)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => v.contact_nonneg _))
        (Finset.sum_nonneg fun _ _ => v.contact_nonneg _) (by positivity)
    · rintro x v hx ⟨c,hc,hc'⟩
      rcases hg.infinite with hi|⟨hq,σ,hσ⟩
      · have hr := x.rational_place F.toLField
        rw [hx,Place.restrict_infinite] at hr
        exact le_trans (by linarith [he.thick]) (hi hr.symm)
      · obtain ⟨_,x,y,hx,hy,_,_,rfl⟩ := Finset.mem_filter.mp hc
        have hn := GField.res_mem_conjugations hq hc'
        rw [map_mul,map_inv,res_color,res_color,hσ x hx,hσ y hy,mul_inv_cancel] at hn
        exact (GField.one_notMem_conjugations le_rfl hn).elim

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
