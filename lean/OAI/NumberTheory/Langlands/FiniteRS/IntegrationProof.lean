module

public import OAI.NumberTheory.Langlands.FiniteRS.Convergence
public import OAI.NumberTheory.Langlands.FiniteRS.SB
import OAI.NumberTheory.Langlands.MGL.IwasawaSum
import OAI.NumberTheory.Langlands.MatrixGroupScale
import OAI.NumberTheory.Langlands.LocalScale

/-! # Filling integration inputs from matrix group theory -/

public section

namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory MGL


theorem sumTheory : SumTheory where
  integrate {K} _ _ _ _ _ {m μ} hm := by
    obtain ⟨du, dg, ⟨hu, _⟩, ⟨hg, _⟩, hq⟩ := hm.qhaar
    obtain ⟨da,hda,ha⟩ := exists_diag_measure (K:=K) (n:=m)
    obtain ⟨c,h⟩ := exists_borel_uak du da Measure.haar dg
    refine ⟨Measure.haar,c,inferInstance,?_⟩
    intro f _ he hl S hs
    rw [← Complex.real_smul]
    exact iwasawa_sum h ha hq (fun u => he u.2)
      (hl.comp_continuous continuous_subtype_val)
      (fun k => by simp_rw [Complex.real_smul, Complex.ofReal_inv]; exact hs k)

theorem jacobian (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [MeasurableSpace K] [BorelSpace K] : Jacobian K where
  left g μ hμ := by
    have := hμ.haar
    have h := jacobian_mul_left μ g
    exact ⟨h.emb.measurable, by simpa [Real.toNNReal_pow (detNorm_pos g).le,
      leftFactor, inv_pow] using h.map_eq⟩
  right g μ hμ := by
    have := hμ.haar
    have h := jacobian_mul_right μ g
    exact ⟨h.emb.measurable, by simpa [Real.toNNReal_pow (detNorm_pos g).le,
      leftFactor, inv_pow] using h.map_eq⟩

end OAI.NumberTheory.Langlands.FiniteRS
