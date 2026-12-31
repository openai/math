module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HasStill.StationaryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Analysis.Langlands

open FundamentalCurve
open scoped InnerProductSpace

/-- Nonvacuity at *some* complex mode, not necessarily an arithmetic constituent. -/
public theorem HasStill.center
    {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
    {H : HilbRep (TimeGroup K)} [Wave.Realizes H] (h : HasStill H) :
    ∃ ρ : UDual K, Wave.freq ρ {0} ≠ 0 := by
  obtain ⟨v, q, hv, f⟩ := h
  let d := Wave.decomp H
  let w := d.sum.linearIsometryEquiv v
  obtain ⟨i, n⟩ : ∃ i, ⟪v, d.emb i (w i)⟫_ℂ ≠ 0 := by
    by_contra! hn
    have s := (innerSL ℂ v).hasSum (d.sum.hasSum_linearIsometryEquiv_symm w)
    simp [hn] at s
    simpa [w, inner_self_eq_norm_sq_to_K, hv] using s.tsum_eq
  have z : -i.1.2 = 0 := by
    apply timeChar_injective
    ext t
    apply mul_right_cancel₀ n
    let U : H →ₗᵢ[ℂ] H := ⟨(H.ρ (t, 1)).toLinearMap, Wave.Realizes.unitary _⟩
    simpa [U, f, ← d.emb_act, TimeMode.act_apply, inner_smul_right] using
      U.inner_map_map v (d.emb i (w i))
  refine ⟨i.1.1, ?_⟩
  rw [← neg_eq_zero.mp z, Wave.freq_eq_mult H i.1]
  exact_mod_cast i.2.pos.ne'

end OAI.NumberTheory.Langlands.BlochKato.TP
