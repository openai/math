module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Raw.StatementsRaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Rat
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Raw

open BSDSpec Abelian BSD.Common BSD.P5.Raw BSD.P6.Higher

private theorem dim_positive {K : Type} [Field K] [NumberField K] (A : AV K)
    (h : 0 < A.dim) : 0 < (A.res ℚ).dim := by
  rw [← GS.finrank_lie, Module.finrank_pos_iff] at h ⊢
  exact (A.resLie ℚ).toEquiv.nontrivial

private theorem norm_alg {w : ℂ} (h : IsAlgebraic ℚ w) : IsAlgebraic ℚ (‖w‖ : ℂ) := by
  apply IsAlgebraic.of_pow two_pos
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  exact (h.algHom ((starRingEnd ℂ).toRatAlgHom)).mul h

private theorem key {d : ℕ} {z : ℂ} (hz : Central d z) :
    z ≠ 0 ∧ z ∈ low ∧ (0 < d → Drowns z) := by
  obtain ⟨K,_,_,_,h,X,rfl,rfl⟩ := hz
  let A := h.av
  obtain ⟨_⟩ := BSD.Places.nonempty K
  have hB : X.B = (A.res ℚ).B := (Arithmetic.B_eq A X).trans (A.B_res).symm
  rw [hB, ← (lieBasis_iff A X.d).mp ⟨X.b⟩]
  obtain ⟨h₁,h₂⟩ := arithmetic (A.res ℚ)
  exact ⟨Complex.ofReal_ne_zero.mpr (A.res ℚ).B_ne_zero, h₁, fun hd => h₂ (dim_positive A hd)⟩

public theorem low_le_field : low ≤ Periods.field 2 := by
  refine IntermediateField.adjoin.mono ℚ _ _ ?_
  rintro z (h|h|⟨V,_,_,D,p,h⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨V, _, _, D, 2, p, .inl ⟨h,.inl (by decide)⟩⟩)

public theorem proved : Theorem where
  field h := low_le_field (key h).2.1
  low_degree h := (key h).2.1
  transcendence hd h := by
    obtain ⟨hn,-,hf⟩ := key h
    have ht := (hf hd).transcendental hn
    exact ⟨ht, fun _ hw ha => ht (hw ▸ norm_alg ha)⟩
  origin f hf p hp := by
    refine drowns_relation f (fun i => ?_) p hp
    obtain ⟨_,hd,h⟩ := hf i
    exact (key h).2.2 hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Raw
