module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.SignalMask
public import OAI.NumberTheory.Langlands.BlochKato.SR.SRBeacon

/-! # Local convex decomposition of directions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

open Ink Filter
open scoped NNReal Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

structure Cloud where
  I : Type
  [finite : Fintype I]
  vertex : I → Mat ι
  mask : I → R.Shade
  total (g) : ∑ i, (mask i).val g = 1
  spans (g) : ∑ i, (mask i).val g • vertex i = R.scout g

attribute [instance] Cloud.finite

lemma Cloud.near {R : Spectrum ι} (C : Cloud R) (z : R.Time)
    (h : ∀ i, 0 < (C.mask i).val z.2) :
    ∀ᶠ y in 𝓝 z, ∀ i, 0 ≤ (C.mask i).val y.2 :=
  eventually_all.mpr fun i =>
    ((C.mask i).cont.comp continuous_snd).continuousAt.eventually_const_le (h i)

lemma cloud_local [Nonempty ι] (z : R.Time) {N} (h : N ∈ 𝓝 (R.scout z.2)) :
    ∃ C : R.Cloud, (∀ i, C.vertex i ∈ N) ∧ ∀ᶠ y in 𝓝 z, ∀ i, 0 ≤ (C.mask i).val y.2 := by
  let A := R.scout z.2
  obtain ⟨r,rpos,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨t,tp,tr⟩ := exists_between rpos
  let B := Response.basis ι
  let n : ℝ := Fintype.card (Response.Index ι)
  have np : 0 < n := by
    simp only [n, Response.Index, Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  let s (b : Bool) : ℝ := if b then 1 else -1
  let v i b := A + (s b * t) • B i
  let L i b := (s b / (2*t)) • innerSL ℝ (B i)
  let w i b (X : Mat ι) := 1/(2*n) + L i b (X - A)
  have lip i b : LipschitzWith ‖L i b‖₊ (w i b) := by
    intro x y
    dsimp only [w]
    rw [edist_add_left]
    simpa using (L i b).lipschitzWith (x-A) (y-A)
  let m i b : R.Shade := Shade.scoutMap (lip i b)
  have e i b g : (m i b).val g = 1/(2*n) + s b / (2*t) * ⟪B i, R.scout g - A⟫ := rfl
  have total g : ∑ p : Response.Index ι × Bool, (m p.1 p.2).val g = 1 := by
    have p i : ∑ b, (m i b).val g = n⁻¹ := by
      simp [e,s]
      ring
    simp only [Fintype.sum_prod_type, p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ np.ne'
  have pair i g : ∑ b, (m i b).val g * (s b * t) = ⟪B i,R.scout g - A⟫ := by
    simp [e,s]
    field_simp
    ring
  have span g : ∑ p : Response.Index ι × Bool, (m p.1 p.2).val g • v p.1 p.2 = R.scout g := by
    simp only [v, smul_add, smul_smul, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, total, one_smul, Fintype.sum_prod_type]
    simp only [← Finset.sum_smul, pair, B.sum_repr', add_sub_cancel]
  let C : R.Cloud :=
    { I := Response.Index ι × Bool
      vertex := fun p => v p.1 p.2
      mask := fun p => m p.1 p.2
      total := total
      spans := span }
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨i,b⟩
    apply sub
    change dist (v i b) A < r
    rw [dist_eq_norm]
    cases b <;> simpa [v, s, norm_smul, B.norm_eq_one, abs_of_pos tp] using tr
  · refine C.near z ?_
    rintro ⟨i,b⟩
    change 0 < (m i b).val z.2
    rw [e, show R.scout z.2 - A = 0 from sub_self _, inner_zero_right, mul_zero, add_zero]
    positivity

end OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
