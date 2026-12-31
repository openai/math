module

public import OAI.NumberTheory.Langlands.EulerData.CountTest
public import OAI.NumberTheory.Langlands.EulerData.UniformCount
import OAI.NumberTheory.Langlands.EulerData.CountBounds
import OAI.NumberTheory.Langlands.CountProof
import OAI.NumberTheory.Langlands.EulerData.HasSpectrum.SpectrumSum

/-!
# The spectral hypothesis before integrality

The explicit formula together with temperedness and log growth (even before
multiplicities are known to be integers) implies the uniform conductor bound.
This file treats both sides of integrality with a common real-valued multiplicity
statement (we require summability but need not assume log growth here).
P2 Cor. fc:flow:uniformconductor, P3 prop:uniform.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open scoped ContDiff

variable {F : Type} [Field F] [NumberField F]

structure HasZ (D : EulerData F) (z : ℝ → ℝ) (b : ℝ → ℕ) : Prop where
  nonneg : ∀ t, 0 ≤ z t
  trace : ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
    HasSum (fun t ↦ z t * angFT h t) (poleTerms b h - D.trace h)

/-- Real-weight version of `UniformCount`. -/
def UniformZ : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {F : Type} [Field F] [NumberField F] {D : EulerData F}
    {z : ℝ → ℝ} {b : ℝ → ℕ},
    D.CountParams b → D.HasZ z b → ∀ (T : ℝ) (s : Finset ℝ), (∀ t ∈ s, |t - T| ≤ 1) →
    (∑ t ∈ s, z t) ≤ C * D.countWeight T

theorem uniformZ : UniformZ := by
  obtain ⟨C, hc, test⟩ := countTest
  refine ⟨C, hc, ?_⟩
  intro F _ _ D z b hp hz T s hs
  obtain ⟨h, hd, hk, hn, hm, he⟩ := test hp T
  have hsum := Complex.hasSum_re (hz.trace h hd hk)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hsum
  calc
    _ ≤ ∑ t ∈ s, z t * (angFT h t).re :=
      Finset.sum_le_sum fun t ht ↦ le_mul_of_one_le_right (hz.nonneg t) (hm t (hs t ht))
    _ ≤ (poleTerms b h - D.trace h).re := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum s fun t _ ↦ mul_nonneg (hz.nonneg t) (hn t)
    _ ≤ _ := le_trans (Complex.re_le_norm _) he

variable {D : EulerData F} {z : ℝ → ℝ} {m b : ℝ → ℕ}

theorem CountParams.b_finite (hp : D.CountParams b) : (Function.support b).Finite := by
  by_contra hv
  obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hv (D.shifts.card + 1)
  have : D.shifts.card+1 ≤ D.shifts.card := calc
    _ = ∑ _t ∈ s, 1 := by simp [he]
    _ ≤ ∑ t ∈ s, b t := Finset.sum_le_sum fun _ ht ↦ Nat.one_le_iff_ne_zero.mpr (hs ht)
    _ ≤ _ := hp.pole_le _
  omega

theorem HasZ.hasSpectrum (hz : D.HasZ (fun t ↦ m t) b) (hp : D.CountParams b)
    : D.HasSpectrum m b where
  b_finite := hp.b_finite
  m_count := by
    obtain ⟨C, hc, hu⟩ := uniformZ
    obtain ⟨A, _, ha⟩ := D.countWeight_log
    refine ⟨C * A, fun T s hs ↦ ?_⟩
    rw [mul_assoc]
    exact (hu hp hz T s hs).trans (mul_le_mul_of_nonneg_left (ha T) hc.le)
  trace h hd hk := by
    have ht := (hz.trace h hd hk).tsum_eq
    push_cast at ht
    rw [ht, poleTerms, sub_sub_cancel]

theorem HasSpectrum.hasZ (hs : D.HasSpectrum m b) : D.HasZ (fun t ↦ m t) b where
  nonneg _ := Nat.cast_nonneg _
  trace f fd fk := by
    push_cast
    rw [hs.trace f fd fk, poleTerms, sub_sub_cancel]
    exact (hs.m_summable f fd fk).hasSum

/-- Absorb compact-level growth with respect to an arbitrary nonnegative
size parameter (later the Casimir). -/
theorem countWeight_le_level (A B N : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : EulerData F) (d x T : ℝ), 0 ≤ d → 0 ≤ x →
      (D.shifts.card : ℝ) ≤ N * d →
      Real.log D.conductor ≤ A * d →
      (∀ μ ∈ D.shifts, ‖μ‖ ≤ B * (1 + Real.sqrt x)) →
      D.countWeight T ≤ C * d * Real.log (2 + x + |T|) := by
  let M := Real.log (1 + B)
  have m : 0 ≤ M := Real.log_nonneg (by linarith)
  refine ⟨(A+N*M)/Real.log 2 + N, by positivity, ?_⟩
  intro D d x T hd hx hc hl hs
  have hg : Real.log (2 + B * (1 + Real.sqrt x) + |T|) ≤ M + Real.log (2 + x + |T|) := by
    rw [show M = _ from rfl, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have le : 1 + Real.sqrt x ≤ 2 + x + |T| := by
      nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1/2), abs_nonneg T]
    nlinarith
  let L := Real.log (2 + x + |T|)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
  have l : 0 ≤ L := le_trans (by positivity) hL
  apply le_trans (countWeight_le hs T)
  calc
    _ ≤ A*d + (N*d)*(M+L) :=
      add_le_add hl ((mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hc (add_nonneg m l)))
    _ = ((A + N*M)*1 + N*L)*d := by ring
    _ ≤ ((A + N*M)*(L/Real.log 2) + N*L)*d := by
      gcongr
      exact (one_le_div (by positivity)).mpr hL
    _ = _ := by unfold L; ring

theorem uniformCount : UniformCount := by
  obtain ⟨C,hc,h⟩ := uniformZ
  exact ⟨C,hc,fun hp hs ↦ h hp hs.hasZ⟩

end OAI.NumberTheory.Langlands.EulerData
