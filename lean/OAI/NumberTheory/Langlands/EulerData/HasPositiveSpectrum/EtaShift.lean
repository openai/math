module

public import OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum.Tail

/-!
# Deleting the real spectrum and specializing determinants at the center

We first show in `at_center`:

* the sequence from nonreal spectral parameters, based at the center, has a
  zeta function of prescribed imaginary part at zero;
* `midDet` is the product of the real-spectrum polynomial `realPoly` with
  an entire function, the latter taking value `det` of this zeta at the
  center.

These follow by first basing at 2 (subtract the finite real parameters
from `reg_mid`), then applying `SequenceHyp.shift` for a shift to the
center, or to any other point of the right half-plane. The formula for
the shifted determinant is entire in the shift, so the identity of
determinants on the right holds globally.

Then the functional equation and leading factors at the center express
the root number via this `det`, in `phase_zeta`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology Real ComplexConjugate

open MerUnits ZetaReg Mellin

namespace HasPositiveSpectrum

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m : ℂ → ℕ} {b : ℝ → ℕ}
  (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered)

def realPart (m : ℂ → ℕ) (z : ℂ) : ℕ :=
  if z.im = 0 then m z else 0

def nonreal (m : ℂ → ℕ) (z : ℂ) : ℕ :=
  if z.im = 0 then 0 else m z

lemma nonreal_support {z : ℂ} (hz : nonreal m z ≠ 0) : m z ≠ 0 ∧ z.im ≠ 0 := by
  by_cases hi : z.im = 0
  · simp [nonreal, hi] at hz
  · exact ⟨by simpa [nonreal, hi] using hz, hi⟩

include sp

lemma nonreal_count : CountOne (nonreal m) id :=
  sp.countOne.mono (fun z ↦ by unfold nonreal; split <;> simp)

lemma realFinite : (Function.support (realPart m)).Finite := by
  change ∀ᶠ z in cofinite, realPart m z = 0
  filter_upwards [sp.countOne.eventually 1] with z hz
  unfold realPart
  split
  · rename_i hi
    by_contra hm
    have hre := sp.strip z hm
    have e : ‖z‖ = z.re :=
      calc
        _ = ‖(z.re : ℂ)‖ := congrArg norm (show z = _ by apply Complex.ext <;> simp [hi])
        _ = _ := by rw [norm_real, Real.norm_of_nonneg hre.1.le]
    exact (hz hm).not_ge (by simpa [e] using hre.2.le)
  · rfl

def realPoly : MerUnits :=
  finitePoly sp.realFinite id tauUnit

include hD

lemma at_center :
    ∃ f, HasZeta (nonreal m) (freq (1/2)) f ∧ f 1 = residue D ∧
      (zeta f 0).im = (D.shifts.map Complex.im).sum / 2 ∧
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H (1/2) = det f ∧
        ∀ s, sp.midDet s = H s * sp.realPoly s := by
  obtain ⟨H,F,hH,e,h,-⟩ := sp.tail hD (n := nonreal m)
    (fun z ↦ by unfold realPart nonreal; split <;> simp) sp.realFinite
  obtain ⟨hf,hf1,hf0,hfd⟩ := h (1/2) (by simp [nonreal])
  refine ⟨_,hf,hf1,?_,H,hH,hfd,e⟩
  rw [hf0]
  simp [value]
  generalize D.shifts = A
  induction A using Multiset.induction with
  | empty => simp
  | @cons z A ih =>
    simp [ih]
    ring

omit hD sp in
private lemma phase {ε : ℂˣ} (hε : D.HasFE ε) {B : ℂ → ℂ} {n : ℕ}
    (hB : ContinuousAt B (1/2))
    (he : D.completedCentered =ᶠ[𝓝 (1/2)] (fun s ↦ freq s (1/2)^n * B s)) :
    B (1/2) = ε * (-1)^n * conj (B (1/2)) := by
  have hc : Tendsto (fun s : ℂ ↦ 1-conj s) (𝓝[≠] (1/2)) (𝓝 (1/2)) := by
    have h : Continuous (fun s : ℂ ↦ 1-conj s) := by fun_prop
    have hs : (1-conj (1/2) : ℂ) = 1/2 := by norm_num [map_ofNat]
    simpa only [hs] using (h.tendsto (1/2)).mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun s ↦ ε * (-1)^n * conj (B (1-conj s))) (𝓝[≠] (1/2))
      (𝓝 (ε * (-1)^n * conj (B (1/2)))) :=
    tendsto_const_nhds.mul (continuous_conj.continuousAt.tendsto.comp (hB.tendsto.comp hc))
  refine tendsto_nhds_unique (hB.tendsto.mono_left nhdsWithin_le_nhds) (hl.congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hc.eventually he,
    eventually_mem_nhdsWithin] with s hs ht hne
  have hfreq : conj (freq (1-conj s) (1/2)) = -1 * freq s (1/2) := by
    simp [freq, map_ofNat]
    ring
  apply mul_left_cancel₀ (pow_ne_zero n (freq_ne (show s ≠ 1/2 from hne)))
  rw [← hs, hε.eqn_centered, ht, map_mul, map_pow, hfreq, mul_pow]
  ring

omit hD in
private lemma split_realPoly :
    ∃ A : ℂ → ℂ, Continuous A ∧ A (1/2) ≠ 0 ∧ conj (A (1/2)) = A (1/2) ∧
      ∀ s, sp.realPoly s = freq s (1/2)^m (1/2) * A s := by
  let S := sp.realFinite.toFinset
  let A (s : ℂ) := ∏ z ∈ S.erase (1/2), freq s z ^ realPart m z
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · unfold A freq
    fun_prop
  · exact Finset.prod_ne_zero_iff.mpr
      (fun z hz ↦ pow_ne_zero _ (freq_ne (Finset.mem_erase.mp hz).1.symm))
  · unfold A
    rw [map_prod]
    refine Finset.prod_congr rfl (fun z hz ↦ ?_)
    have h := (Finset.mem_erase.mp hz).2
    simp [S, realPart] at h
    have : conj z = z := Complex.ext rfl (by simp [h.1])
    simp [freq, this, map_ofNat]
  · intro s
    rw [realPoly, finitePoly_apply]
    change ∏ z ∈ S, freq s z ^ realPart m z = _
    rw [← show realPart m (1/2) = m (1/2) by simp [realPart]]
    by_cases h : (1/2) ∈ S
    · exact (Finset.mul_prod_erase _ (fun z ↦ freq s z ^ realPart m z) h).symm
    · have he : realPart m (1/2) = 0 := by simpa [S] using h
      unfold A
      rw [he, pow_zero, one_mul, Finset.erase_eq_of_notMem h]

omit hD in
private lemma split_completed :
    ∃ R : ℂ → ℂ, ContinuousAt R (1/2) ∧ R (1/2) ≠ 0 ∧ conj (R (1/2)) = R (1/2) ∧
      D.completedCentered =ᶠ[𝓝 (1/2)] (fun s ↦ sp.midDet s * R s) := by
  let P := pairPoly sp.b_finite tauUnit
  let C := D.conductorFactor.translate (-(1/2))
  have hp : P (1/2) ≠ 0 :=
    (P.ord_eq_zero_iff _).mp (by norm_num [P, ord_pairPoly, edge])
  have hp' := (analyticAt_of_ne_zero hp).continuousAt
  have hpR : conj (P (1/2)) = P (1/2) := by
    unfold P
    rw [pairPoly_apply, map_prod]
    refine Finset.prod_congr rfl (fun t _ ↦ ?_)
    rw [map_pow]
    congr 1
    simp [tauUnit, map_ofNat]
    ring
  have hc : C (1/2) = 1 := by simp [C, D.conductorFactor_apply]
  have hcn (s : ℂ) : C s ≠ 0 := D.conductorFactor_ne_zero _
  refine ⟨fun s ↦ C s / D.determinantConstant / P s,
    ((analyticAt_of_ne_zero (hcn _)).continuousAt.div_const _).div hp' hp, ?_, ?_, ?_⟩
  · exact div_ne_zero (div_ne_zero (hcn _) (Units.ne_zero _)) hp
  · beta_reduce
    rw [map_div₀, map_div₀, hc, hpR]
    simp [determinantConstant]
  · filter_upwards [hp'.eventually_ne hp] with s hs
    have h : (sp.midDet / P) s = (const D.determinantConstant * D.completedCentered / C) s :=
      congrArg (fun f : MerUnits ↦ f s) sp.midDet_formula
    rw [div_apply _ hs, div_apply _ (hcn _), const_mul_apply] at h
    field_simp [hs, hcn] at h ⊢
    linear_combination -h

lemma phase_zeta :
    ∃ f, HasZeta (nonreal m) (freq (1/2)) f ∧ f 1 = residue D ∧
      (zeta f 0).im = (D.shifts.map Complex.im).sum / 2 ∧
      ∀ ε, D.HasFE ε → (ε : ℂ) = (-1)^m (1/2) * (det f / conj (det f)) := by
  obtain ⟨f,hf,h1,h0,H,hH,hHd,hHe⟩ := sp.at_center hD
  obtain ⟨A,hA,hAn,hAr,hAe⟩ := sp.split_realPoly
  obtain ⟨R,hR,hRn,hRr,hRe⟩ := sp.split_completed
  refine ⟨f,hf,h1,h0,fun ε hε ↦ ?_⟩
  have e : D.completedCentered =ᶠ[𝓝 (1/2)]
      (fun s ↦ freq s (1/2)^m (1/2) * (H s * (A s * R s))) := by
    filter_upwards [hRe] with s hs
    rw [hs, hHe, hAe]
    ring
  have hp := phase hε (B := fun s ↦ H s * (A s * R s))
    ((hH.continuous.continuousAt).mul (hA.continuousAt.mul hR)) e
  rw [map_mul, map_mul, hAr, hRr, hHd, ← mul_assoc _ (conj _)] at hp
  have h := mul_right_cancel₀ (mul_ne_zero hAn hRn) hp
  have hn : conj (det f) ≠ 0 := by simp [det]
  rw [show det f / conj (det f) = ε * (-1)^m (1/2) from (div_eq_iff hn).mpr h,
      mul_left_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

end HasPositiveSpectrum
end OAI.NumberTheory.Langlands.EulerData
