module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Goal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Packet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Filter
open scoped Topology

variable {d : ℕ → ℂ} {α r Z : ℝ} {M : ℂ} {ψ : ℝ → ℂ}

lemma maxBeta_nonneg (hz : 0 ≤ Z) : 0 ≤ maxBeta Z := by unfold maxBeta; positivity

lemma Rate.varies (h : Rate d α r M Z) : Varies d α r M Z :=
  h.band.varies h.r_nonneg h.r_le h.Z_nonneg (maxBeta_nonneg h.Z_nonneg) le_rfl h.growth

lemma Rate.sharp (h : Rate d α r M Z) : Sharp d α r M Z (maxBeta Z) :=
  h.band.sharp h.r_nonneg h.r_le h.Z_nonneg (maxBeta_nonneg h.Z_nonneg) le_rfl h.growth

lemma Varies.sup (h : Varies d α r M Z) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ T : ℝ, 1 ≤ T →
      ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ ⌈B Z⌉₊, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ T^j * R) →
        ‖L d r M X ψ‖ ≤ C * X ^ (α - 1/2 + ε) * T ^ (B Z) * R := by
  obtain ⟨C,hC,h⟩ := h K hK ε hε
  let D := √(volume.real K) + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C*D, by positivity, fun X hX T hT ψ hψ hs R hR hb => ?_⟩
  apply (h X hX T hT ψ hψ hs (D*R) (by positivity) ?_).trans (le_of_eq (by ring))
  intro j hj
  have hc : Function.support (iteratedDeriv j ψ) ⊆ K :=
    (subset_tsupport _).trans ((tsupport_iter ψ j).trans (closure_minimal hs hK.isClosed))
  rw [← l2_set_eq hK.measurableSet hc, mul_left_comm]
  refine le_trans (l2_bound (by positivity) hK.measure_ne_top (.of_forall (hb j hj))) ?_
  gcongr; unfold D; linarith

lemma Varies.mild (h : Varies d α r 0 Z) : Mild d α := by
  intro K hK ε hε
  obtain ⟨C,hC,h⟩ := h.sup hK hε
  refine ⟨⌈B Z⌉₊, C, hC, fun X hX ψ hψ hs R hR hb => ?_⟩
  simpa [L_zero] using h X hX 1 le_rfl ψ hψ hs R hR (by simpa)

private lemma tends_zero_aux {g : ℝ → ℂ} {a : ℝ} (ha : a < 0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ‖g X‖ ≤ C * X^(a+ε)) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := h (-a/2) (by linarith)
  rw [show a + -a/2 = -(-a/2) by ring] at h
  apply squeeze_zero_norm' ((eventually_ge_atTop 2).mono h)
  simpa using (tendsto_rpow_neg_atTop (show 0 < -a/2 by linarith)).const_mul C

lemma Varies.tends_zero (h : Varies d α r M Z) (ha : α < 1/2)
    (hf : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun X => L d r M X ψ) atTop (𝓝 0) := by
  let R := ∑ j ∈ Finset.range (⌈B Z⌉₊+1), l2 (iteratedDeriv j ψ)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => l2_nonneg
  apply tends_zero_aux (sub_neg.mpr ha)
  intro ε hε
  obtain ⟨C,_,h⟩ := h _ hs ε hε
  refine ⟨C*R, fun X hX => ?_⟩
  apply (h X hX 1 le_rfl ψ hf (subset_tsupport _) R hR ?_).trans
  · rw [one_rpow]; exact le_of_eq (by ring)
  · intro j hj; rw [one_pow, one_mul]
    exact Finset.single_le_sum (f := fun i => l2 (iteratedDeriv i ψ)) (fun _ _ => l2_nonneg)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))

lemma Rate.mean (h : Rate d α r M Z) (ha : α < r+1/2)
    (hf : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun X => test (fun n => (↑((n:ℝ)^(-r)) : ℂ) * d n) X ψ)
      atTop (𝓝 (M * ∫ t, ψ t)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simpa [L] using (h.rpow (-r) (by simp)).varies.tends_zero (by linarith) hf hs

private lemma witness :
    ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ t, ψ t) = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hr : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∫ t, f t) = 1 :=
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.integral_normed⟩
  obtain ⟨f,hf,hs,he⟩ := hr
  refine ⟨fun t => (f t : ℂ), Complex.ofRealCLM.contDiff.comp hf,
    hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero, ?_⟩
  rw [integral_complex_ofReal, he, Complex.ofReal_one]

lemma Rate.eq (h : Rate d α r M Z) {M' : ℂ} {Z' : ℝ} (h' : Rate d α r M' Z')
    (ha : α < r+1/2) : M = M' := by
  obtain ⟨ψ,hf,hs,he⟩ := witness
  simpa [he] using tendsto_nhds_unique (h.mean ha hf hs) (h'.mean ha hf hs)

lemma Rate.eq_zero (h : Rate d α r M Z) {s : ℝ} (hg : Growth d s) (hs : s < r)
    (ha : α < r+1/2) : M = 0 := by
  have h' := h.mono (le_max_left _ (s+1/2)) le_rfl
  exact h'.eq (.of_lower h'.r_nonneg h'.r_le h'.Z_nonneg
    (hg.mono (le_sub_iff_add_le.mpr (le_max_right ..)))) (max_lt ha (by linarith))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
