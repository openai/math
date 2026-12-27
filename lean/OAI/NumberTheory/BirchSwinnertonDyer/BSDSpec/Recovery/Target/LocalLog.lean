module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Q

/-!
Pointwise facts from a target's spectrum. The normalized harmonic
remainder is the real part of a local holomorphic primitive; the
log-derivative decomposition uses that same primitive.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target

open Set Metric Filter
open scoped Topology

open BSD.P3.Potential BSD.P5.Behavior InnerProductSpace

variable (T : Target)

private lemma at_point (z : ℂ) :
    AtomicAt T.v z ∧ residue T.v z = T.m z ∧ regular T.v z = T.v z := by
  obtain ⟨g,hg,he,h⟩ := T.spectrum.singularities z
  rw [← he]
  exact AtomicAt.of_model hg h

private lemma all_atomic : AtomicOn T.v univ := fun z _ => (T.at_point z).1

private lemma res_eq : residue T.v = T.m := funext fun z => (T.at_point z).2.1

private lemma reg_eq : regular T.v = T.v := funext fun z => (T.at_point z).2.2

private lemma ps_eq : T.poles = Function.support (residue T.v) := by
  rw [T.res_eq]
  exact T.spectrum.support

lemma mem_poles {z : ℂ} : z ∈ T.poles ↔ T.m z ≠ 0 := by rw [T.ps_eq,T.res_eq]; rfl

lemma poles_compact {s : Set ℂ} (hs : IsCompact s) : (s ∩ T.poles).Finite := by
  rw [T.ps_eq]
  exact T.all_atomic.finite_residues hs (subset_univ _)

lemma eventually_poles (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ∉ T.poles := by
  simpa [T.res_eq,T.mem_poles] using (T.at_point z).1.eventually_residue

lemma poles_closed : IsClosed T.poles := by
  rw [T.ps_eq, ← isOpen_compl_iff]
  simpa only [Set.sdiff_eq, univ_inter] using T.all_atomic.open_sdiff_support isOpen_univ

lemma harmonic_reg (z : ℂ) :
    HarmonicAt (fun w => T.v w - T.m z * Real.log ‖w - z‖) z := by
  simpa [T.reg_eq,T.res_eq] using (T.at_point z).1.harmonic_regular_sub

lemma local_log (z : ℂ) :
    ∃ f, AnalyticAt ℂ f z ∧ f z = (T.v z : ℂ) ∧
      (∀ᶠ w in 𝓝 z, (f w).re = T.v w - T.m z * Real.log ‖w-z‖) ∧
      (∀ᶠ w in 𝓝[≠] z, T.Q w = (T.m z:ℂ)/(w-z) + deriv f w) := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (T.harmonic_reg z).eventually
  obtain ⟨g,hg,he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun _ hw => h hw)
  have hz := mem_ball_self (x := z) hR
  let f (w) := g w - g z + T.v z
  have hf : AnalyticOnNhd ℂ f (ball z R) :=
    fun _ hw => ((hg _ hw).sub analyticAt_const).add analyticAt_const
  have hf' : EqOn (fun w => (f w).re) (fun w => T.v w - T.m z * Real.log ‖w - z‖)
      (ball z R) := by
    intro w hw
    have Ew : (g w).re = _ := he hw
    have Ez : (g z).re = _ := he hz
    simp [f,Ew,Ez]
  refine ⟨f,hf _ hz,by simp [f],(isOpen_ball.eventually_mem hz).mono (fun _ hw => hf' hw),?_⟩
  filter_upwards [T.eventually_poles z, nhdsWithin_le_nhds (ball_mem_nhds z hR),
    self_mem_nhdsWithin] with w hw hw' hne
  have hlog : HarmonicAt (fun v => Real.log ‖v-z‖) w :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hne)
  have hreal : HarmonicAt (fun v => (f v).re) w := (hf w hw').harmonicAt_re
  have heq : T.v =ᶠ[𝓝 w] T.m z • (fun v => Real.log ‖v-z‖) + (fun v => (f v).re) := by
    filter_upwards [isOpen_ball.eventually_mem hw'] with v hv
    have Ev : (f v).re = _ := hf' hv
    simp [Ev]
  rw [show T.Q w = twPartial T.v w from T.spectrum.wirtinger _ hw, twPartial_congr heq,
    twPartial_add hlog.const_smul hreal, twPartial_smul hlog, twPartial_log_norm_sub hne,
    twPartial_eq_deriv (hf _ hw').differentiableAt.hasDerivAt, mul_one_div]

lemma reg (z : ℂ) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧
      ∀ᶠ w in 𝓝[≠] z, T.Q w = (T.m z:ℂ)/(w-z) + f w := by
  obtain ⟨f,hf,_,_,h⟩ := T.local_log z
  exact ⟨_,hf.deriv,h⟩

lemma hasFDerivAt {z : ℂ} (hz : z ∉ T.poles) :
    HasFDerivAt T.v (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (T.Q z))) z := by
  have hd := (T.spectrum.harmonic z hz).1.differentiableAt two_ne_zero
  suffices Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (T.Q z)) = fderiv ℝ T.v z by
    rw [this]; exact hd.hasFDerivAt
  rw [T.spectrum.wirtinger _ hz]
  ext x
  rw [show x = x.re • (1 : ℂ) + x.im • Complex.I by simp [Complex.real_smul]]
  simp only [map_add, map_smul]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target
