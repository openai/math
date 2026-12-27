module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Factor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Dedekind


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common

namespace BSDSpec.Trace.Pole

open Set Filter Transfer Log
open scoped Topology

public noncomputable section

lemma exists_zeta (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset (FPlace K)) : ∃ u, IsZeta (standard K).q S u := by
  exact exists_zeta_impl K S

variable {ι : Type} {q : ι → ℕ} {α : ℝ} {Λ : ι → Multiset ℂ} {j k : ℕ}

private lemma hp_nhds {a : ℝ} {s : ℂ} (hs : a < s.re) :
    ∀ᶠ z : ℂ in 𝓝 s, a < z.re :=
  Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)

private lemma pole_lt {s : ℂ} (ha : 0 ≤ α) (hs : α + 1 < s.re) :
    0 < (s - m α - 1).re := by
  have h : (m α : ℝ) ≤ α := by
    unfold m
    split
    · exact Nat.floor_le ha
    · simpa using ha
  simp; linarith

private lemma HasPole.le (ha : 0 ≤ α)
    (h : HasPole q Λ α j) (h' : HasPole q Λ α k) : j ≤ k := by
  by_contra! hl
  have hm : α - 1/2 < (m α : ℝ) := by
    have h1 := h.1 (by omega)
    rwa [m, _root_.ite_eq_left h1]
  obtain ⟨-,u,hu,pu⟩ := h
  obtain ⟨-,v,hv,pv⟩ := h'
  let S := {z : ℂ | α+1/2 < z.re}
  have hx : α + 1 < ((↑α : ℂ) + 2).re := by simp
  have he : EqOn u (fun z ↦ v z * (z - m α - 1)^(j-k)) S := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz ↦ (hu z hz).1)
      (fun z hz ↦ ((hv z hz).1).mul
        (((analyticAt_id.sub analyticAt_const).sub analyticAt_const).pow _))
      (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
      (show α + 1/2 < ((↑α : ℂ) + 2).re by linarith) ?_
    filter_upwards [hp_nhds hx] with z hz
    have hne : z - m α - 1 ≠ 0 := fun e ↦ by simpa [e] using pole_lt ha hz
    have h1 := (pu z hz).unique (pv z hz)
    rw [div_eq_div_iff (pow_ne_zero _ hne) (pow_ne_zero _ hne)] at h1
    apply mul_right_cancel₀ (pow_ne_zero k hne)
    simpa [mul_assoc, ← pow_add, Nat.sub_add_cancel hl.le] using h1
  have hm' : (m α : ℂ) + 1 ∈ S := by simp [S]; linarith
  exact (hu _ hm').2 (by simpa [zero_pow (show j-k ≠ 0 by omega)] using he hm')

lemma HasPole.unique (h : HasPole q Λ α j) (h' : HasPole q Λ α k) (ha : 0 ≤ α) : j = k :=
  le_antisymm (h.le ha h') (h'.le ha h)

private lemma log_exp_near {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) :
    ∀ᶠ w in 𝓝 z, Complex.log (Complex.exp (f w) / Complex.exp (f z)) = f w - f z := by
  have ht : ContinuousAt (fun w ↦ (f w - f z).im) z :=
    Complex.continuous_im.continuousAt.comp (hf.sub continuousAt_const)
  filter_upwards [ht.eventually
    (isOpen_Ioo.mem_nhds (show (f z - f z).im ∈ Ioo (-Real.pi) Real.pi by simp [Real.pi_pos]))]
    with w hw
  rw [← Complex.exp_sub, Complex.log_exp hw.1 hw.2.le]

private lemma continue_log {a b : ℝ} (hab : a ≤ b) {u f : ℂ → ℂ}
    (hu : ∀ z : ℂ, a < z.re → AnalyticAt ℂ u z ∧ u z ≠ 0)
    (hf : ∀ z : ℂ, b < z.re → AnalyticAt ℂ f z ∧ Complex.exp (f z) = u z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | a < z.re} ∧ EqOn g f {z | b < z.re} := by
  let S := {z : ℂ | a < z.re}
  let z₀ : ℂ := (b:ℂ)+1
  have hx : b < z₀.re := by simp [z₀]
  have hy : z₀ ∈ S := hab.trans_lt hx
  have : ContractibleSpace S :=
    (convex_halfSpace_gt Complex.reCLM.isLinear a).contractibleSpace ⟨_,hy⟩
  obtain ⟨g,hg,e⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := S)
    (show SimplyConnectedSpace S from inferInstance) (isOpen_lt continuous_const Complex.continuous_re)
    (show ContinuousOn u S from fun z hz ↦ (hu z hz).1.continuousAt.continuousWithinAt)
    (by rintro ⟨z,hz,he⟩; exact (hu z hz).2 he)
  have he (z : ℂ) (hz : z ∈ S) : Complex.exp (g z) = u z := e hz
  have hc (z : ℂ) (hz : z ∈ S) := hg.continuousAt (show S ∈ 𝓝 z from hp_nhds hz)
  have ha : AnalyticOnNhd ℂ (fun z ↦ g z - g z₀ + f z₀) S := by
    intro z hz
    refine AnalyticAt.add (AnalyticAt.sub ?_ analyticAt_const) analyticAt_const
    suffices h : AnalyticAt ℂ (fun w ↦ Complex.log (u w / u z) + g z) z by
      refine h.congr ?_
      filter_upwards [hp_nhds hz, log_exp_near (hc z hz)] with w hw eq
      rw [he _ hw, he _ hz] at eq
      simpa using congrArg (· + g z) eq
    exact (((hu z hz).1.div analyticAt_const (hu z hz).2).clog
      (by simp [(hu z hz).2])).add analyticAt_const
  refine ⟨_, ha, AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (ha.mono fun _ hz ↦ hab.trans_lt hz) (fun z hz ↦ (hf z hz).1)
    (convex_halfSpace_gt Complex.reCLM.isLinear b).isPreconnected hx ?_⟩
  filter_upwards [hp_nhds hx, log_exp_near (hc z₀ hy), log_exp_near (hf z₀ hx).1.continuousAt]
    with z hz h1 h2
  rw [← h1, he z (hab.trans_lt hz), he z₀ hy, ← (hf z hz).2, ← (hf z₀ hx).2, h2,
    sub_add_cancel]

private lemma HasPole.extends_log [Euler.Base ι] (p : HasPole Euler.q Λ α j)
    (ha : 0 ≤ α) (h : Valid Euler.q Λ α) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {s | α+1/2 < s.re} ∧
      EqOn g (fun s ↦ (euler Λ).logL s + j * Complex.log (s - m α - 1)) {s | α+1 < s.re} := by
  obtain ⟨-,u,hu,e⟩ := p
  apply continue_log (by linarith) hu
  intro s hs
  have hz := pole_lt ha hs
  have hn : s - m α - 1 ≠ 0 := fun hz' ↦ by simp [hz'] at hz
  refine ⟨(h.good.analyticAt_logL hs).add (analyticAt_const.mul
    (((analyticAt_id.sub analyticAt_const).sub analyticAt_const).clog (.inl hz))), ?_⟩
  rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hn,
    (h.hasProd hs).unique (e s hs), div_mul_cancel₀ _ (pow_ne_zero _ hn)]

section

variable (K : Type) [Field K] [NumberField K] [Places K]

/-- Dedekind zeta Euler logarithm, all finite places. -/
@[expose] def logZeta : ℂ → ℂ :=
  (euler (fun _ : FPlace K ↦ {1})).logL

lemma logZeta_correction :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {z | -1/2 < z.re} ∧
      ∀ z : ℂ, 0 < z.re → logZeta K (1+z) = h z - Complex.log z := by
  let R : FPlace K → Multiset ℂ := fun _ ↦ {1}
  have h : Valid Euler.q R 0 := ⟨⟨1, by simp [R]⟩, by simp [R]⟩
  have hm : m 0 = 0 := by simp [m]
  have p : HasPole Euler.q R 0 1 := by
    obtain ⟨u,hu,e⟩ := exists_zeta K ∅
    change ∀ s : ℂ, _ → HasProd (fun v : FPlace K ↦ zeta Euler.q ∅ v s) _ at e
    refine ⟨by norm_num [Active], u, by simpa using hu, ?_⟩
    simpa [R, hm, zeta, factor] using e
  obtain ⟨g,hg,e⟩ := p.extends_log le_rfl h
  refine ⟨fun z ↦ g (1+z), fun z (hz : -1/2 < z.re) ↦
    (hg _ (show _ < (1+z).re by simp; linarith)).comp (analyticAt_const.add analyticAt_id),
    fun z hz ↦ ?_⟩
  dsimp only
  rw [e (show _ < (1+z).re by simpa)]
  simp [logZeta, hm, R]

end

lemma HasPole.first {K : Type} [Field K] [NumberField K] [Places K]
    {Λ : FPlace K → Multiset ℂ} {c : FPlace K → ℂ}
    (p : HasPole FPlace.q Λ 1 j)
    (h : Valid FPlace.q Λ 1)
    (hc : ∀ᶠ v in cofinite, c v = (Λ v).sum) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | -1/2 < z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun v ↦ c v * (v.q : ℂ)^(-(2+z))) (g z + j * logZeta K (1+z)) := by
  change Valid Euler.q Λ 1 at h
  obtain ⟨f,hf,e⟩ := (show HasPole Euler.q Λ 1 j from p).extends_log zero_le_one h
  obtain ⟨u,hu,eu⟩ := logZeta_correction K
  let S := (eventually_cofinite.mp hc).toFinset
  let d (v : FPlace K) (z : ℂ) := (c v - (Λ v).sum) * (Euler.q v : ℂ)^(-(2+z))
  refine ⟨fun z ↦ (f (2+z) - tail Λ (2+z)) - j * u z + ∑ v ∈ S, d v z,
    fun z (hz : -1/2 < z.re) ↦ ?_, fun z hz ↦ ?_⟩
  · have hx : 1+1/2 < (2+z).re := by simpa using (show 1+1/2 < 2+z.re by linarith)
    refine ((((hf _ hx).sub (h.tail_analytic _ hx)).comp (analyticAt_const.add analyticAt_id)).sub
      (analyticAt_const.mul (hu _ hz))).add ?_
    apply Finset.analyticAt_fun_sum
    intro v _
    simp_rw [d, Euler.q_cpow]
    exact analyticAt_const.mul (analyticAt_const.mul
      (analyticAt_const.add analyticAt_id).neg).cexp
  · have hx : 1+1 < (2+z).re := by simp; linarith
    have hm : m 1 = 1 := by norm_num [m, Active]
    have hd : HasSum (fun v ↦ d v z) (∑ v ∈ S, d v z) := by
      refine hasSum_sum_of_ne_finset_zero fun v hv ↦ ?_
      have : c v = (Λ v).sum := by simpa [S] using hv
      simp [d, this]
    convert (h.hasSum_first hx).add hd using 1
    · funext v
      change c v * (Euler.q v : ℂ)^(-(2+z)) = _
      dsimp [d]; ring
    · dsimp only
      rw [e hx, hm, eu z hz, Nat.cast_one]
      ring_nf

end
end BSDSpec.Trace.Pole

end OAI.NumberTheory.BirchSwinnertonDyer
