module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import Mathlib.Analysis.Meromorphic.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The optional reflected completion

Compares marks with its divisor plus the gamma strings. Does not need the
explicit formula or nonvanishing theorem yet. Also supplies existence
in dimension 1 over ℚ from modularity (via the Taylor framework).
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Complex Filter Set
open scoped Topology

private theorem ident {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h : ∀ z : ℂ, 1/2 < z.re → f z = g z) (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  suffices meromorphicOrderAt (f - g) z = ⊤ by
    simpa [EventuallyEq, sub_eq_zero] using meromorphicOrderAt_eq_top_iff.mp this
  by_contra ho
  have hp := (hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ z) (mem_univ 1) ho
  apply hp
  rw [meromorphicOrderAt_eq_top_iff]
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1/2 : ℝ) < (1 : ℂ).re by norm_num))] with w hw
  exact sub_eq_zero.mpr (h _ hw)

theorem sonarLogDeriv_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    logDeriv f z = logDeriv g z := by
  rw [logDeriv_apply, logDeriv_apply, h.eq_of_nhds, h.deriv_eq]

private theorem residue {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) {n : ℤ}
    (ho : meromorphicOrderAt f z = (n : WithTop ℤ)) :
    Tendsto (fun w => (w-z)*logDeriv f w) (𝓝[≠] z) (𝓝 (n : ℂ)) := by
  obtain ⟨g, hg, hg0, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
  have tc : ContinuousAt (fun w => n + (w-z)*logDeriv g w) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.div hg.continuousAt hg0))
  have t := tc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  rw [sub_self, zero_mul, add_zero] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsNE_eventually_nhds_iff.mpr he,
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hg0)]
    with w hw hw' gw gw0
  have hn : w-z ≠ 0 := sub_ne_zero.mpr hw
  rw [sonarLogDeriv_congr (g := fun w => (w-z)^n*g w) hw',
    logDeriv_fun_mul (f := fun w => (w-z)^n) w (zpow_ne_zero _ hn) gw0
      ((differentiableAt_id.sub_const _).zpow (Or.inl hn)) gw.differentiableAt,
    logDeriv_fun_zpow (by fun_prop)]
  simp [logDeriv_apply]
  field_simp

private theorem order_gamma_neg (n : ℕ) :
    meromorphicOrderAt Gamma (-n) = -1 := by
  have recu (z : ℂ) :
      meromorphicOrderAt Gamma z =
        meromorphicOrderAt Gamma (z+1) - meromorphicOrderAt id z := by
    have he : Gamma =ᶠ[𝓝[≠] z] (Gamma ∘ (·+1)) / id := by
      have h : ∀ᶠ w in 𝓝[≠] z, w ≠ 0 := by
        rcases eq_or_ne z 0 with rfl | hz
        · exact self_mem_nhdsWithin
        · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hz)
      filter_upwards [h] with w hw
      simp [Gamma_add_one _ hw, hw]
    have ha : AnalyticAt ℂ (·+1) z := analyticAt_id.add analyticAt_const
    rw [meromorphicOrderAt_congr he, meromorphicOrderAt_div
      ((Meromorphic.Gamma _).comp_analyticAt ha) analyticAt_id.meromorphicAt,
      meromorphicOrderAt_comp_of_deriv_ne_zero ha (by simp)]
  induction n with
  | zero =>
    have h : meromorphicOrderAt Gamma 1 = 0 :=
      (MeromorphicNFOn.Gamma (mem_univ _)).meromorphicOrderAt_eq_zero_iff.mpr (by simp)
    simpa [h, sub_eq_add_neg] using recu 0
  | succ n ih =>
    have ha : meromorphicOrderAt id (-(n.succ : ℂ)) = 0 := by
      rw [analyticAt_id.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr]
      · rfl
      · right
        simpa only [id_eq, Ne, neg_eq_zero] using show (n.succ : ℂ) ≠ 0 by
          exact_mod_cast n.succ_ne_zero
    rw [recu, ha, show -(n.succ : ℂ)+1 = -n by push_cast; ring, ih, sub_zero]

open scoped Classical

private theorem cpow_analytic {a : ℝ} (ha : 0 < a) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => (a:ℂ)^w) z := by
  simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
  exact (analyticAt_const.mul analyticAt_id).cexp

private theorem cpow_ne {a : ℝ} (ha : 0 < a) (z : ℂ) : (a:ℂ)^z ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ha.ne'))

variable {N N' : ℝ}

private theorem gamma_right (h : 0 < N) (d : ℕ) {z : ℂ} (hz : 1/2 < z.re) :
    gammaFactor N d z ≠ 0 :=
  mul_ne_zero (cpow_ne (by positivity) z)
    (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by simp; linarith)))

private theorem gamma_order (h : 0 < N) (d : ℕ) (z : ℂ) :
    MeromorphicAt (gammaFactor N d) z ∧
    meromorphicOrderAt (gammaFactor N d) z =
      -↑(if ∃ n : ℕ, z = -(n+1 : ℂ) then d else 0) := by
  let a := Real.sqrt N / (2*Real.pi)^d
  have ha : 0 < a := by unfold a; positivity
  have ah : AnalyticAt ℂ (1+·) z := analyticAt_const.add analyticAt_id
  have m := (Meromorphic.Gamma _).comp_analyticAt ah
  refine ⟨(cpow_analytic ha _).meromorphicAt.mul (m.pow d), ?_⟩
  change meromorphicOrderAt ((fun w : ℂ => (a:ℂ)^w) * (Gamma ∘ (1+·))^d) z = _
  rw [meromorphicOrderAt_mul_of_ne_zero (cpow_analytic ha z) (cpow_ne ha z),
    meromorphicOrderAt_pow m, meromorphicOrderAt_comp_of_deriv_ne_zero ah (by simp)]
  split
  · next h =>
      obtain ⟨n, rfl⟩ := h
      rw [show (1:ℂ) + -(n+1) = -n by ring, order_gamma_neg]
      exact (WithTop.coe_mul (d:ℤ) (-1)).symm.trans
        (congrArg (fun t : ℤ => (t : WithTop ℤ)) (mul_neg_one _))
  · next h =>
      have hne : Gamma (1+z) ≠ 0 :=
        Gamma_ne_zero fun n he => h ⟨n, by linear_combination he⟩
      rw [(MeromorphicNFOn.Gamma (mem_univ _)).meromorphicOrderAt_eq_zero_iff.mpr hne]
      simp

variable {K : Type} [Field K] [NumberField K] {A : Points K}
variable {Λ Λ' : ℂ → ℂ} {m : ℂ → ℝ}

private theorem finite_order (hA : A.IsAV) (h : Completion A N Λ) (z : ℂ) :
    meromorphicOrderAt Λ z ≠ ⊤ := by
  apply h.meromorphic.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 1) (mem_univ z)
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h.meromorphic _)).mpr
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1/2 : ℝ) < (1 : ℂ).re by norm_num))] with w hw
  change 1/2 < w.re at hw
  rw [h.match_L _ hw]
  apply mul_ne_zero (gamma_right h.pos _ hw)
  obtain ⟨hf, hs, -⟩ := hA.eulerOk.converges _ hA.isEuler (1+w) (by simp; linarith)
  simpa [EulerProduct.L] using tprod_one_add_ne_zero_of_summable (by simpa) hs

private theorem reflects_ne (hA : A.IsAV) (h : Completion A N Λ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ z, Λ =ᶠ[𝓝[≠] z] (fun w => ε * Λ (-w)) := by
  obtain ⟨ε, he⟩ := h.reflection
  refine ⟨ε, ?_, he⟩
  rintro rfl
  exact finite_order hA h 0
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa [EventuallyEq] using he 0))

theorem order_reflected (hA : A.IsAV) (h : Completion A N Λ) (z : ℂ) :
    meromorphicOrderAt Λ z = meromorphicOrderAt Λ (-z) := by
  obtain ⟨ε, he, hε⟩ := reflects_ne hA h
  rw [meromorphicOrderAt_congr (hε z)]
  change meromorphicOrderAt ((fun _ => ε) * (Λ ∘ (-·))) z = _
  rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const he,
    meromorphicOrderAt_comp_of_deriv_ne_zero (g := (-·)) analyticAt_id.neg (by simp)]

theorem order_mark (hA : A.IsAV) (h : Completion A N Λ) (hm : Marks A.euler m)
    (z : ℂ) : ∃ k : ℤ, meromorphicOrderAt Λ z = (k : WithTop ℤ) ∧
      m z = k + if ∃ n : ℕ, z = -(n+1 : ℂ) then (gammaDegree A : ℝ) else 0 := by
  let d := gammaDegree A
  let G := gammaFactor N d
  let f := Λ / G
  have hg (w : ℂ) := gamma_order h.pos d w
  have hf : Meromorphic f := fun w => (h.meromorphic w).div (hg w).1
  obtain ⟨Q, hQ, hQ', hx⟩ := hm
  have match_log (w : ℂ) (hw : 1/2 < w.re) : Q w = logDeriv f w := by
    rw [hQ' hw]
    apply sonarLogDeriv_congr
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with w hw
    change _ = Λ w / G w
    rw [h.match_L _ hw, mul_div_cancel_left₀ _ (gamma_right h.pos _ hw)]
  have he := ident hQ hf.logDeriv match_log z
  let k := (meromorphicOrderAt Λ z).untop (finite_order hA h z)
  have hk : meromorphicOrderAt Λ z = (k : WithTop ℤ) := (WithTop.coe_untop _ _).symm
  let j := if ∃ n : ℕ, z = -(n+1 : ℂ) then d else 0
  have ho : meromorphicOrderAt f z = ((k + j : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_div (h.meromorphic _) (hg z).1, hk, (hg z).2]
    exact congrArg (fun a : ℤ => (a : WithTop ℤ)) (sub_neg_eq_add k (j:ℤ))
  refine ⟨k, hk, ?_⟩
  have hmz : (m z : ℂ) = ((k+j : ℤ) : ℂ) := by
    refine tendsto_nhds_unique (hx z) ((residue (hf z) ho).congr' ?_)
    filter_upwards [he] with w hw using congrArg ((w-z)*·) hw.symm
  simpa [j, d, apply_ite re] using congrArg re hmz

theorem order_right (hA : A.IsAV) (h : Completion A N Λ) (hm : Marks A.euler m)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ∃ k : ℤ, meromorphicOrderAt Λ z = ↑k ∧ m z = k := by
  have hn : ¬∃ n : ℕ, z = -(n+1 : ℂ) := by
    rintro ⟨n, rfl⟩
    simp at hz
    linarith
  simpa only [_root_.ite_eq_right hn, add_zero] using order_mark hA h hm z

theorem order_line (hA : A.IsAV) (h : Completion A N Λ) (hm : Marks A.euler m)
    {z : ℂ} (hz : z.re = 0) :
    ∃ k : ℤ, meromorphicOrderAt Λ z = ↑k ∧ m z = k :=
  order_right hA h hm hz.ge

theorem unique_completion (hA : A.IsAV) (h : Completion A N Λ) (h' : Completion A N' Λ') :
    N = N' ∧ ∀ z, Λ =ᶠ[𝓝[≠] z] Λ' := by
  let a := Real.sqrt N / Real.sqrt N'
  have sq := Real.sqrt_pos.2 h.pos
  have sq' := Real.sqrt_pos.2 h'.pos
  have ha : 0 < a := div_pos sq sq'
  let b (z : ℂ) := (a:ℂ)^z
  have hc (z : ℂ) : AnalyticAt ℂ b z := cpow_analytic ha z
  have he : ∀ z, Λ =ᶠ[𝓝[≠] z] b * Λ' := by
    apply ident h.meromorphic (Meromorphic.mul (fun z => (hc z).meromorphicAt) h'.meromorphic)
    intro z hz
    have he : √N / (2*Real.pi)^gammaDegree A = a * (√N' / (2*Real.pi)^gammaDegree A) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ sq'.ne']
    rw [Pi.mul_apply, h.match_L _ hz, h'.match_L _ hz, gammaFactor, gammaFactor,
      he, ofReal_mul, mul_cpow_ofReal_nonneg ha.le (by positivity)]
    simp only [b, mul_assoc]
  obtain ⟨ε, hε, fe⟩ := reflects_ne hA h
  obtain ⟨ε', -, fe'⟩ := reflects_ne hA h'
  have key (z : ℂ) : ε * b (-z) = ε' * b z := by
    have t : Tendsto (fun w => -w) (𝓝[≠] z) (𝓝[≠] (-z)) :=
      continuousAt_id.neg.continuousWithinAt.tendsto_nhdsWithin (by
        intro w h he; exact h (neg_injective (show -w = -z from he)))
    have nn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (h'.meromorphic _)).mp (finite_order hA h' (-z))
    have k : (fun w => ε * b (-w)) =ᶠ[𝓝[≠] z] (fun w => ε' * b w) := by
      filter_upwards [he z, fe z, fe' z, t.eventually (he _), t.eventually nn]
        with w h1 h2 h3 h4 h5
      apply mul_right_cancel₀ h5
      rw [h2, h4, Pi.mul_apply, Pi.mul_apply, h3] at h1
      linear_combination h1
    exact ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (continuousAt_const.mul ((hc _).continuousAt.comp continuousAt_id.neg))
      (continuousAt_const.mul (hc _).continuousAt)).mp k).eq_of_nhds
  have ee : ε = ε' := by simpa [b] using key 0
  subst ε'
  have ea : a⁻¹ = a := by
    have h1 := mul_left_cancel₀ hε (key 1)
    exact_mod_cast (show (a:ℂ)⁻¹ = a by simpa [b, cpow_neg] using h1)
  have ea' := inv_mul_cancel₀ ha.ne'
  rw [ea] at ea'
  have one : a = 1 := by nlinarith
  refine ⟨(Real.sqrt_inj h.pos.le h'.pos.le).mp ((div_eq_one_iff_eq sq'.ne').mp one), ?_⟩
  intro z
  simpa [EventuallyEq, b, one] using he z

theorem level_unique (hA : A.IsAV) (h : HasLevel A N) (h' : HasLevel A N') : N = N' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact (unique_completion hA h h').1

open Common

theorem exists_curve {A : Points ℚ} (hA : A.IsAV) (hd : A.dim = 1) :
    ∃ E : EC ℚ, A = E.spec :=
  ⟨⟨hA.av, hA.av.spec_dim.symm.trans hd⟩, rfl⟩

open P6.Three89.Split

theorem differentiable_page (E : EC ℚ) : Differentiable ℂ E.page.G := by
  rw [E.page_G]
  exact diff_G E

theorem completion_page (E : EC ℚ) :
    Completion E.spec E.conductor E.page.G where
  pos := by exact_mod_cast E.conductor_pos
  meromorphic z := ((differentiable_page E).analyticAt z).meromorphicAt
  match_L z hz := by
    rw [E.page_G, G_eq _ (by simp; linarith),
      E.entireL_eq_L (by simp; linarith),
      E.spec_isAV.isEuler.L_eq E.toAV, gammaDegree,
      E.toAV.spec_dim, E.dim_eq_one, Module.finrank_self]
    simp only [gammaFactor, mul_one, pow_one]
    rfl
  reflection := by
    refine ⟨E.page.ε, fun _ => Eventually.of_forall fun w => ?_⟩
    simpa only [neg_neg] using E.page_reflection (-w)

theorem completion_elliptic {A : Points ℚ} (hA : A.IsAV) (hd : A.dim = 1) :
    ∃ (n : ℕ) (Λ : ℂ → ℂ), Completion A n Λ ∧ Differentiable ℂ Λ := by
  obtain ⟨E, rfl⟩ := exists_curve hA hd
  exact ⟨E.conductor, E.page.G, completion_page E, differentiable_page E⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
