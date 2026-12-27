module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open BSD.Common Filter Set Topology Complex

private theorem strip : ∀ᶠ z : ℂ in 𝓝 0, log (exp z) = z := by
  filter_upwards [continuous_im.continuousAt (x := 0) (Ioo_mem_nhds
    (by simpa using Real.pi_pos : -Real.pi < (0:ℂ).im)
    (by simpa using Real.pi_pos : (0:ℂ).im < Real.pi))] with z hz
  exact log_exp hz.1 hz.2.le

/-- Uniqueness of a log branch on a right half-plane when the difference
tends to zero along some (nontrivial) filter. -/
theorem eq_of_exp_eq {a : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | a < z.re})
    (hg : AnalyticOnNhd ℂ g {z | a < z.re})
    (h : ∀ z : ℂ, a < z.re → exp (f z) = exp (g z))
    {l : Filter ℂ} [l.NeBot] (hl : ∀ᶠ z in l, a < z.re)
    (hlim : Tendsto (fun z => f z - g z) l (𝓝 0)) :
    EqOn f g {z | a < z.re} := by
  obtain ⟨z, hz, hmem⟩ := (hl.and (hlim.eventually (eventually_eventually_nhds.mpr strip))).exists
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_gt reCLM.isLinear a).isPreconnected hz ?_
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hz),
    ((hf z hz).continuousAt.sub (hg z hz).continuousAt).eventually hmem] with y hy he
  simp only [Pi.sub_apply] at he
  apply sub_eq_zero.mp
  rw [← he, exp_sub, h y hy, div_self (exp_ne_zero _), log_one]

private theorem exists_log {U : Set ℂ} (ho : IsOpen U) (hs : IsSimplyConnected U)
    {u : ℂ → ℂ} (hu : ∀ z ∈ U, AnalyticAt ℂ u z ∧ u z ≠ 0) {x t : ℂ}
    (hx : x ∈ U) (ht : exp t = u x) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ EqOn (exp ∘ g) u U ∧ g x = t := by
  obtain ⟨g, cg, eg⟩ := exists_continuousOn_eqOn_exp_comp hs ho
    (fun z hz => (hu z hz).1.continuousAt.continuousWithinAt)
    (by rintro ⟨z, hz, h⟩; exact (hu z hz).2 h)
  change ∀ ⦃z⦄, z ∈ U → exp (g z) = u z at eg
  have ag : AnalyticOnNhd ℂ g U := by
    intro z hz
    obtain ⟨au, nz⟩ := hu z hz
    refine (((au.fun_div (g := fun _ => u z) analyticAt_const nz).clog
      (by simp [nz])).fun_add (analyticAt_const (v := g z))).congr ?_
    have tend : Tendsto (fun y => g y - g z) (𝓝 z) (𝓝 0) := by
      simpa using (cg.continuousAt (ho.mem_nhds hz)).tendsto.sub_const (g z)
    filter_upwards [ho.mem_nhds hz, tend.eventually strip] with y hy he
    rw [← eg hy, ← eg hz, ← exp_sub, he, sub_add_cancel]
  refine ⟨fun z => g z + (t - g x), fun z hz => (ag z hz).fun_add analyticAt_const,
    fun z hz => ?_, by simp⟩
  dsimp
  rw [exp_add, exp_sub, ht, ← eg hx, div_self (exp_ne_zero _), mul_one, eg hz]

private theorem exists_log_right {u : ℂ → ℂ}
    (hu : ∀ z : ℂ, 0 < z.re ∨ z = 0 → AnalyticAt ℂ u z ∧ u z ≠ 0)
    {t : ℂ} (ht : exp t = u 1) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | 0 < z.re ∨ z = 0} ∧
      EqOn (exp ∘ g) u {z | 0 < z.re ∨ z = 0} ∧ g 1 = t := by
  obtain ⟨a, n⟩ := hu 0 (.inr rfl)
  obtain ⟨r, rp, hr⟩ := Metric.eventually_nhds_iff.mp
    (a.eventually_analyticAt.and (a.continuousAt.eventually_ne n))
  let U := {z : ℂ | 0 < z.re ∨ z = 0} ∪ Metric.ball 0 r
  have m0 := Metric.mem_ball_self (x := (0:ℂ)) rp
  have := (HasLead.starConvex.union ((convex_ball _ _).starConvex m0)).contractibleSpace
    ⟨0, .inr m0⟩
  have hs : IsSimplyConnected U := by unfold IsSimplyConnected U; infer_instance
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro z ((hz|rfl)|hz)
    · exact (continuous_re.continuousAt.eventually (lt_mem_nhds hz)).mono
        (fun _ hy => .inl (.inl hy))
    · exact mem_of_superset (Metric.isOpen_ball.mem_nhds m0) subset_union_right
    · exact mem_of_superset (Metric.isOpen_ball.mem_nhds hz) subset_union_right
  obtain ⟨g, ag, eg, gt⟩ := exists_log ho hs
    (fun z hz => hz.elim (hu z) (fun h => hr h)) (.inl (.inl (by simp))) ht
  exact ⟨g, fun z hz => ag z (.inl hz), fun z hz => eg (.inl hz), gt⟩

private theorem real_zero {g : ℂ → ℂ}
    (ag : AnalyticOnNhd ℂ g {z | 0 < z.re ∨ z = 0})
    (h : ∀ x : ℝ, 1/2 < x → (g x).im = 0) :
    (g 0).im = 0 := by
  simpa using HasLead.real_continuation ag h le_rfl

/-- Logarithmic version of HasLead: continuation after removing m*log, value c. -/
def LogLead (L : ℂ → ℂ) (m c : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {z | 0 < z.re ∨ z = 0} ∧
    (∀ z : ℂ, 1/2 < z.re → L z = m * log z + g z) ∧ g 0 = c

theorem LogLead.of_hasLead {F L : ℂ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasLead F m c)
    (aL : AnalyticOnNhd ℂ L {z | 1/2 < z.re})
    (eL : ∀ z : ℂ, 1/2 < z.re → exp (L z) = F z)
    (rL : ∀ x : ℝ, 1/2 < x → (L x).im = 0) :
    LogLead L m (log c) := by
  obtain ⟨u, au, eu, rfl⟩ := h
  have h1 : 1/2 < (1:ℂ).re := by norm_num
  obtain ⟨g, ag, eg, g1⟩ := exists_log_right au (t := L 1) (by rw [eL 1 h1, eu 1 h1]; simp)
  let l := fun z => (m:ℂ) * log z + g z
  have al : AnalyticOnNhd ℂ l {z | 1/2 < z.re} := by
    intro z hz
    have hp : 0 < z.re := lt_trans (by norm_num) hz
    exact (analyticAt_const.fun_mul (analyticAt_id.clog (.inl hp))).fun_add (ag z (.inl hp))
  have e : EqOn L l {z | 1/2 < z.re} := by
    refine eq_of_exp_eq aL al (fun z hz => ?_)
      (continuous_re.continuousAt.eventually (lt_mem_nhds h1)) ?_
    · have eg' : exp (g z) = u z := eg (.inl (by linarith))
      rw [eL z hz, eu z hz]
      unfold l
      rw [exp_add, exp_int_mul, eg', exp_log (by rintro rfl; norm_num at hz)]
    · simpa [l, g1] using ((aL 1 h1).fun_sub (al 1 h1)).continuousAt.tendsto
  refine ⟨g, ag, fun _ hz => e hz, ?_⟩
  have r : (g 0).im = 0 := real_zero ag (by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have := rL x hx
    rw [e (show 1/2 < (x:ℂ).re from hx)] at this
    simpa [l, ← ofReal_log hx0] using this)
  rw [← show exp (g 0) = u 0 from eg (.inr rfl), log_exp]
  · simpa [r] using Real.pi_pos
  · simpa [r] using Real.pi_pos.le

theorem transfer {ι : Type*} [Fintype ι]
    {F : ℂ → ℂ} {L : ι → ℂ → ℂ} {m : ℤ} {r : ι → ℕ} {c : ι → ℝ} (b : ι → ℚ)
    (hc : ∀ i, 0 < c i) (hL : ∀ i, LogLead (L i) (r i) (log (c i)))
    (hm : (m:ℂ) = ∑ i, (b i : ℂ) * (r i : ℂ))
    (h : ∀ z : ℂ, 1/2 < z.re → F z = exp (∑ i, (b i : ℂ) * L i z)) :
    HasLead F m (ofReal (∏ i, c i ^ (b i : ℝ))) := by
  choose g ag eg vg using hL
  refine ⟨fun z => exp (∑ i, (b i : ℂ) * g i z),
    fun z hz => ⟨?_, exp_ne_zero _⟩, fun z hz => ?_, ?_⟩
  · have : ∀ i, AnalyticAt ℂ (g i) z := fun i => ag i z hz
    fun_prop
  · dsimp
    rw [h z hz, ← show exp ((m:ℂ) * log z) = z ^ m by
      rw [exp_int_mul, exp_log (by rintro rfl; norm_num at hz)],
      ← exp_add, hm, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact congrArg exp (Finset.sum_congr rfl (fun i _ => by rw [eg i z hz]; ring))
  · dsimp only
    rw [exp_sum, ofReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [vg i, Real.rpow_def_of_pos (hc i)]
    simp [ofReal_exp, ofReal_log (hc i).le, mul_comm]

section Euler

variable {ι κ : Type*} [Euler.Base ι] [Euler.Base κ]
variable {E : Euler ι} {σ : ℝ}

private theorem eq_logL_aux (hE : E.Good σ) {f : ℂ → ℂ}
    (af : AnalyticOnNhd ℂ f {z | σ+1 < z.re})
    (h : ∀ z : ℂ, σ+1 < z.re → E.L z = exp (f z))
    (t : Tendsto (fun x : ℝ => f x) atTop (𝓝 0)) :
    EqOn E.logL f {z | σ+1 < z.re} := by
  refine eq_of_exp_eq hE.analyticOnNhd_logL af
    (fun z hz => (hE.exp_logL hz).trans (h z hz))
    (l := map ofReal atTop) (eventually_map.mpr (eventually_gt_atTop _)) ?_
  rw [tendsto_map'_iff]
  simpa [Function.comp_def] using hE.tendsto_logL_real.sub t

theorem logL_congr {F : Euler κ}
    (hE : E.Good σ) (hF : F.Good σ)
    (h : ∀ z : ℂ, σ+1 < z.re → E.L z = F.L z) :
    EqOn E.logL F.logL {z | σ+1 < z.re} :=
  eq_logL_aux hE hF.analyticOnNhd_logL
    (fun z hz => (h z hz).trans (hF.exp_logL hz).symm) hF.tendsto_logL_real

theorem logL_mul {F : Euler ι} (hE : E.Good σ) (hF : F.Good σ)
    {z : ℂ} (hz : σ+1 < z.re) :
    (E*F).logL z = E.logL z + F.logL z := by
  refine eq_logL_aux (hE.mul hF) (hE.analyticOnNhd_logL.add hF.analyticOnNhd_logL)
    (fun z hz => ?_) ?_ hz
  · rw [Pi.add_apply, exp_add, hE.exp_logL hz, hF.exp_logL hz, hE.L_mul hF hz]
  · simpa using hE.tendsto_logL_real.add hF.tendsto_logL_real

theorem logLead_Euler (hE : E.Good (-(1/2))) (rE : E.IsReal)
    {m : ℤ} {c : ℂ} (h : HasLead E.L m c) :
    LogLead E.logL m (log c) := by
  refine LogLead.of_hasLead h (fun z hz => hE.analyticAt_logL ?_)
    (fun z hz => hE.exp_logL (by linarith))
    (fun x _ => conj_eq_iff_im.mp ?_)
  · change 1/2 < z.re at hz
    linarith
  · simp [rE.conj_logL]

end Euler

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
