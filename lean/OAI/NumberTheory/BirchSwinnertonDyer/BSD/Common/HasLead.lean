module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

def HasLead (F : ℂ → ℂ) (m : ℤ) (c : ℂ) : Prop :=
  ∃ u : ℂ → ℂ, (∀ z : ℂ, 0 < z.re ∨ z = 0 → AnalyticAt ℂ u z ∧ u z ≠ 0) ∧
    (∀ z : ℂ, 1/2 < z.re → F z = z ^ m * u z) ∧ u 0 = c

open Filter Set Topology
namespace HasLead

variable {F G : ℂ → ℂ} {m n : ℤ} {c d : ℂ}

theorem ne_zero (h : HasLead F m c) : c ≠ 0 := by
  obtain ⟨u, hu, _, rfl⟩ := h
  exact (hu 0 (.inr rfl)).2

theorem congr (h : HasLead F m c) (e : ∀ z : ℂ, 1/2 < z.re → F z = G z) :
    HasLead G m c := by
  obtain ⟨u, hu, hf, rfl⟩ := h
  exact ⟨u, hu, fun z hz => (e z hz).symm.trans (hf z hz), rfl⟩

private theorem z_ne {z : ℂ} (h : 1/2 < z.re) : z ≠ 0 := by
  rintro rfl; norm_num at h

theorem not_zero (h : HasLead F m c) {z : ℂ} (hz : 1/2 < z.re) : F z ≠ 0 := by
  obtain ⟨u, hu, hf, _⟩ := h
  rw [hf z hz]
  exact mul_ne_zero (zpow_ne_zero m (z_ne hz))
    (hu z (.inl (by linarith))).2

theorem const (hc : c ≠ 0) : HasLead (fun _ => c) 0 c :=
  ⟨_, fun _ _ => ⟨analyticAt_const, hc⟩, fun _ _ => by simp, rfl⟩

theorem mul (h : HasLead F m c) (k : HasLead G n d) :
    HasLead (fun z => F z * G z) (m + n) (c * d) := by
  obtain ⟨u, hu, hf, rfl⟩ := h
  obtain ⟨v, hv, hg, rfl⟩ := k
  refine ⟨u*v, fun z hz => ⟨(hu z hz).1.mul (hv z hz).1,
    mul_ne_zero (hu z hz).2 (hv z hz).2⟩, fun z hz => ?_, rfl⟩
  dsimp only
  rw [hf z hz, hg z hz, zpow_add₀ (z_ne hz), Pi.mul_apply]
  ring

theorem zpow (h : HasLead F m c) (n : ℤ) :
    HasLead (fun z => F z ^ n) (m*n) (c ^ n) := by
  obtain ⟨u, hu, hf, rfl⟩ := h
  refine ⟨fun z => u z ^ n, fun z hz => ⟨(hu z hz).1.fun_zpow (hu z hz).2,
    zpow_ne_zero _ (hu z hz).2⟩, fun z hz => ?_, rfl⟩
  dsimp only
  rw [hf z hz, zpow_mul, mul_zpow]

theorem inv (h : HasLead F m c) :
    HasLead (fun z => (F z)⁻¹) (-m) c⁻¹ := by simpa using h.zpow (-1)

theorem div (h : HasLead F m c) (k : HasLead G n d) :
    HasLead (fun z => F z / G z) (m - n) (c / d) := by
  simpa [sub_eq_add_neg, div_eq_mul_inv] using h.mul k.inv

theorem prod {ι : Type*} {f : ι → ℂ → ℂ} {m : ι → ℤ} {c : ι → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, HasLead (f i) (m i) (c i)) :
    HasLead (fun z => ∏ i ∈ s, f i z) (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const one_ne_zero
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).mul (ih (fun i hi => h i (by simp [hi])))

theorem starConvex : StarConvex ℝ (0 : ℂ) {z : ℂ | 0 < z.re ∨ z = 0} := by
  rintro z (hz|rfl) a b _ hb _
  · rcases hb.eq_or_lt with rfl|hb
    · right; simp
    · left; simpa using mul_pos hb hz
  · right; simp

theorem eqOn_continuation
    (hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re ∨ z = 0})
    (hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re ∨ z = 0})
    (e : ∀ z : ℂ, 1/2 < z.re → F z = G z) :
    EqOn F G {z : ℂ | 0 < z.re ∨ z = 0} := by
  refine hF.eqOn_of_preconnected_of_eventuallyEq hG
    (starConvex.isPathConnected (.inr rfl)).isConnected.isPreconnected
    (z₀ := 1) (.inl (by simp)) ?_
  exact (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 1/2 < (1 : ℂ).re))).mono e

private theorem unique_aux (hm : 0 ≤ m) (h : HasLead (fun _ => 1) m c) :
    m = 0 ∧ c = 1 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨u, hu, hf, rfl⟩ := h
  have e : (1 : ℂ) = 0^m * u 0 := eqOn_continuation
    (G := fun z => z^m * u z) (fun _ _ => analyticAt_const)
    (fun z hz => (analyticAt_id.fun_pow _).mul (hu z hz).1)
    (fun z hz => by simpa using hf z hz) (.inr rfl)
  cases m <;> simp at e ⊢
  exact e.symm

theorem unique (h : HasLead F m c) (k : HasLead F n d) : m = n ∧ c = d := by
  wlog mn : n ≤ m generalizing m n c d
  · obtain ⟨rfl, rfl⟩ := this k h (by omega)
    exact ⟨rfl, rfl⟩
  have := unique_aux (sub_nonneg.mpr mn)
    ((h.div k).congr (fun _ hz => div_self (h.not_zero hz)))
  simpa [sub_eq_zero, div_eq_one_iff_eq k.ne_zero] using this

theorem iteratedDeriv_lead {n : ℕ} (hu : AnalyticAt ℂ G 0)
    (e : F =ᶠ[𝓝 0] fun z => z^n * G z) :
    iteratedDeriv n F 0 / n.factorial = G 0 := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [e.iteratedDeriv_eq, iteratedDeriv_fun_mul (f := fun z => z^n)
    (analyticAt_id.fun_pow _).contDiffAt hu.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  simp [apply_ite, hn]

/-- For `m ≥ 0`, characterization by holomorphic continuation. -/
theorem nat_iff {n : ℕ} :
    HasLead F n c ↔ ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re ∨ z = 0} ∧
      (∀ z : ℂ, 1/2 < z.re → f z = F z) ∧
      (∀ z : ℂ, 0 < z.re → f z ≠ 0) ∧
      analyticOrderAt f 0 = n ∧ iteratedDeriv n f 0 / n.factorial = c := by
  constructor
  · rintro ⟨u, hu, he, rfl⟩
    let f := fun z => z^n * u z
    have hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re ∨ z = 0} :=
      fun z hz => (analyticAt_id.fun_pow _).fun_mul (hu z hz).1
    obtain ⟨h0, h0'⟩ := hu 0 (.inr rfl)
    refine ⟨f, hf, fun z hz => by simpa using (he z hz).symm,
      fun z hz => ?_, (hf 0 (.inr rfl)).analyticOrderAt_eq_natCast.mpr ?_,
      iteratedDeriv_lead h0 .rfl⟩
    · exact mul_ne_zero (pow_ne_zero _ (by rintro rfl; simp at hz)) (hu z (.inl hz)).2
    · exact ⟨u, h0, h0', by simp [f]⟩
  · classical
    rintro ⟨f, hf, he, hn, ho, rfl⟩
    obtain ⟨u, h0, h0', hu⟩ := (hf 0 (.inr rfl)).analyticOrderAt_eq_natCast.mp ho
    simp only [sub_zero, smul_eq_mul] at hu
    let v := fun z => if z = 0 then u z else f z / z^n
    refine ⟨v, ?_, fun z hz => ?_, ?_⟩
    · rintro z (hz|rfl)
      · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
        constructor
        · refine ((hf z (.inl hz)).fun_div (analyticAt_id.fun_pow n)
            (pow_ne_zero _ hz0)).congr ?_
          filter_upwards [eventually_ne_nhds hz0] with y hy
          simp [v, hy]
        · simpa [v, hz0] using hn z hz
      · refine ⟨h0.congr ?_, by simpa [v]⟩
        filter_upwards [hu] with y hy
        by_cases hy0 : y = 0
        · simp [v, hy0]
        · simp [v, hy0, hy]
    · simp [v, z_ne hz, he z hz, mul_div_assoc']
    · simp [v, iteratedDeriv_lead h0 hu]

/-- Restored to the usual variable centered at one. -/
theorem unshift {n : ℕ} (h : HasLead F n c) :
    ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {s : ℂ | 1 < s.re ∨ s = 1} ∧
      (∀ s : ℂ, 3/2 < s.re → f s = F (s-1)) ∧
      (∀ s : ℂ, 1 < s.re → f s ≠ 0) ∧
      analyticOrderAt f 1 = n ∧ iteratedDeriv n f 1 / n.factorial = c := by
  obtain ⟨f, hf, he, hn, ho, rfl⟩ := nat_iff.mp h
  have hf' : AnalyticOnNhd ℂ (fun s => f (s-1)) {s : ℂ | 1 < s.re ∨ s = 1} := by
    intro s hs
    exact (hf _ (by simpa [sub_eq_zero] using hs)).comp
      (analyticAt_id.fun_sub analyticAt_const)
  refine ⟨_, hf', fun s hs => he _ (by simp; linarith),
    fun s hs => hn _ (by simpa), ?_, ?_⟩
  · rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf' 1 (.inr rfl))]
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf 0 (.inr rfl))] at ho
    simpa [sub_eq_add_neg, iteratedDeriv_comp_add_const]
  · simp [sub_eq_add_neg, iteratedDeriv_comp_add_const]


open Complex
open scoped ComplexOrder

private theorem right {x : ℝ} (hx : 0 ≤ x) : 0 < (x:ℂ).re ∨ (x:ℂ) = 0 := by
  simpa using hx.lt_or_eq'

theorem real_continuation {g : ℂ → ℂ}
    (ag : AnalyticOnNhd ℂ g {z | 0 < z.re ∨ z = 0})
    (h : ∀ x : ℝ, 1/2 < x → (g x).im = 0)
    {x : ℝ} (hx : 0 ≤ x) : (g x).im = 0 := by
  have a : AnalyticOnNhd ℝ (fun x : ℝ => (g x).im) (Ici 0) := fun y hy =>
    (imCLM.analyticAt _).comp
      ((ag _ (right hy)).restrictScalars.comp (ofRealCLM.analyticAt y))
  exact a.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_Ici (z₀ := 1) (by simp)
    ((lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)).mono h) hx

/-- Positivity on the ray in absolute convergence fixes the sign,
thanks to nonvanishing on the whole positive ray. -/
theorem pos (h : HasLead F m c) (p : ∀ x : ℝ, 1/2 < x → 0 < F x) : 0 < c := by
  obtain ⟨u, hu, eu, rfl⟩ := h
  have r {x : ℝ} (hx : 0 ≤ x) : (u x).im = 0 := by
    refine real_continuation (fun z hz => (hu z hz).1) (fun y hy => ?_) hx
    have := (Complex.pos_iff.mp (p y hy)).2.symm
    rw [eu y hy, ← ofReal_zpow] at this
    have y0 : y ≠ 0 := by linarith
    simpa [-ofReal_zpow, zpow_ne_zero _ y0] using this
  refine Complex.pos_iff.mpr ⟨?_, by simpa using (r le_rfl).symm⟩
  have ct : ContinuousOn (fun x : ℝ => (u x).re) (Icc 0 1) := fun x hx =>
    (continuous_re.continuousAt.comp
      ((hu _ (right hx.1)).1.continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
  have u1 : 0 < u 1 := by
    have := p 1 (by norm_num)
    rw [eu _ (by norm_num)] at this
    simpa using this
  by_contra! np
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one ct (a := 0) (b := 1)
    (show 0 ∈ Icc _ _ from ⟨by simpa, by simpa using (Complex.pos_iff.mp u1).1.le⟩)
  exact (hu _ (right hx.1)).2 (Complex.ext he (r hx.1))

end HasLead
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
