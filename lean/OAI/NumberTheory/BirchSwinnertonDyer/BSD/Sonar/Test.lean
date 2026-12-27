module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Reads

/-!
# Approximation against continuous tests of polynomial growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E]
variable {φ : E → ℝ}

/-- Polynomial-growth test. -/
structure Probe (φ : E → ℝ) : Prop where
  cont : Continuous φ
  growth : ∃ (c : ℝ) (n : ℕ), ∀ v, |φ v| ≤ c * (1 + ‖v‖)^n

private lemma Probe.ineq (h : Probe φ) :
    ∃ p : ℕ, p ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ v w,
      ‖φ v - φ w‖ ≤ ε * (1 + ‖v‖^p + ‖w‖^p) + C * ‖v-w‖ := by
  obtain ⟨c,n,hc⟩ := h.growth
  have hc0 : 0 ≤ c := (abs_nonneg <| φ 0).trans (by simpa using hc 0)
  refine ⟨n+1, by simp, fun ε hε => ?_⟩
  let R := 1 + (2*c*2^n)/ε
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨δ,hδ,k⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:E) R).uniformContinuousOn_of_continuous h.cont.continuousOn) ε hε
  let B := 2*c*(1+R)^n
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B/δ, by positivity, fun v w => ?_⟩
  have bd {t : ℝ} (hv : ‖v‖ ≤ t) (hw : ‖w‖ ≤ t) : ‖φ v - φ w‖ ≤ 2*c*(1+t)^n := by
    rw [mul_assoc, two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((hc v).trans <| by gcongr) ((hc w).trans <| by gcongr))
  let t := max ‖v‖ ‖w‖
  rcases le_total t R with ht | ht
  · obtain ⟨hv,hw⟩ := max_le_iff.mp ht
    rcases lt_or_ge (dist v w) δ with hd|hd
    · rw [← dist_eq_norm]
      refine (k v (by simpa) w (by simpa) hd).le.trans (le_add_of_le_of_nonneg ?_ (by positivity))
      rw [add_assoc]
      exact le_mul_of_one_le_right hε.le (le_add_of_nonneg_right (by positivity))
    · refine (bd hv hw).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      rw [← dist_eq_norm]
      exact (div_mul_cancel₀ B hδ.ne').ge.trans (by gcongr)
  · have he : 2*c*2^n ≤ t * ε := (div_le_iff₀ hε).mp ((le_add_of_nonneg_left zero_le_one).trans ht)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc ‖φ v - φ w‖ ≤ 2*c*(1+t)^n := bd (le_max_left ..) (le_max_right ..)
      _ ≤ 2*c*(2*t)^n := by gcongr; linarith
      _ ≤ ε * t^(n+1) := by
        rw [mul_pow, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ t^n by positivity)]
      _ ≤ _ := by
        gcongr
        rcases max_choice ‖v‖ ‖w‖ with e|e <;> dsimp [t] <;> rw [e]
        · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

private lemma Probe.control (h : Probe φ) :
    ∃ p : ℕ, p ≠ 0 ∧ ∀ D : ℝ, 0 ≤ D → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
        {f g : α → E}, Pays ν p f D → Pays ν p (fun x => f x - g x) δ →
        Pays ν 1 (fun x => φ (f x) - φ (g x)) ε := by
  obtain ⟨p,hp,k⟩ := h.ineq
  refine ⟨p,hp,fun D hD ε hε => ?_⟩
  let r := (ε/2) / (1+D^p+(D+1)^p)
  have hr : 0 < r := by positivity
  obtain ⟨C,hC,k⟩ := k r hr
  let δ := min 1 ((ε/2)/(C+1))
  refine ⟨δ, by positivity, ?_⟩
  intro α _ ν _ f g hf he
  have hg : Pays ν p g (D+1) := by
    simpa using hf.add (he.weaken (min_le_left ..)).neg
  have i := ((integrable_const (μ := ν) (1:ℝ)).add hf.imoment).add hg.imoment
  have j := (i.const_mul r).add (he.one.int.norm.const_mul C)
  have n : Integrable (fun x => φ (f x) - φ (g x)) ν :=
    j.mono' ((h.cont.comp_aestronglyMeasurable hf.meas).sub
      (h.cont.comp_aestronglyMeasurable hg.meas)) (.of_forall fun x => k ..)
  apply pays_of_int n
  refine (integral_mono n.norm j (fun x => k ..)).trans ?_
  rw [integral_add' (i.const_mul r) (he.one.int.norm.const_mul C), integral_const_mul, integral_const_mul,
    integral_add' ((integrable_const _).add hf.imoment) hg.imoment,
    integral_add' (integrable_const _) hf.imoment, integral_const, probReal_univ, one_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_right hf.moment 1) hg.moment) hr.le)
    (mul_le_mul_of_nonneg_left he.one.cost hC)).trans ?_
  have : δ * (C+1) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  unfold r
  rw [div_mul_cancel₀ _ (by positivity)]
  nlinarith [show 0 ≤ δ by positivity]

variable [MeasurableSpace E] {l : Filter ℝ} {x : ℝ → E} {z : Ω → E}

lemma ReadsAt.test (h : ReadsAt l x z) (k : Probe φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Ω → ℝ, Continuous g ∧ Pays μ 1 (fun ω => φ (z ω) - g ω) ε ∧
      ∀ᶠ a in l, Pays (tile a) 1 (fun t => φ (x t) - g (phase t)) ε := by
  obtain ⟨p,hp,c⟩ := k.control
  obtain ⟨D,hz,hx⟩ := h.cost hp
  obtain ⟨δ,hδ,b⟩ := c D hz.nonneg ε hε
  obtain ⟨g,hg,ez,ex⟩ := h.approx hp hδ
  refine ⟨_, k.cont.comp hg, b hz ez, ?_⟩
  filter_upwards [hx,ex] with a ha ea using b ha ea

lemma integrable_phase {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma ReadsAt.integrable (h : ReadsAt l x z) (k : Probe φ) :
    Integrable (fun ω => φ (z ω)) μ := by
  obtain ⟨g,hg,hz,-⟩ := h.test k zero_lt_one
  simpa [← Pi.sub_def] using hz.int.add (integrable_phase hg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
