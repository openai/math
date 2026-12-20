module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Density
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrability using Bose tails
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open MeasureTheory Real T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace ENNReal

theorem dim_site : Module.finrank ℝ Site = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
  simp [Plane]

theorem fst_le (x : Site) : |x.ofLp.1| ≤ ‖x‖ := WithLp.norm_fst_le _ x

theorem snd_le (x : Site) : ‖x.ofLp.2‖ ≤ ‖x‖ := WithLp.norm_snd_le _ _

theorem proj_le (z : Plane) : |z 1| ≤ ‖z‖ := PiLp.norm_apply_le z 1

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem density_iff (mf : Measurable f) (p : ∀ x, 0 ≤ f x) (g : X → ℝ) :
    Integrable g (μ.withDensity fun x => ENNReal.ofReal (f x)) ↔
      Integrable (fun x => f x * g x) μ := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (p _)]

theorem density_integral (mf : Measurable f) (p : ∀ x, 0 ≤ f x) (g : X → ℝ) :
    (∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (f x))) =
      ∫ x, f x * g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (p _)]

end

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem growth (f : PL V) : ∃ C, 0 < C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖) := by
  obtain ⟨K, L⟩ := f.exists_lipschitz
  refine ⟨K + |f 0| + 1, by positivity, fun x => ?_⟩
  have h := L.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h
  rw [← sub_add_cancel (f x) (f 0)]
  exact (abs_add_le ..).trans (by nlinarith [norm_nonneg x, abs_nonneg (f 0), K.coe_nonneg])

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem bracket {k : ℕ} (h : Module.finrank ℝ V < k) (C : ℝ) :
    Integrable fun x : V => C / (1 + ‖x‖) ^ k := by
  have i := integrable_one_add_norm (μ := (volume : Measure V))
    (show (Module.finrank ℝ V : ℝ) < k by exact_mod_cast h)
  simpa [div_eq_mul_inv, Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _))] using i.const_mul C

end

variable {q : ℕ} {s a : ℝ}

/-- Integrability under linear growth (vanishing near origin if unlimited). -/
theorem bose_growth {f : Site → ℝ} (mf : Measurable f) {K : ℝ}
    (bound : ∀ x, |f x| ≤ K * (1 + ‖x‖))
    (h : Safe q a) (support : ∀ x, f x ≠ 0 → a ≤ ‖x‖) :
    Integrable f (bose q) := by
  have hk : 0 ≤ K := by simpa using (abs_nonneg _).trans (bound 0)
  obtain ⟨C, hC, t⟩ := h.tail one_pos
  rw [bose, density_iff (measurable_betaSite q) (fun _ => beta_nonneg ..)]
  refine (bracket (k := 4) (by rw [dim_site]; decide) (C * K)).mono' (by fun_prop) ?_
  refine .of_forall fun x => ?_
  rw [le_div_iff₀ (by positivity), norm_mul, betaSite, Real.norm_of_nonneg (beta_nonneg ..),
    Real.norm_eq_abs]
  by_cases z : f x = 0
  · rw [z, abs_zero, mul_zero, zero_mul]; positivity
  have u := t _ (support x z)
  rw [scaled_unit] at u
  have := beta_nonneg q ‖x‖
  linear_combination beta q ‖x‖ * (1 + ‖x‖) ^ 4 * bound x + K * u

theorem bose_integrableOn (q) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => 1 + ‖x‖) {x | r ≤ ‖x‖} (bose q) := by
  have m : MeasurableSet {x : Site | r ≤ ‖x‖} := by measurability
  rw [← integrable_indicator_iff m]
  refine bose_growth ((by fun_prop : Measurable _).indicator m) (K := 1) ?_ (.inl hr) ?_
  · intro x
    rw [← Real.norm_eq_abs]
    apply (norm_indicator_le_norm_self ..).trans
    rw [Real.norm_of_nonneg (by positivity), one_mul]
  · intro x h; by_contra le; exact h (indicator_of_notMem le _)

theorem bose_integrable (hq : 0 < q) : Integrable (fun x => 1 + ‖x‖) (bose q) := by
  apply bose_growth (by fun_prop) (K := 1) _ (.inr ⟨hq, le_rfl⟩) (fun _ _ => norm_nonneg _)
  intro x; rw [abs_of_nonneg (by positivity), one_mul]

theorem bose_PL (hq : 0 < q) (f : PL Site) : Integrable f (bose q) := by
  obtain ⟨_, _, b⟩ := growth f
  exact bose_growth f.continuous.measurable b (.inr ⟨hq, le_rfl⟩) (fun _ _ => norm_nonneg _)

theorem bose_growth_near {f : Site → ℝ} (mf : Measurable f) {K : ℝ}
    (bound : ∀ x, |f x| ≤ K * (1 + ‖x‖))
    (h : f =ᶠ[𝓝 0] 0 ∨ 0 < q) :
    Integrable f (bose q) := by
  rcases h with h | h
  · obtain ⟨r, hr, m⟩ := Metric.eventually_nhds_iff.mp h
    exact bose_growth mf bound (.inl hr) fun _ hx => le_of_not_gt fun l =>
      hx (m (by simpa using l))
  exact bose_growth mf bound (.inr ⟨h, le_rfl⟩) fun _ _ => norm_nonneg _

theorem bose_PL0 (q) {f : PL Site} (hz : f =ᶠ[𝓝 0] 0) : Integrable f (bose q) := by
  obtain ⟨_, _, b⟩ := growth f
  exact bose_growth_near f.continuous.measurable b (.inl hz)

theorem plane_bracket (B) : Integrable fun z : Plane => B / (1 + ‖z‖) ^ 3 :=
  bracket (by simp [Plane]) _

/-- Plane bracket dominance for kernel times PL-square, off radius `a`.
Use factor `d = s` to control moving scales even for unbounded PL. -/
def Coat (q : ℕ) (a s : ℝ) (f : PL ℝ) (d B : ℝ) : Prop :=
  ∀ x : Site, a ≤ ‖x‖ →
    d * kernel q s x * f (x.ofLp.2 1) ^ 2 ≤ B / (1 + ‖x.ofLp.2‖) ^ 3

theorem kernel_nonneg (q s x) : 0 ≤ kernel q s x := scaled_nonneg ..

theorem slice_nonneg (q s a z) : 0 ≤ slice q s a z := kernel_nonneg ..

variable {f : PL ℝ} {d C K : ℝ}

theorem tailCoat (g : ∀ t, |f t| ≤ K * (1 + ‖t‖)) (hd : 0 ≤ d)
    (tail : ∀ r, a ≤ r → d * (scaled q s r * (1 + r) ^ 5) ≤ C) :
    Coat q a s f d (C * K ^ 2) := by
  intro x h
  have hp := kernel_nonneg q s x
  rw [le_div_iff₀ (by positivity), ← sq_abs]
  calc
    _ ≤ d * kernel q s x * (K ^ 2 * (1 + ‖x‖) ^ 2) * (1 + ‖x‖) ^ 3 := by
      gcongr
      · refine (pow_le_pow_left₀ (abs_nonneg _) (g _) 2).trans ?_
        rw [mul_pow]; gcongr; exact (proj_le _).trans (snd_le x)
      · exact snd_le x
    _ ≤ _ := by unfold kernel; linear_combination K ^ 2 * tail _ h

theorem fixedCoat (h : Safe q a) (hs : 0 < s) (f : PL ℝ) :
    ∃ B, 0 ≤ B ∧ Coat q a s f 1 B := by
  obtain ⟨C, hC, t⟩ := h.tail hs
  obtain ⟨K, _, g⟩ := growth f
  exact ⟨C * K ^ 2, by positivity, tailCoat g zero_le_one (by simpa using t)⟩

theorem movingCoat (q) (ha : 0 < a) (f : PL ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ s, 0 < s → Coat q a s f s B := by
  obtain ⟨K, _, g⟩ := growth f
  exact ⟨(16 * (1 + 1 / a) ^ 5 / π) * K ^ 2, by positivity, fun s hs =>
    tailCoat g hs.le (fun _ h => tail_safe q ha hs h)⟩

theorem mildCoat (q) (ha : 0 < a) (hf : ∃ C : ℝ, ∀ t, |f t| ≤ C) :
    ∃ B, 0 ≤ B ∧ ∀ s, Coat q a s f 1 B := by
  obtain ⟨C, g⟩ := hf
  refine ⟨((1 + 1 / a) ^ 4 / π) * C ^ 2, by positivity, ?_⟩
  intro s x h
  have hp := kernel_nonneg q s x
  rw [le_div_iff₀ (by positivity), ← sq_abs, one_mul]
  calc
    _ ≤ kernel q s x * C ^ 2 * (1 + ‖x‖) ^ 4 := by
      gcongr
      · exact g _
      · refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (snd_le x)) 3).trans ?_
        exact pow_le_pow_right₀ (by simp) (by decide)
    _ ≤ _ := by unfold kernel; linear_combination C ^ 2 * star_safe q s ha h

/-- Finite slices. -/
def Range (q : ℕ) (s a : ℝ) : Prop :=
  (0 < s ∧ Safe q a) ∨ (s = 0 ∧ 0 < a)

theorem range_scope (h : scope q s a) : Range q s a := by
  unfold Range Safe
  unfold scope at h
  grind

theorem lens_integrable (h : Range q s a) (f : PL ℝ)
    (hf : s = 0 → ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable (fun z : Plane => f (z 1) ^ 2) (lens q s a) := by
  obtain ⟨B, _, b⟩ : ∃ B, 0 ≤ B ∧ Coat q a s f 1 B := by
    rcases h with ⟨hs, h⟩ | ⟨hs, ha⟩
    · exact fixedCoat h hs f
    obtain ⟨B, p, b⟩ := mildCoat q ha (hf hs)
    exact ⟨B, p, b _⟩
  rw [lens, density_iff (measurable_slice ..) (slice_nonneg q s a)]
  refine (plane_bracket B).mono' (by fun_prop) (.of_forall fun z => ?_)
  have hp := slice_nonneg q s a z
  rw [Real.norm_of_nonneg (by positivity), ← one_mul (slice ..)]
  exact b (WithLp.toLp 2 (-a, z)) ((show a ≤ |-a| from by simpa using le_abs_self a).trans
    (fst_le (WithLp.toLp 2 (-a, z))))

theorem lens_finite' (h : Range q s a) : IsFiniteMeasure (lens q s a) := by
  have := lens_integrable h (PL.const 1) (fun _ => ⟨1, by simp⟩)
  simpa [integrable_const_iff] using this

theorem lens_finite (h : scope q s a) : IsFiniteMeasure (lens q s a) :=
  lens_finite' (range_scope h)

theorem spectrum_finite (h : scope q s a) : IsFiniteMeasure (spectrum q s a) := by
  have := lens_finite h
  unfold spectrum; infer_instance

theorem spectrum_integrable (h : scope q s a) (f : PL ℝ)
    (hf : s = 0 → ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x ^ 2) (spectrum q s a) := by
  rw [spectrum, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact lens_integrable (range_scope h) f hf

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
