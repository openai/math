module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

/-- Linear threshold associated to a displacement. -/
def pitch (x : Base) (q : Plane) : ℝ :=
  ⟪x.plane, q⟫

@[simp] lemma pitch_zero : pitch 0 = 0 := by ext; simp [pitch]

@[simp] lemma pitch_add (x y : Base) (q) :
    pitch (x+y) q = pitch x q + pitch y q := by simp [pitch, inner_add_left]

@[simp] lemma pitch_neg (x : Base) (q) :
    pitch (-x) q = -pitch x q := by simp [pitch]

@[simp] lemma pitch_sub (x y : Base) (q) :
    pitch (x-y) q = pitch x q - pitch y q := by simp [sub_eq_add_neg]

@[simp] lemma pitch_smul (r : ℝ) (x : Base) (q) :
    pitch (r • x) q = r * pitch x q := by simp [pitch, real_inner_smul_left]

@[simp] lemma pitch_axis (e : Axis) (q) :
    pitch e.val q = horizontal e q := rfl

@[fun_prop] lemma continuous_pitch (x) : Continuous (pitch x) := by
  unfold pitch; fun_prop

lemma abs_pitch_le (x q) : |pitch x q| ≤ ‖x‖ * ‖q‖ := by
  simpa [pitch] using abs_real_inner_le_norm x.plane q

@[ext] structure Shell (p : Nat.Primes) where
  axis : Axis
  a : ℝ
  pos : 0 < a

namespace Shell

lemma mp_horizontal (e : Axis) :
    MeasurePreserving (horizontal e) Lam Lam := by
  let f := rayIso (e := Base.plane e.val) (by simp [e.property])
  have : adj f = horizontal e := by ext; simp [f, horizontal_apply]
  rw [← this]
  exact mp_Lam _

lemma ae_horizontal (e : Axis) (x : ℝ) :
    ∀ᵐ q ∂Lam, horizontal e q ≠ x := by
  refine (mp_horizontal e).quasiMeasurePreserving.ae (show ∀ᵐ y ∂Lam, y ≠ x from ?_)
  rw [ae_Lam]
  simp [ae_iff]

lemma ae_abs_horizontal (e : Axis) (x : ℝ) :
    ∀ᵐ q ∂Lam, |horizontal e q| ≠ x := by
  filter_upwards [ae_horizontal e x, ae_horizontal e (-x)]
    with q h h'
  rcases abs_cases (horizontal e q) with hq|hq <;> rw [hq.1]
  exact h
  exact fun h => h' (by rw [← h,neg_neg])

variable {p : Nat.Primes} (S : Shell p)

def std (p) (e : Axis) : Shell p := ⟨e, 1, zero_lt_one⟩

def b : ℝ := (p:ℝ) * S.a

lemma lt : S.a < S.b := lt_mul_of_one_lt_left S.pos (by exact_mod_cast p.property.one_lt)

lemma pos_b : 0 < S.b := S.pos.trans S.lt

def region : Set Plane := {q | |horizontal S.axis q| ∈ Ioo S.a S.b}

lemma mem {q} : q ∈ S.region ↔ |horizontal S.axis q| ∈ Ioo S.a S.b := Iff.rfl

lemma isOpen : IsOpen S.region := isOpen_Ioo.preimage (by fun_prop)

@[measurability] lemma measurableSet : MeasurableSet S.region := S.isOpen.measurableSet

lemma around_zero : S.regionᶜ ∈ 𝓝 0 := by
  have : ∀ᶠ q in 𝓝 0, |horizontal S.axis q| < S.a :=
    ((horizontal _).continuous.abs.tendsto 0).eventually (gt_mem_nhds (by simpa using S.pos))
  exact this.mono fun _ h k => h.not_gt k.1

lemma zero_notMem : 0 ∉ S.region := mem_of_mem_nhds S.around_zero

def μ : Measure Plane := Lam.restrict S.region

lemma μ_def : S.μ = Lam.restrict S.region := rfl

lemma ae_iff {P : Plane → Prop} :
    (∀ᵐ q ∂S.μ, P q) ↔ ∀ᵐ q ∂Lam, q ∈ S.region → P q :=
  ae_restrict_iff' S.measurableSet

lemma ae_region : ∀ᵐ q ∂S.μ, q ∈ S.region :=
  ae_restrict_mem S.measurableSet

instance : IsFiniteMeasure S.μ :=
  isFiniteMeasure_restrict.mpr (Lam_finite S.around_zero).ne

lemma μ_eq_restrict_Ioc :
    S.μ = Lam.restrict {q | |horizontal S.axis q| ∈ Ioc S.a S.b} := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_abs_horizontal S.axis S.b] with q h
  exact propext <| and_congr_right fun _ => ⟨fun g => g.le, fun g => lt_of_le_of_ne g h⟩

lemma integrable_norm : Integrable (fun q => ‖q‖) S.μ :=
  (shell_integrable S.pos (b := S.b) (Base.plane S.axis.val)).mono_set
    (fun _ h => Ioo_subset_Icc_self h)

lemma integrable_pitch (x : Base) : Integrable (pitch x) S.μ :=
  (S.integrable_norm.const_mul ‖x‖).mono' (by fun_prop) (.of_forall (abs_pitch_le x))

lemma integrable_horizontal (e : Axis) : Integrable (horizontal e) S.μ := S.integrable_pitch _

lemma integral_of_hom {f : Plane → ℝ} (hf : Continuous f)
    (hhom : ∀ (c : ℝ) x, 0 ≤ c → f (c • x) = c * f x) :
    (∫ q, f q ∂S.μ) = Real.log p * Real.sqrt (2 * Real.pi) *
      ∫ q, f q ∂stdGaussian Plane := by
  have h : Base.plane S.axis.val ≠ 0 := norm_ne_zero_iff.mp (by simp [S.axis.property])
  have e : S.b / S.a = p := by rw [b, mul_div_cancel_right₀ _ S.pos.ne']
  rw [μ_eq_restrict_Ioc]
  simpa only [e,horizontal_apply] using (shell_integral S.pos S.lt.le h hf hhom)

lemma integral_sup_pitch {t : Finset Base} (ht : t.Nonempty) :
    (∫ q, t.sup' ht (fun x => pitch x q) ∂S.μ) =
      Real.log p * gwidth t := by
  classical
  rw [integral_of_hom, ← gwidth_image t Base.plane, gwidth_eq, _root_.dite_eq_left (ht.image _)]
  · simp only [Finset.sup'_image]
    rw [mul_assoc]
    rfl
  · apply Continuous.finset_sup'_apply ht (fun _ _ => continuous_pitch _)
  · intro c q hc
    rw [Finset.mul₀_sup' hc]
    simp [pitch, real_inner_smul_right]

lemma integral_max_pitch (x y : Base) :
    (∫ q, max (pitch x q) (pitch y q) ∂S.μ) =
      Real.log p * dist x y := by
  classical
  rw [← gwidth_pair, ← integral_sup_pitch (S := S) (by simp)]
  simp

lemma integral_pitch (x) : (∫ q, pitch x q ∂S.μ) = 0 := by
  simpa using S.integral_max_pitch x x

lemma integral_pitch_pos (x) : (∫ q, max (pitch x q) 0 ∂S.μ) = Real.log p * ‖x‖ := by
  simpa using S.integral_max_pitch x 0

lemma quasi_dilate {c : ℝ} (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (fun q : Plane => c • q) Lam Lam := by
  refine ⟨(Lam_dilate hc).measurable,?_⟩
  rw [(Lam_dilate hc).map_eq]
  exact fun s h => by rw [Measure.smul_apply,h,smul_zero]

lemma quasi_zpow (p : Nat.Primes) (j : ℤ) :
    Measure.QuasiMeasurePreserving (fun q : Plane => (p:ℝ)^j • q) Lam Lam :=
  quasi_dilate (zpow_pos (by exact_mod_cast p.property.pos) _)

lemma ae_dilate_mem :
    ∀ᵐ q ∂Lam, ∃ j : ℤ, (p:ℝ)^j • q ∈ S.region := by
  have avoid (i : ℤ) :
      ∀ᵐ q ∂Lam, |horizontal S.axis ((p:ℝ)^i • q)| ≠ S.a :=
    (quasi_zpow p i).ae (ae_abs_horizontal S.axis S.a)
  filter_upwards [ae_horizontal S.axis 0, ae_all_iff.mpr avoid] with q hq avoid'
  have hp1 : (1:ℝ) < p := by exact_mod_cast p.property.one_lt
  have hp : (0:ℝ) < p := by linarith
  obtain ⟨n,lo,hi⟩ := exists_mem_Ico_zpow (div_pos (abs_pos.mpr hq) S.pos) hp1
  refine ⟨-n, lt_of_le_of_ne ?_ (avoid' _).symm, ?_⟩
  · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (zpow_pos hp _), zpow_neg,
      le_inv_mul_iff₀ (zpow_pos hp _)]
    exact (le_div_iff₀ S.pos).mp lo
  · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (zpow_pos hp _), zpow_neg,
      inv_mul_lt_iff₀ (zpow_pos hp _), b, ← mul_assoc]
    rw [div_lt_iff₀ S.pos, zpow_add₀ hp.ne', zpow_one] at hi
    exact hi

/-- Global condition can be read on all dilations of a single shell. -/
lemma ae_shell_iff (P : Plane → Prop) :
    (∀ᵐ q ∂Lam, P q) ↔ ∀ j : ℤ, ∀ᵐ q ∂S.μ, P ((p:ℝ)^j • q) := by
  constructor
  · intro h j
    exact S.ae_iff.mpr (((quasi_zpow p j).ae h).mono fun _ k _ => k)
  intro h
  have pull (i : ℤ) :
      ∀ᵐ q ∂Lam, (p:ℝ)^i • q ∈ S.region → P q := by
    have e := (quasi_zpow p i).ae (S.ae_iff.mp (h (-i)))
    have hp : (p:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    simpa only [smul_smul, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, one_smul] using e
  filter_upwards [S.ae_dilate_mem, ae_all_iff.mpr pull] with q h1 h2
  exact h1.elim h2

lemma mp :
    MeasurePreserving (horizontal S.axis) S.μ
      (Lam.restrict {r | |r| ∈ Ioc S.a S.b}) := by
  rw [μ_eq_restrict_Ioc]
  exact (mp_horizontal S.axis).restrict_preimage (measurableSet_Ioc.preimage (by fun_prop))

lemma integral_horizontal {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ q, f (horizontal S.axis q) ∂S.μ) =
      ∫ r in {r | |r| ∈ Ioc S.a S.b}, f r ∂Lam := by
  rw [← S.mp.map_eq, integral_map S.mp.measurable.aemeasurable hf.aestronglyMeasurable]

lemma integral_positive {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ r < 0, f r = 0) :
    (∫ q, f (horizontal S.axis q) ∂S.μ) =
      ∫ r in Ioc S.a S.b, f r ∂Lam := by
  rw [S.integral_horizontal hf,
    ← integral_indicator (show MeasurableSet {r | |r| ∈ Ioc S.a S.b} from
      measurableSet_Ioc.preimage (by fun_prop)),
    ← integral_indicator measurableSet_Ioc]
  congr 1
  ext r
  by_cases hr : r < 0
  · simp [Set.indicator, h r hr]
  · simp [Set.indicator, abs_of_nonneg (not_lt.mp hr)]

end Shell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
