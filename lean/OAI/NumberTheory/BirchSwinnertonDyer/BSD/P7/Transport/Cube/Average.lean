module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube.Grid
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube

open Filter Finset MeasureTheory
open scoped Topology NNReal

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Z]

/-- Directional comparison of source and sink costs at x. -/
def Compare (f : E → ℝ) (g : Z → E → ℝ) (v : E) (w : Z → E) (ε : ℝ) (x : E) : Prop :=
  |fderiv ℝ f x v - ∑ z, fderiv ℝ (g z) x (w z)| ≤ ε

variable {P : Type*} [MeasurableSpace P]

structure Regular (μ : Measure P) (F : P → E → ℝ) : Prop where
  bound : ∃ b, ∀ p x, |F p x| ≤ b
  lip : ∃ K, ∀ p, LipschitzWith K (F p)
  meas : ∀ x, Measurable (fun p => F p x)
  smooth : ∀ x, ∀ᵐ p ∂μ, ContDiffAt ℝ 1 (F p) x

def average (μ : Measure P) (F : P → E → ℝ) (x : E) := ∫ p, F p x ∂μ

structure Nice (f : E → ℝ) : Prop where
  bound : ∃ b, ∀ x, |f x| ≤ b
  lip : ∃ K, LipschitzWith K f
  smooth : ContDiff ℝ 1 f

namespace Regular

variable {μ : Measure P} {F : P → E → ℝ}

private lemma meas' [FiniteDimensional ℝ E] (h : Regular μ F) (x : E) :
    AEStronglyMeasurable (fun p => fderiv ℝ (F p) x) μ := by
  have ap (v : E) : AEStronglyMeasurable (fun p => fderiv ℝ (F p) x v) μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (fun t => ((h.meas (x + t • v)).sub (h.meas x)).aestronglyMeasurable.const_smul (t⁻¹))
      ((h.smooth x).mono fun p hp =>
        ((hp.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero)
  let b := Module.finBasis ℝ E
  let c i := (b.coord i).toContinuousLinearMap
  have eq (T : E →L[ℝ] ℝ) : ∑ i, T (b i) • c i = T := by
    ext x
    rw [_root_.sum_apply]
    conv_rhs => rw [← b.sum_repr x, map_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
    exact mul_comm _ _
  rw [← funext (fun p => eq (fderiv ℝ (F p) x))]
  exact aestronglyMeasurable_fun_sum _ (fun i _ => (ap _).smul aestronglyMeasurable_const)

variable [IsProbabilityMeasure μ]

lemma integrable (h : Regular μ F) (x : E) : Integrable (fun p => F p x) μ := by
  obtain ⟨b,hb⟩ := h.bound
  exact Integrable.of_bound (h.meas x).aestronglyMeasurable b (.of_forall fun p => hb p x)

private lemma abs_mean {f : P → ℝ} {c : ℝ} (h : ∀ᵐ p ∂μ, |f p| ≤ c) :
    |∫ p, f p ∂μ| ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (f := f) h

lemma endpoint (h : Regular μ F) {x : E} {t c : ℝ} (hc : ∀ p, |F p x - t| ≤ c) :
    |average μ F x - t| ≤ c := by
  simpa [integral_sub (h.integrable x) (integrable_const t), average] using
    (abs_mean (μ := μ) (f := fun p => F p x - t) (.of_forall hc))

variable [FiniteDimensional ℝ E]

lemma hasDeriv (h : Regular μ F) (x : E) :
    Integrable (fun p => fderiv ℝ (F p) x) μ ∧
    HasFDerivAt (average μ F) (∫ p, fderiv ℝ (F p) x ∂μ) x := by
  obtain ⟨K,hK⟩ := h.lip
  refine hasFDerivAt_integral_of_dominated_loc_of_lip (F := fun x p => F p x)
    univ_mem (.of_forall fun y => (h.meas y).aestronglyMeasurable)
    (h.integrable x) (h.meas' x) (.of_forall fun p => ?_) (integrable_const (K:ℝ))
    ((h.smooth x).mono fun _ hp => (hp.differentiableAt (by simp)).hasFDerivAt)
  simpa [lipschitzOnWith_univ] using hK p

lemma nice (h : Regular μ F) : Nice (average μ F) := by
  obtain ⟨K,hK⟩ := h.lip
  obtain ⟨b,hb⟩ := h.bound
  refine ⟨⟨b, fun x => abs_mean (.of_forall fun p => hb p x)⟩,
    ⟨K,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩,
    contDiff_one_iff_fderiv.mpr ⟨fun x => (h.hasDeriv x).2.differentiableAt, ?_⟩⟩
  · rw [Real.dist_eq, average, average, ← integral_sub (h.integrable _) (h.integrable _)]
    exact abs_mean (.of_forall fun p => (hK p).dist_le_mul x y)
  rw [funext (fun x => (h.hasDeriv x).2.fderiv)]
  refine continuous_iff_continuousAt.mpr fun x =>
    continuousAt_of_dominated (.of_forall h.meas')
      (.of_forall fun _ => .of_forall fun p => norm_fderiv_le_of_lipschitz ℝ (hK p))
      (integrable_const (K:ℝ)) ((h.smooth x).mono fun _ hp => hp.continuousAt_fderiv (by simp))

lemma along (h : Regular μ F) (x v : E) :
    fderiv ℝ (average μ F) x v = ∫ p, fderiv ℝ (F p) x v ∂μ := by
  rw [(h.hasDeriv x).2.fderiv, ContinuousLinearMap.integral_apply (h.hasDeriv x).1]

private lemma along_int (h : Regular μ F) (x v : E) :
    Integrable (fun p => fderiv ℝ (F p) x v) μ :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (h.hasDeriv x).1

lemma compare (h : Regular μ F) {G : Z → P → E → ℝ} (g : ∀ z, Regular μ (G z))
    {v : E} {w : Z → E} {ε : ℝ} {x : E}
    (hc : ∀ᵐ p ∂μ, Compare (F p) (fun z => G z p) v w ε x) :
    Compare (average μ F) (fun z => average μ (G z)) v w ε x := by
  simp only [Compare, h.along, fun z => (g z).along]
  have gi := fun z => (g z).along_int x (w z)
  rw [← integral_finsetSum _ (fun z _ => gi z),
    ← integral_sub (h.along_int x v) (integrable_finsetSum _ (fun z _ => gi z))]
  exact abs_mean hc

end Regular

lemma Nice.segment {f : E → ℝ} (h : Nice f) (x v : E) :
    ∫ t in (0:ℝ)..1, fderiv ℝ f (x + t • v) v = f (x + v) - f x := by
  have hseg (t : ℝ) : HasDerivAt (fun u : ℝ => x + u • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  have hder (t : ℝ) := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hseg t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)]
  · simp
  · have := (contDiff_one_iff_fderiv.mp h.smooth).2
    exact Continuous.intervalIntegrable (by fun_prop) _ _

variable {ι : Type*} [Fintype ι]

def theta (W : ι → E) (s : ι → UnitAddCircle) := ∑ i, rep (s i) • W i

def translate (W : ι → E) (f : E → ℝ) (s : ι → UnitAddCircle) (x : E) :=
  f (x + theta W s)

def bar (W : ι → E) (f : E → ℝ) := average volume (translate W f)

local notation "T" => UnitAddCircle

-- Integrate one coordinate first (via translating it by an extra Haar variable).
private lemma vary_integral [DecidableEq ι] {u : (ι → T) → ℝ}
    (h : Integrable u) (i : ι)
    (hz : ∀ s : ι → T, ∫ t : T, u (s + (Pi.single i t : ι → T)) = 0) :
    ∫ s, u s = 0 := by
  let f (t : T) (s : ι → T) := s + (Pi.single i t : ι → T)
  have hf : MeasurePreserving (Function.uncurry f) (volume.prod volume) volume :=
    (measurePreserving_snd (μ := volume)).comp
      ((MeasurePreserving.id volume).skew_product (g := f)
        (measurable_snd.add ((continuous_single i).measurable.comp measurable_fst))
        (.of_forall fun _ => (measurePreserving_add_right _ _).map_eq))
  simpa [f, integral_add_right_eq_self, hz] using
    integral_integral_swap (f := fun t s => u (f t s)) (hf.integrable_comp_of_integrable h)

variable [FiniteDimensional ℝ E] {f : E → ℝ}

lemma Nice.regular (h : Nice f) (W : ι → E) : Regular volume (translate W f) := by
  obtain ⟨K,hK⟩ := h.lip
  obtain ⟨b,hb⟩ := h.bound
  refine ⟨⟨b,fun _ _ => hb _⟩, ⟨K,fun _ => LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩,
    fun x => ?_, fun _ => .of_forall fun _ => ?_⟩
  · unfold translate
    apply (hK.dist_le_mul ..).trans
    rw [dist_add_right]
  · borelize E
    unfold translate theta
    exact h.smooth.continuous.measurable.comp (by fun_prop)
  · exact h.smooth.contDiffAt.comp _ (by fun_prop)

omit [FiniteDimensional ℝ E] in
private lemma translate_deriv (W : ι → E) (x : E) (s : ι → T) :
    fderiv ℝ (translate W f s) x = fderiv ℝ f (x + theta W s) := fderiv_comp_add_right _

lemma Nice.period (h : Nice f) (W : ι → E) (x : E) (i : ι) (hi : Function.Periodic f (W i)) :
    fderiv ℝ (bar W f) x (W i) = 0 := by
  classical
  rw [bar, (h.regular W).along]
  apply vary_integral ((h.regular W).along_int _ _) i
  intro s
  let y := x + ∑ j ∈ univ.erase i, rep (s j) • W j
  have eq (t : T) : x + theta W (s + (Pi.single i t : ι → T)) =
      y + rep (s i + t) • W i := by
    rw [theta, ← sum_erase_add _ _ (mem_univ i), Pi.add_apply, Pi.single_eq_same, ← add_assoc]
    unfold y
    congr 2
    exact sum_congr rfl (fun j hj => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (mem_erase.mp hj).1, add_zero])
  simp_rw [translate_deriv, eq]
  rw [integral_add_left_eq_self (fun t => fderiv ℝ f (y + rep t • W i) (W i)),
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  calc
    _ = ∫ t in (0:ℝ)..1, fderiv ℝ f (y + t • W i) (W i) := by
      refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
      rw [Set.uIoo_of_le zero_le_one] at ht
      rw [rep_coe ⟨ht.1.le,ht.2⟩]
    _ = 0 := by rw [h.segment, hi, sub_self]

lemma Nice.motion (h : Nice f) {g : Z → E → ℝ} (hg : ∀ z, Nice (g z))
    (W : ι → E) {v : E} {w : Z → E} {ε : ℝ}
    (hc : ∀ x, Compare f g v w ε x)
    (hp : ∀ z, w z ∈ Submodule.span ℝ (W '' {i | Function.Periodic (g z) (W i)})) :
    |bar W f v - bar W f 0| ≤ ε := by
  have hd (x : E) : |fderiv ℝ (bar W f) x v| ≤ ε := by
    have hz (z : Z) : fderiv ℝ (bar W (g z)) x (w z) = 0 := by
      change w z ∈ (fderiv ℝ (bar W (g z)) x).ker
      refine Submodule.span_le.mpr ?_ (hp z)
      rintro _ ⟨i,hi,rfl⟩
      exact (hg z).period W x i hi
    have hb : Compare (bar W f) (fun z => bar W (g z)) v w ε x := by
      refine (h.regular W).compare (fun z => (hg z).regular W) (.of_forall fun s => ?_)
      simp only [Compare, translate_deriv]
      exact hc _
    simpa [Compare, hz] using hb
  have hn : Nice (bar W f) := (h.regular W).nice
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun t => fderiv ℝ (bar W f) (0 + t • v) v) (fun t _ => hd _)
  rw [hn.segment] at hb
  simpa using hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube
