module

public import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.Fourier.RectangularTorus.Series
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Localization and Fourier truncation for synthesis

Shared tools.
* Localization identity, writing a curl as sum of brackets.
* Using Bogovskii for the potential and trimming.
* Truncating compact fields (on a sufficiently large cube).
* Curl decomposition into transverse waves.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis.Build

open Set Metric Filter
open scoped ContDiff FastVector

/-! ## Invertible strain -/

def ones : R3 := WithLp.toLp _ (fun _ => (1 : ℝ))

/-- Invertible strain, also a directional derivative of `Q`. -/
def D : R3 →L[ℝ] R3 := strain ones

def invD : R3 →L[ℝ] R3 := (2⁻¹ : ℝ) • (D - .id ..)

theorem D_apply (x : R3) (i : Fin 3) :
    D x i = x (i + 1) + x (i + 2) := by
  rw [D, strain_apply, add_comm]
  simp [ones]

theorem invD_mul : invD * D = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change (2⁻¹ : ℝ) • (D (D x) - D x) = x
  ext i
  fin_cases i <;> simp +decide [D_apply] <;> ring

theorem mul_invD (x : R3) : D (invD x) = x := by
  change D ((2⁻¹ : ℝ) • (D x - x)) = x
  rw [map_smul, map_sub]
  exact DFunLike.congr_fun invD_mul x

theorem transp_invD (x : R3) : transp D (transp invD x) = x := by
  change (transp D * transp invD) x = x
  rw [← transp_mul, invD_mul, transp_one]
  rfl

theorem D_harmonic : IsHarGrad3 D := by
  convert ((Q_harmonic.rescale ones 1).add ((Q_harmonic.rescale (-ones) 1).smul (-1))).smul
    (2⁻¹) using 1
  funext x
  simp [Q_eq, D]
  rw [strain_symm x ones]
  module

theorem const_D (a : R3) :
    lieBracket (fun _ => invD a) D = fun _ => a := by
  funext x
  rw [lieBracket_op.const_left, advect_eq_fderiv, D.fderiv, mul_invD]

/-! ## Localization -/

/-- Slots indexing localization brackets. -/
abbrev Slot := Option (Fin 3)

/-- Field in the first entry of a localization bracket. -/
def slot : Slot → R3 → R3
  | none => D
  | some i => fun _ => -unitVec i

/-- Component of D. -/
def component (i : Fin 3) : R3 →L[ℝ] ℝ := (EuclideanSpace.proj i).comp D

/-- Scalar multipliers used in localization. -/
def factor : Slot → R3 → ℝ
  | none => fun _ => 1
  | some i => component i

/-- The potential to curl in the second entry of the bracket,
computed from an original potential B. -/
def test (s : Slot) (B : R3 → R3) (x : R3) : R3 :=
  factor s x • transp invD (B x)

theorem slot_harmonic : ∀ s, IsHarGrad3 (slot s)
  | none => D_harmonic
  | some _ => .const _

theorem factor_smooth : ∀ s, ContDiff ℝ ∞ (factor s)
  | none => contDiff_const
  | some i => (component i).contDiff

section

variable {B : R3 → R3} (hB : ContDiff ℝ ∞ B)
include hB

theorem test_smooth (s) : ContDiff ℝ ∞ (test s B) :=
  (factor_smooth s).smul ((transp invD).contDiff.comp hB)

-- One-form identity. The advective terms cancel leaving Dᵀ applied
-- to the potential A of slot `none` (chosen so the result is B).
private theorem localize_potential (x : R3) :
    ∑ s : Slot, lieOne (slot s) (test s B) x = B x := by
  let A := transp invD ∘ B
  have hA : DifferentiableAt ℝ A x :=
    (transp invD).differentiableAt.comp x (hB.differentiable (by simp) x)
  have he (i) : lieOne (slot (some i)) (test (some i) B) x = -(D x i • partialDeriv i A x) := by
    rw [slot, lieOne_op.const_left, advect_eq_fderiv, map_neg]
    change -partialDeriv i (fun y => component i y • A y) x = _
    rw [partialDeriv_smul i (component i).differentiableAt hA, partialDeriv_linear,
      show component i (unitVec i) = 0 from strain_tr _ _, zero_smul, zero_add]
    rfl
  have ht : test none B = A := by funext y; exact one_smul ℝ _
  rw [Fintype.sum_option, ht, slot, lieOne, jacobian_eq_fderiv, D.fderiv]
  simp only [he, Finset.sum_neg_distrib]
  change advect D A x + transp D (transp invD (B x)) + -advect D A x = _
  rw [transp_invD]
  abel

-- Lie differentiation commutes with exterior derivative.
theorem localize_base :
    ∑ s : Slot, lieBracket (slot s) (curl (test s B)) = curl B := by
  funext x
  have hj (s : Slot) : ContDiff ℝ ∞ (lieOne (slot s) (test s B)) :=
    contDiff_trAdv (hu := (slot_harmonic s).smooth) lieOne_op (test_smooth hB s) (by simp)
  conv_rhs => rw [← funext (localize_potential hB)]
  rw [curl_op.sum (fun s _ => (hj s).differentiable (by simp) x), Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  have h : (2 : ℕ∞ω) ≤ ∞ := nat_le_infty 2
  rw [curl_lieOne ((slot_harmonic s).smooth.contDiffAt.of_le h)
      ((test_smooth hB s).contDiffAt.of_le h),
    lieTwo_of_coordDivergence_zero (congrFun (slot_harmonic s).sol x)]

end

variable {U K : Set R3} {u v w u' v' : R3 → R3}

theorem support_of_zero (hK : IsClosed K) (h : ∀ x ∉ K, u x = 0) :
    tsupport u ⊆ K :=
  closure_minimal (fun x hx => by_contra fun hn => hx (h x hn)) hK

theorem zero_of_support (h : tsupport u ⊆ K) {x : R3} (hx : x ∉ K) :
    u x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => hx (h hm)

theorem bracket_eqOn (hU : IsOpen U) (hu : EqOn u u' U) (hv : EqOn v v' U) :
    EqOn (lieBracket u v) (lieBracket u' v') U := fun _ hx =>
  lieBracket_op.congr (hu.eventuallyEq_of_mem (hU.mem_nhds hx))
    (hv.eventuallyEq_of_mem (hU.mem_nhds hx))

theorem bracket_replace_right (hU : IsOpen U) (hu : tsupport u ⊆ U) (hv : EqOn v w U) :
    lieBracket u v = lieBracket u w := by
  funext x
  by_cases hx : x ∈ U
  · exact bracket_eqOn hU (fun _ _ => rfl) hv hx
  · exact (zero_of_support (lieBracket_op.tsupport_left.trans hu) hx).trans
      (zero_of_support (lieBracket_op.tsupport_left.trans hu) hx).symm

theorem bracket_replace_left (hU : IsOpen U) (hu : tsupport u ⊆ U) (hv : EqOn v w U) :
    lieBracket v u = lieBracket w u := by
  rw [lieBracket_skew, lieBracket_skew w, bracket_replace_right hU hu hv]

theorem test_support {B : R3 → R3} {s} : tsupport (test s B) ⊆ tsupport B :=
  support_of_zero (isClosed_tsupport _) fun x hx => by
    rw [test, image_eq_zero_of_notMem_tsupport hx, map_zero, smul_zero]

/-- Localization identity. A target field (presented as curl)
is written as a sum of brackets against slots; slot fields need
only be realized near the given potential's support. -/
theorem localize {B : R3 → R3} (hB : ContDiff ℝ ∞ B)
    (hU : IsOpen U) (h : tsupport B ⊆ U)
    {w : Slot → R3 → R3} (hw : ∀ s, EqOn (w s) (slot s) U) :
    ∑ s, lieBracket (w s) (curl (test s B)) = curl B := by
  rw [← localize_base hB]
  exact Finset.sum_congr rfl fun s _ =>
    bracket_replace_left hU (curl_op.tsupport_subset.trans (test_support.trans h)) (hw s)

/-! ## Qualitative consequences of Bogovskii API -/

section
variable {a : R3} {r R : ℝ} {v : R3 → R3}

theorem bog_potential (hr : 0 < r) (hv : ContDiff ℝ ∞ v) (hd : coordDivergence v = 0)
    (hs : tsupport v ⊆ closedBall a r) :
    ContDiff ℝ ∞ (bogCurl a r v) ∧
      tsupport (bogCurl a r v) ⊆ closedBall a r ∧ curl (bogCurl a r v) = v := by
  have hs' : Function.support v ⊆ closedBall a r := subset_closure.trans hs
  exact ⟨(Bog.bogCurl_est ℝ a hr).global le_rfl hv,
    closure_minimal (Bog.support_bogCurl hr hs') isClosed_closedBall,
    Bog.curl_bogCurl_solution hr (hv.of_le (by simp)) hs' hd⟩

theorem trim_sol (hr : 0 < r) (h : r < R) (hv : IsHarGrad3 v) :
    coordDivergence (trim a r R v) = 0 :=
  Bog.trim_solution hr h (fun _ _ => hv.smooth.contDiffAt.of_le (by simp))
    (fun _ _ => congrFun hv.sol _)

theorem trim_support (hr : 0 < r) (h : r < R) :
    tsupport (trim a r R v) ⊆ closedBall a R :=
  closure_minimal (Bog.trim_support hr h) isClosed_closedBall

theorem trim_eqOn (hr : 0 < r) (h : r < R) : EqOn (trim a r R v) v (ball a r) :=
  (Bog.trim_inside hr h).mono ball_subset_closedBall

end

/-! ## Truncation estimates -/

section Trunc

variable {d : ℕ} {L : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V d → E}

theorem unit_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g)
    {k : ℕ} {x : E} {ε : ℝ}
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ ε / (k + 1)) :
    JetBoundAt k 1 1 g x ε := by
  simpa only [mul_div_cancel₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)] using
    jetAt_unit (hg.contDiffAt.of_le (nat_le_infty k)) h

variable {r : ℝ} (hL : 0 < L) (hr : r < L / 2)
  (hs : Function.support f ⊆ closedBall 0 r)
include hL hr hs

private theorem trunc_periodize (N) :
    perTrunc L N (periodize L f) = perTrunc L N f := by
  have he : perHartley L (periodize L f) = perHartley L f :=
    funext fun _ => perAvg_congr fun _ hx =>
      congrArg (_ • ·) (periodize_eventuallyEq hL hr hs hx).eq_of_nhds
  funext x
  rw [perTrunc, perTrunc, he]

private theorem error_periodize (j N) {x} (hx : x ∈ perBox L) :
    iteratedFDeriv ℝ j (periodize L f - perTrunc L N (periodize L f)) x =
      iteratedFDeriv ℝ j (f - perTrunc L N f) x := by
  rw [trunc_periodize hL hr hs]
  have h := periodize_eventuallyEq hL hr hs hx
  exact ((h.sub (EventuallyEq.refl ..)).iteratedFDeriv ℝ j).eq_of_nhds

variable [CompleteSpace E] (hf : ContDiff ℝ ∞ f)
include hf

/-- Quantitative tail to use for high accuracy, actual frequency scale T. -/
theorem error_norm {m : ℕ} (hm : d < m) (j : ℕ) {A T : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ (m + j) f x‖ ≤ A)
    (hT : 1 ≤ L * T) {x} (hx : x ∈ perBox L) :
    ‖iteratedFDeriv ℝ j (f - perTrunc L ⌊L * T⌋₊ f) x‖ ≤
      8 * (5 * (L * T)) ^ d * T⁻¹ ^ m * A := by
  rw [← error_periodize hL hr hs j _ hx,
    show T⁻¹ = L / (L * T) by rw [← div_div, div_self hL.ne', one_div]]
  apply perTrunc_error_const hL j hm (contDiff_periodize hL hr hs (hf.of_le (nat_le_infty _)))
    (isPer_periodize L f) hT _ (Nat.lt_floor_add_one _).le
  intro y hy
  rw [((periodize_eventuallyEq hL hr hs hy).iteratedFDeriv ℝ _).eq_of_nhds]
  exact hb y

/-- Qualitative tail. -/
theorem error_small (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, JetBoundOn k 1 1 (f - perTrunc L N f) (perBox L) ε := by
  let g := periodize L f
  have hg : ContDiff ℝ ∞ g := contDiff_periodize hL hr hs hf
  have hδ : 0 < ε / (k + 1) := by positivity
  have ev := eventually_all.mpr fun j : Fin (k + 1) => Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_iteratedFDeriv_perTrunc hL j (hg.of_le (nat_le_infty _))
      (isPer_periodize L f)) _ hδ
  obtain ⟨N, hN⟩ := ev.exists
  refine ⟨N, fun x hx => unit_jet (hf.sub (contDiff_perTrunc ..)) (fun j hj => ?_)⟩
  change ‖iteratedFDeriv ℝ j (f - perTrunc L N f) x‖ ≤ _
  rw [← error_periodize hL hr hs j _ hx,
    iteratedFDeriv_sub_apply (hg.contDiffAt.of_le (nat_le_infty j))
      (contDiff_perTrunc ..).contDiffAt,
    ← dist_eq_norm]
  exact (hN ⟨j, Nat.lt_succ_of_le hj⟩ x).le

end Trunc

/-! ## Real waves -/

def cas (t : ℝ) := Real.cos t + Real.sin t

theorem smooth_cas : ContDiff ℝ ∞ cas :=
  Real.contDiff_cos.add Real.contDiff_sin

theorem perCas_cas {d : ℕ} (L : ℝ) (k : Fin d → ℤ) (x : V d) :
    perCas L k x = cas (dot (perFreq L k) x) := by
  simp [perCas, perChar, cas]

abbrev Modes (d N : ℕ) := ↥(perModes d N)

theorem modes_nonempty (d N : ℕ) : Nonempty (Modes d N) :=
  ⟨⟨0, by simp⟩⟩

theorem perTrunc_modes {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (N : ℕ) (f : V d → E) (x : V d) :
    perTrunc L N f x = ∑ k : Modes d N, perCas L k x • perHartley L f k :=
  (Finset.sum_attach _ (fun k => perCas L k x • perHartley L f k)).symm

variable (L : ℝ) (f : R3 → R3) (k : Fin 3 → ℤ)

/-- Transverse amplitude after taking curl. -/
def amp : R3 := cross (perFreq L k) (perHartley L f k)

/-- Transverse wave after taking curl. -/
def wave (x : R3) : R3 := perCas L (-k) x • amp L f k

theorem transverse_amp {a : R3} (ha : perFreq L k = ‖perFreq L k‖ • a) :
    dot a (amp L f k) = 0 := by
  rw [amp, ha, cross_smul_left, dot_smul_right, dot_cross_self_left, mul_zero]

theorem wave_cas {a : R3} (ha : perFreq L k = ‖perFreq L k‖ • a) :
    wave L f k = fun x => cas (-‖perFreq L k‖ * dot a x) • amp L f k := by
  funext x
  rw [wave, ← perCas_neg_right, perCas_cas, dot_neg_right, neg_mul]
  conv_lhs => rw [ha, dot_smul_left]

theorem wave_smooth : ContDiff ℝ ∞ (wave L f k) :=
  (contDiff_perCas ..).smul contDiff_const

theorem wave_eq_curl (x) :
    wave L f k x = curl (fun y => perCas L k y • perHartley L f k) x := by
  have hg : grad (perCas L k) x = perCas L (-k) x • perFreq L k := by
    ext i
    change partialDeriv i (perCas L k) x = perCas L (-k) x * perFreq L k i
    rw [partialDeriv_perCas, mul_comm]
  rw [curl_smul ((contDiff_perCas ..).differentiable one_ne_zero x) (differentiableAt_const _),
    curl_op.const, smul_zero, add_zero, hg, cross_smul_left, wave, amp]

theorem waves (N : ℕ) :
    curl (perTrunc L N f) = ∑ k : Modes 3 N, wave L f k := by
  funext x
  rw [funext (perTrunc_modes L N f), Finset.sum_apply, curl_op.sum]
  · simp_rw [wave_eq_curl]
  · exact fun k _ =>
      ((contDiff_perCas ..).differentiable one_ne_zero x).smul (differentiableAt_const _)

theorem bracket_waves (u : R3 → R3) (N : ℕ) :
    lieBracket u (curl (perTrunc L N f)) =
      ∑ k : Modes 3 N, lieBracket u (wave L f k) := by
  funext x
  rw [waves, Finset.sum_apply]
  rw [Finset.sum_fn]
  exact lieBracket_op.sum_right u (fun k _ => (wave_smooth ..).differentiable (by simp) x)

/-! ## Error budgets at low orders -/

variable {U : Set R3} {u v w : R3 → R3} {A ε : ℝ}

theorem curl_diff (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (h : JetBoundOn 3 1 1 (v - w) U ε) :
    JetBoundOn 2 1 1 (curl v - curl w) U (9 * ε) := by
  have he : curl (v - w) = curl v - curl w := funext fun x =>
    curl_op.sub_pi (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)
  rw [← he, show (9 : ℝ) = 3 * pdCost 2 1 1 by norm_num [pdCost]]
  exact fun x hx => (h x hx).curl zero_lt_one

theorem bracket_diff (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hs : tsupport u ⊆ U) (hu : JetBoundOn 2 1 1 u U A)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (h : JetBoundOn 2 1 1 (v - w) U ε) :
    JetBoundOn 1 1 1 (lieBracket u v - lieBracket u w) univ (12 * A * ε) := by
  have he : lieBracket u (v - w) = lieBracket u v - lieBracket u w := funext fun x =>
    lieBracket_op.sub_right_pi u (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)
  rw [← he]
  intro x _
  by_cases hx : x ∈ U
  · exact ((hu x hx).lieBracket (h x hx) zero_lt_one).weaken
      (le_of_eq (by norm_num [pdCost]))
  · exact (JetBoundAt.zero_of_notMem fun h' => hx (hs (lieBracket_op.tsupport_left h'))).weaken
      (by positivity)

end VorticityPreparation.PotentialSynthesis.Build

end

end OAI.MathematicalPhysics.NavierStokes
