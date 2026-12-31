module

public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.MeasureTheory.Measure.ProductOrZero
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PhysicalMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Estimates in physical variables

Part of the Fourier foundations.

Weighted torus norms of real fields, via scalar projections.
For a finite-dimensional target, equivalent to componentwise
bounds in any basis; the dual definition makes many estimates
dimension-independent. We always require continuous periodicity.

* Scalarization, complex case, equivalence with L² for trivial weight.
* Lifting frequency operators (`Physical.lift`) and bounds.
* If `Fits w⁻¹ 1`, evaluation and equicontinuity, compactness
  of balls (finite dimensional). Strong convergence in lower weights.
* Integrating dominated families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ComplexConjugate

open MeasureTheory
open scoped FastInstances FastInstances.Normed

variable {n : ℕ} {w z : Wt (Λ n)} {r s t c : ℝ}
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V n → E}

/-! ## Scalar projections -/

theorem rayAnalyze_def (L : E →L[ℝ] ℝ) (f : V n → E) :
    rayAnalyze L f = analyze (fun x => ↑(L (f x))) := rfl

theorem flipConj_ray (L : E →L[ℝ] ℝ) (f : V n → E) :
    flipConj (rayAnalyze L f) = rayAnalyze L f := by
  rw [rayAnalyze_def, flipConj_analyze]
  exact congrArg analyze (funext fun _ => Complex.conj_ofReal _)

theorem TorBall.test (hf : TorBall w f r) {L : E →L[ℝ] ℝ} (h : ‖L‖ ≤ 1) :
    Ball w (rayAnalyze L f) r :=
  (hf.ray L).mono (mul_le_of_le_one_left hf.nonneg h)

theorem TorBall.of_test (hp : TPer f) (hc : Continuous f)
    (h : ∀ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 → Ball w (rayAnalyze L f) r) : TorBall w f r := by
  refine ⟨hp, hc, (h 0 (by simp)).nonneg, fun L => ?_⟩
  by_cases hL : L = 0
  · subst L
    simpa [← Pi.zero_def] using (Ball.zero (w := w))
  have hx := (h (‖L‖⁻¹ • L) (by simp [norm_smul, hL])).smul (‖L‖ : ℂ)
  rw [rayAnalyze_def, ← map_smul] at hx
  simpa [Pi.smul_def, ← Complex.ofReal_mul, ← mul_assoc, hL] using hx

private theorem dual_repr (x : E) : ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧ L x = ‖x‖ :=
  exists_dual_vector'' ℝ x

theorem real_dual_ext {x y : E} (h : ∀ L : E →L[ℝ] ℝ, L x = L y) : x = y := by
  obtain ⟨L, -, hL⟩ := dual_repr (x - y)
  rw [map_sub, h, sub_self] at hL
  exact sub_eq_zero.mp (norm_eq_zero.mp hL.symm)

theorem real_dual_norm {x : E} (h : ∀ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 → ‖L x‖ ≤ r) : ‖x‖ ≤ r := by
  obtain ⟨L, hL, hx⟩ := dual_repr x
  simpa [hx] using h L hL

theorem eq_of_ray (pf : TPer f) (cf : Continuous f) (pg : TPer g) (cg : Continuous g)
    (h : ∀ L : E →L[ℝ] ℝ, rayAnalyze L f = rayAnalyze L g) : f = g := by
  funext x
  refine real_dual_ext fun L => Complex.ofReal_injective ?_
  let l := Complex.ofRealCLM.comp L
  exact congrFun (eq_of_analyze (pf.map l) (l.continuous.comp cf)
    (pg.map l) (l.continuous.comp cg) (h L)) x

theorem TorBall.eq_zero (hf : TorBall w f 0) : f = 0 :=
  eq_of_ray hf.per hf.continuous TPer.zero continuous_zero fun L => by
    rw [map_zero]
    apply Ball.eq_zero
    simpa using hf.ray L

theorem torGauge_separated (w : Wt (Λ n)) : (torGauge (E := E) w).Separated :=
  fun _ h => TorBall.eq_zero h

theorem TorBall.contract (hf : TorBall w f r) {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) :
    TorBall w (fun x => A (f x)) r :=
  (hf.clm A).mono (mul_le_of_le_one_left hf.nonneg hA)

theorem TorBall.isometry (hf : TorBall w f r) (A : E →ₗᵢ[ℝ] F) :
    TorBall w (fun x => A (f x)) r :=
  hf.contract A.norm_toContinuousLinearMap_le

theorem torBall_isometry_iff (A : E →ₗᵢ[ℝ] F) :
    TorBall w (fun x => A (f x)) r ↔ TorBall w f r := by
  refine ⟨fun hf => TorBall.of_test (fun x k => A.injective (hf.per x k))
    (A.isEmbedding.continuous_iff.mpr hf.continuous) ?_, fun h => h.isometry A⟩
  intro L hL
  let B := A.equivRange.symm.toLinearIsometry
  let L' := L.comp B.toContinuousLinearMap
  obtain ⟨M, hM, hm⟩ := exists_extension_norm_eq A.range L'
  have hm' : ‖M‖ ≤ 1 :=
    hm.trans_le <| (L.opNorm_comp_le _).trans <| le_trans
      (mul_le_of_le_one_right (norm_nonneg _) B.norm_toContinuousLinearMap_le) hL
  have h (y) : M (A y) = L y :=
    (hM (A.equivRange y)).trans (congrArg L (A.equivRange.symm_apply_apply y))
  simpa only [rayAnalyze_def, h] using hf.test hm'

theorem TorBall.analyze_real {u : V n → ℝ} (hu : TorBall w u r) :
    Ball w (analyze fun x => ↑(u x)) r :=
  hu.test (L := ContinuousLinearMap.id ℝ ℝ) (by simp)

theorem torBall_real_iff {u : V n → ℝ} :
    TorBall w u r ↔ TPer u ∧ Continuous u ∧ Ball w (analyze fun x => ↑(u x)) r := by
  refine ⟨fun h => ⟨h.per, h.continuous, h.analyze_real⟩, ?_⟩
  rintro ⟨hp, hc, h⟩
  refine ⟨hp, hc, h.nonneg, fun L => ?_⟩
  have e : (fun x => (L (u x) : ℂ)) = (L 1 : ℂ) • (fun x => (u x : ℂ)) := by
    funext x
    simpa [mul_comm] using congrArg Complex.ofReal (map_smul L (u x) 1)
  rw [e, map_smul]
  exact (h.smul _).mono (mul_le_mul_of_nonneg_right (by simpa using L.le_opNorm 1) h.nonneg)

theorem TorBall.smul_const {u : V n → ℝ} (hu : TorBall w u r) (v : E) :
    TorBall w (fun x => u x • v) (‖v‖ * r) := by
  have h := hu.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
  rw [ContinuousLinearMap.norm_smulRight_apply] at h
  simpa using h

theorem torBall_const (w : Wt (Λ n)) (v : E) :
    TorBall w (fun _ => v) (‖v‖ * w 0) := by
  have h : TorBall w (fun _ => (1 : ℝ)) (w 0) :=
    torBall_real_iff.mpr ⟨fun _ _ => rfl, continuous_const, by
      simpa [funext (analyze_const (n := n) 1)] using ball_unit w 0⟩
  simpa using h.smul_const v

/-! ## Complex scalars -/

theorem analyze_project_eq (L : E →L[ℝ] ℂ) (f : V n → E) :
    analyze (L ∘ f) = rayAnalyze (Complex.reCLM.comp L) f +
      Complex.I • rayAnalyze (Complex.imCLM.comp L) f := by
  rw [rayAnalyze_def, rayAnalyze_def, ← map_smul, ← map_add]
  refine congrArg analyze (funext fun x => ?_)
  simpa [mul_comm] using (Complex.re_add_im (L (f x))).symm

theorem TorBall.analyze_ball {u : V n → ℂ} (hu : TorBall w u r) :
    Ball w (analyze u) (2 * r) := by
  have hre : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx =>
      (Complex.abs_re_le_norm x).trans_eq hx
  have him : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx =>
      (Complex.abs_im_le_norm x).trans_eq hx
  change Ball w (analyze (ContinuousLinearMap.id ℝ ℂ ∘ u)) _
  rw [analyze_project_eq, two_mul]
  simpa using (hu.test hre).add ((hu.test him).smul Complex.I)

theorem TorBall.analyze_project (hf : TorBall w f r) (L : E →L[ℝ] ℂ) :
    Ball w (analyze (L ∘ f)) (2 * (‖L‖ * r)) :=
  (hf.clm L).analyze_ball

theorem Ball.re_analyze {u : V n → ℂ} (h : Ball w (analyze u) r)
    (hw : ∀ k, w (-k) = w k) :
    Ball w (analyze (fun x => ↑(u x).re)) r := by
  have h' := (h.add (h.flip_of_even hw)).smul (2⁻¹)
  rw [flipConj_analyze, ← map_add, ← map_smul] at h'
  simpa [Pi.smul_def, Pi.add_def, Complex.re_eq_add_conj, div_eq_inv_mul, ← two_mul] using h'

theorem Ball.torBall {u : V n → ℂ} (h : Ball w (analyze u) r)
    (hp : TPer u) (hc : Continuous u) (hw : ∀ k, w (-k) = w k) :
    TorBall w u r := by
  refine ⟨hp, hc, h.nonneg, fun L => ?_⟩
  let M := StrongDual.extendRCLike (𝕜 := ℂ) L
  have e (x) : L (u x) = ((M 1 • u) x).re := by
    rw [← StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L]
    change (M (u x)).re = (M 1 * u x).re
    congr 1
    simpa [mul_comm] using map_smul M (u x) 1
  simp only [e]
  apply re_analyze _ hw
  rw [map_smul]
  refine (h.smul _).mono (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  simpa using StrongDual.norm_extendRCLike_bound (𝕜 := ℂ) L 1

theorem Ball.torBall_synth {a : Arr (Λ n)} (ha : Ball w a r)
    (hs : Summable a) (hw : ∀ k, w (-k) = w k) :
    TorBall w (synth a) r := by
  apply torBall _ (tper_synth a) (continuous_synth hs) hw
  rwa [analyze_synth hs]

theorem Ball.torBall_sob {u : V n → ℂ} (h : Ball (sob s) (analyze u) r)
    (hp : TPer u) (hc : Continuous u) : TorBall (sob s) u r :=
  h.torBall hp hc (by simp)

/-! ## Coordinates -/

theorem TorBall.apply {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {u : V n → (i : ι) → G i} (hu : TorBall w u r) (i : ι) :
    TorBall w (fun x => u x i) r :=
  (tor_pi_exact.mp hu).2 i

section
variable {I : Type} [Fintype I] {u : V n → I → ℂ}

theorem TorBall.vanalyze_ball (hu : TorBall w u r) :
    Ball w.fiber (vanalyze u) (Fintype.card I * (2 * r)) := by
  have h := Ball.of_pr (x := vanalyze u) (a := fun _ => 2 * r)
    (fun i => (hu.apply i).analyze_ball)
  simpa using h

theorem TorBall.vanalyze_sob (hu : TorBall (sob s) u r) :
    Ball (vsob s) (vanalyze u) (Fintype.card I * (2 * r)) :=
  hu.vanalyze_ball

theorem Ball.torBall_vec (h : Ball w.fiber (vanalyze u) r)
    (hp : TPer u) (hc : Continuous u) (hw : ∀ k, w (-k) = w k) :
    TorBall w u r :=
  tor_pi_exact.mpr ⟨h.nonneg, fun i =>
    Ball.torBall (h.pr i) (hp.map (· i)) ((continuous_apply i).comp hc) hw⟩

theorem Ball.torBall_vsob (h : Ball (vsob s) (vanalyze u) r)
    (hp : TPer u) (hc : Continuous u) : TorBall (sob s) u r :=
  Ball.torBall_vec h hp hc (by simp)

end

section
open scoped Extensions.Matrix
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

variable {I J : Type*} [Fintype I] [Fintype J] {u : V n → Matrix I J E}

theorem tor_matrix_exact :
    TorBall w u r ↔ 0 ≤ r ∧ ∀ i j, TorBall w (fun x => u x i j) r := by
  change TorBall w (fun x => (fun i j => u x i j)) r ↔ _
  rw [tor_pi_exact]
  exact and_congr_right fun hr => forall_congr' fun _ =>
    tor_pi_exact.trans (and_iff_right hr)

theorem TorBall.mat_apply (hu : TorBall w u r) (i : I) (j : J) :
    TorBall w (fun x => u x i j) r :=
  (tor_matrix_exact.mp hu).2 i j

theorem TorBall.manalyze_ball {I J : Type} [Fintype I] [Fintype J]
    {M : V n → Matrix I J ℂ} (hM : TorBall w M r) (i : I) (j : J) :
    Ball w (fun k => manalyze M k i j) (2 * r) :=
  (hM.mat_apply i j).analyze_ball

end

theorem TorBall.of_clmEquiv (A : E ≃L[ℝ] F) (h : TorBall w (A ∘ f) r) :
    TorBall w f (‖A.symm.toContinuousLinearMap‖ * r) := by
  simpa using h.clm A.symm.toContinuousLinearMap

theorem TorBall.of_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {a : ι → ℝ} (h : ∀ i, TorBall w (fun x => b.coord i (f x)) (a i)) :
    TorBall w f (∑ i, ‖b i‖ * a i) := by
  have e : f = ∑ i, fun x => b.coord i (f x) • b i := by
    funext x
    rw [Finset.sum_apply]
    exact (b.sum_repr _).symm
  rw [e]
  exact sum (fun i _ => (h i).smul_const _)

theorem torGauge_mem_iff [FiniteDimensional ℝ E] :
    (torGauge w).mem f ↔ TPer f ∧ Continuous f ∧ ∀ L, Fits w (rayAnalyze L f) := by
  constructor
  · rintro ⟨r, hf : TorBall w f _⟩
    exact ⟨hf.per, hf.continuous, fun L => (hf.ray L).fits⟩
  · rintro ⟨hp, hc, h⟩
    let b := Module.finBasis ℝ E
    let L i := (b.coord i).toContinuousLinearMap
    choose a ha using fun i => h (L i)
    refine ⟨_, TorBall.of_basis (a := a) b fun i => torBall_real_iff.mpr ?_⟩
    exact ⟨hp.map _, (L i).continuous.comp hc, ha i⟩

/-! ## Weight one -/

private theorem test_le {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) (x : E) : ‖(L x : ℂ)‖ ≤ ‖x‖ := by
  rw [Complex.norm_real]
  exact (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

theorem torBall_of_bound (hp : TPer f) (hc : Continuous f) (h : ∀ x, ‖f x‖ ≤ r) :
    TorBall 1 f r :=
  TorBall.of_test hp hc fun L hL =>
    ball_analyze (Complex.continuous_ofReal.comp (L.continuous.comp hc))
      fun x => (test_le hL _).trans (h x)

theorem TorBall.one_dom_real {v : V n → ℝ} (hv : TorBall 1 v r)
    (hp : TPer f) (hc : Continuous f) (h : ∀ x, ‖f x‖ ≤ ‖v x‖) : TorBall 1 f r :=
  TorBall.of_test hp hc fun L hL =>
    ball_analyze_mono (memLp_tvol (Complex.continuous_ofReal.comp (L.continuous.comp hc)) _)
      (memLp_tvol (Complex.continuous_ofReal.comp hv.continuous) _)
      (.of_forall fun x => (test_le hL _).trans ((h x).trans_eq (Complex.norm_real _).symm))
      hv.analyze_real

theorem torBall_one_real_iff {u : V n → ℝ} (hp : TPer u) (hc : Continuous u) :
    TorBall 1 u r ↔ 0 ≤ r ∧ ∫ x, ‖u x‖ ^ 2 ∂tvol ≤ r ^ 2 := by
  rw [torBall_real_iff, and_iff_right hp, and_iff_right hc]
  simpa [Function.comp_def] using
    (ball_analyze_iff (r := r) (memLp_tvol (Complex.continuous_ofReal.comp hc) _))

omit [NormedSpace ℝ E] in
theorem torBall_norm_iff (hp : TPer f) (hc : Continuous f) :
    TorBall 1 (fun x => ‖f x‖) r ↔ 0 ≤ r ∧ ∫ x, ‖f x‖ ^ 2 ∂tvol ≤ r ^ 2 := by
  simpa using (torBall_one_real_iff (r := r) (hp.map _) hc.norm)

theorem torBall_of_integral (hp : TPer f) (hc : Continuous f)
    (hr : 0 ≤ r) (h : ∫ x, ‖f x‖ ^ 2 ∂tvol ≤ r ^ 2) : TorBall 1 f r :=
  ((torBall_norm_iff hp hc).mpr ⟨hr, h⟩).one_dom_real hp hc (by simp)

/-- A basis-dependent constant for comparing to L² (and bilinear estimates). -/
def frameCost (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : ℝ :=
  let b := Module.finBasis ℝ E
  ∑ i, ‖b i‖ * ‖(b.coord i).toContinuousLinearMap‖

theorem frameCost_nonneg (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    0 ≤ frameCost E :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem TorBall.one_norm [FiniteDimensional ℝ E] (hf : TorBall 1 f r) :
    TorBall 1 (fun x => ‖f x‖) (frameCost E * r) := by
  let b := Module.finBasis ℝ E
  let L i := (b.coord i).toContinuousLinearMap
  have hu i : TorBall 1 (‖b i‖ • (fun x => ‖L i (f x)‖)) (‖b i‖ * ‖L i‖ * r) := by
    have hi := hf.clm (L i)
    simpa [mul_assoc] using
      (hi.one_dom_real (hi.per.map _) hi.continuous.norm (by simp)).smul ‖b i‖
  have h := sum fun i (_ : i ∈ Finset.univ) => hu i
  rw [← Finset.sum_mul] at h
  refine h.one_dom_real (hf.per.map _) hf.continuous.norm fun x => ?_
  rw [norm_norm, Finset.sum_apply]
  conv_lhs => rw [← b.sum_repr (f x)]
  refine (norm_sum_le _ _).trans <| le_trans ?_ (le_abs_self _)
  exact Finset.sum_le_sum fun i _ => by rw [norm_smul]; exact (mul_comm ..).le

theorem TorBall.l2 [FiniteDimensional ℝ E] (hf : TorBall 1 f r) :
    ∫ x, ‖f x‖ ^ 2 ∂tvol ≤ (frameCost E * r) ^ 2 :=
  ((torBall_norm_iff hf.per hf.continuous).mp hf.one_norm).2

theorem TorBall.one_dom [FiniteDimensional ℝ E] (hf : TorBall 1 f r)
    {u : V n → F} (hp : TPer u) (hc : Continuous u)
    (h : ∀ x, ‖u x‖ ≤ ‖f x‖) : TorBall 1 u (frameCost E * r) :=
  hf.one_norm.one_dom_real hp hc fun x => by simpa using h x

/-! ## Action of operators

Suppose `T` is a real (flip-commuting) scalar Fourier operator,
`f` is a field. We can characterize outputs in the physical
domain by comparing Fourier coefficients after all real
projections. On a finite-dimensional fiber and assuming
summability, the output exists and equals `Physical.lift T f`.
-/

variable {T U : Op (Λ n) (Λ n)}

namespace Physical

/-- Fourier-side characterization of a physical output. -/
structure Sends (T : Op (Λ n) (Λ n)) (f g : V n → E) : Prop where
  per : TPer g
  continuous : Continuous g
  ray (L : E →L[ℝ] ℝ) : rayAnalyze L g = T (rayAnalyze L f)

theorem Sends.unique (h : Sends T f g) {g' : V n → E} (h' : Sends T f g') : g = g' :=
  eq_of_ray h.per h.continuous h'.per h'.continuous fun L => by rw [h.ray, h'.ray]

theorem sends_id (hp : TPer f) (hc : Continuous f) : Sends .id f f :=
  ⟨hp, hc, fun _ => rfl⟩

theorem Sends.map (h : Sends T f g) (A : E →L[ℝ] F) : Sends T (A ∘ f) (A ∘ g) :=
  ⟨h.per.map _, A.continuous.comp h.continuous, fun L => h.ray (L.comp A)⟩

theorem Sends.project (h : Sends T f g) (L : E →L[ℝ] ℂ) :
    analyze (L ∘ g) = T (analyze (L ∘ f)) := by
  rw [analyze_project_eq, analyze_project_eq, h.ray, h.ray, map_add, map_smul]

theorem Sends.complex {u v : V n → ℂ} (h : Sends T u v) : analyze v = T (analyze u) :=
  h.project (.id _ _)

theorem Sends.comp (h : Sends T f g) {f' : V n → E} (h' : Sends U f' f) :
    Sends (T ∘ₗ U) f' g :=
  ⟨h.per, h.continuous, fun L => by rw [h.ray, h'.ray]; rfl⟩

theorem Sends.sub (h : Sends T f g) {g' : V n → E} (h' : Sends U f g') :
    Sends (T - U) f (g - g') :=
  ⟨h.per.sub h'.per, h.continuous.sub h'.continuous, fun L => by
    rw [map_sub, h.ray, h'.ray]; rfl⟩

theorem Sends.sub_input (h : Sends T f g) {f' g' : V n → E} (h' : Sends T f' g') :
    Sends T (f - f') (g - g') :=
  ⟨h.per.sub h'.per, h.continuous.sub h'.continuous, fun L => by
    rw [map_sub, h.ray, h'.ray, map_sub, map_sub]⟩

theorem Sends.torBall (h : Sends T f g) (hf : TorBall w f r) (hT : Bd w z T c) :
    TorBall z g (c * r) :=
  TorBall.of_test h.per h.continuous fun L hL => by
    rw [h.ray]
    exact hT.ap (hf.test hL)

end Physical

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {u v : V n → G}

namespace Physical

/-- Formula for projection of lifted output, also when operator not real. -/
theorem lift_real (T : Op (Λ n) (Λ n)) (L : G →L[ℝ] ℝ) (u : V n → G) (x) :
    L (lift T u x) = (synth (T (rayAnalyze L u)) x).re := by
  rw [lift_eq]
  let S := synth ∘ₗ T ∘ₗ analyze
  let M := (Complex.ofRealCLM.comp L).toLinearMap
  change L (act S u x) = (S (M ∘ u) x).re
  rw [act_apply, project_expand, map_sum, map_sum, Finset.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply]
  change _ = ((L _ : ℂ) * _).re
  rw [Complex.re_ofReal_mul, smul_eq_mul, mul_comm]

theorem lift_natural_any {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (T : Op (Λ n) (Λ n)) (L : G →L[ℝ] H) (u : V n → G) :
    L ∘ lift T u = lift T (L ∘ u) := by
  funext x
  refine real_dual_ext fun M => ?_
  rw [lift_real T M (L ∘ u)]
  exact lift_real T (M.comp L) u x

theorem tper_lift (T : Op (Λ n) (Λ n)) (u : V n → G) : TPer (lift T u) :=
  fun x k => real_dual_ext fun L => by rw [lift_real, lift_real, tper_synth _ x k]

theorem Sends.eq_lift (h : Sends T u v) (hs : ∀ L, Summable (rayAnalyze L v)) :
    v = lift T u := by
  funext x
  refine real_dual_ext fun L => ?_
  let M := Complex.ofRealCLM.comp L
  have e : synth (rayAnalyze L v) = M ∘ v :=
    synth_analyze (h.per.map M) (M.continuous.comp h.continuous) (hs L)
  rw [lift_real, ← h.ray, e]
  rfl

theorem Sends.lift_comp (h : Sends T u v) (U : Op (Λ n) (Λ n)) :
    lift (U ∘ₗ T) u = lift U v := by
  funext x
  exact real_dual_ext fun L => by rw [lift_real, lift_real, h.ray]; rfl

theorem continuous_lift (h : ∀ L, Summable (T (rayAnalyze L u))) :
    Continuous (lift T u) := by
  rw [lift_eq, funext (act_apply _ u)]
  refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
  exact Complex.continuous_re.comp
    (continuous_synth (h ((Module.finBasis ℝ G).coord i).toContinuousLinearMap))

theorem sends_lift_of (h : ∀ L, Summable (T (rayAnalyze L u)))
    (hr : ∀ L, flipConj (T (rayAnalyze L u)) = T (rayAnalyze L u)) :
    Sends T u (lift T u) := by
  refine ⟨tper_lift T u, continuous_lift h, fun L => ?_⟩
  have e : (fun x => (L (lift T u x) : ℂ)) = synth (T (rayAnalyze L u)) := by
    funext x
    rw [lift_real]
    apply Complex.conj_eq_iff_re.mp
    exact congrFun ((synth_flipConj _).symm.trans (congrArg synth (hr L))) x
  rw [rayAnalyze_def, e, analyze_synth (h L)]

theorem sends_lift (hT : ∀ a, flipConj (T a) = T (flipConj a))
    (h : ∀ L, Summable (T (rayAnalyze L u))) : Sends T u (lift T u) :=
  sends_lift_of h fun _ => by rw [hT, flipConj_ray]

end Physical

open Physical

theorem TorBall.lift_id (hu : TorBall w u r) (hw : Fits w⁻¹ 1) :
    lift .id u = u :=
  ((sends_id hu.per hu.continuous).eq_lift fun L => (hu.ray L).fits.summable hw).symm

theorem TorBall.sends_lift (hu : TorBall w u r) (hT : Maps w z T)
    (hr : ∀ a, flipConj (T a) = T (flipConj a)) (hz : Fits z⁻¹ 1) :
    Sends T u (lift T u) :=
  Physical.sends_lift hr fun L => (hT.ap (hu.ray L).fits).summable hz

theorem TorBall.tor_lift (hu : TorBall w u r) (hT : Bd w z T c)
    (hr : ∀ a, flipConj (T a) = T (flipConj a)) (hz : Fits z⁻¹ 1) :
    TorBall z (lift T u) (c * r) :=
  (hu.sends_lift hT.maps hr hz).torBall hu hT

theorem TorBall.lift_even (hu : TorBall w u r) (hT : Bd w z T c)
    (hs : ∀ L, Summable (T (rayAnalyze L u))) (he : ∀ k, z (-k) = z k) :
    TorBall z (lift T u) (c * r) := by
  refine of_test (tper_lift T u) (continuous_lift hs) fun L hL => ?_
  rw [rayAnalyze_def]
  simp only [lift_real]
  apply Ball.re_analyze _ he
  rw [analyze_synth (hs L)]
  exact hT.ap (hu.test hL)

theorem TorBall.lift_sob (hu : TorBall w u r) (hT : Bd w (sob s) T c)
    (hs : (n : ℝ) / 2 < s) : TorBall (sob s) (lift T u) (c * r) :=
  hu.lift_even hT (fun L => (hT.ap (hu.ray L)).fits.summable_sob hs) (by simp)

theorem TorBall.sends_lift_sob (hu : TorBall w u r) (hT : Maps w (sob s) T)
    (hr : ∀ a, flipConj (T a) = T (flipConj a)) (hs : (n : ℝ) / 2 < s) :
    Sends T u (lift T u) :=
  hu.sends_lift hT hr (fits_one_sob hs)

end

theorem sends_comp_add (hp : TPer f) (hc : Continuous f) (x : V n) :
    Physical.Sends (diagOp (fun k => osc k x)) f (fun y => f (y + x)) := by
  refine ⟨hp.comp_add x, hc.comp (continuous_id.add continuous_const), fun L => ?_⟩
  let M := Complex.ofRealCLM.comp L
  exact funext ((hp.map M).analyze_comp_add (integrable_tvol (M.continuous.comp hc)) x)

theorem TorBall.comp_add (hf : TorBall w f r) (x : V n) :
    TorBall w (fun y => f (y + x)) r := by
  simpa using (sends_comp_add hf.per hf.continuous x).torBall hf
    (bd_diagOp (v := w) zero_le_one (by simp))

theorem TorBall.comp_neg (hf : TorBall w f r) : TorBall w (fun x => f (-x)) r := by
  refine of_test hf.per.comp_neg (hf.continuous.comp continuous_id.neg) fun L hL => ?_
  let M := Complex.ofRealCLM.comp L
  refine (hf.test hL).dom fun k => ?_
  have e : rayAnalyze L (fun x => f (-x)) k = rayAnalyze L f (-k) :=
    (hf.per.map M).analyze_comp_neg (integrable_tvol (M.continuous.comp hf.continuous)) k
  rw [e]
  conv_rhs => rw [← flipConj_ray L f]
  simp [flipConj_apply]

/-! ## Limits and compactness -/

variable {ι : Type*} {l : Filter ι} {u : ι → V n → E}

omit [NormedSpace ℝ E] in
theorem TPer.of_tendsto [l.NeBot] (ht : Tendsto u l (𝓝 f))
    (hp : ∀ᶠ i in l, TPer (u i)) : TPer f :=
  fun x k => tendsto_nhds_unique_of_eventuallyEq
    (tendsto_pi_nhds.mp ht _) (tendsto_pi_nhds.mp ht _)
    (hp.mono fun _ h => h x k)

theorem wtendsto_ray_uniform (hc : Continuous f) (hu : ∀ᶠ i in l, Continuous (u i))
    (ht : TendstoUniformly u f l) (L : E →L[ℝ] ℝ) :
    WTendsto 1 (fun i => rayAnalyze L (u i)) l (rayAnalyze L f) :=
  let M := Complex.ofRealCLM.comp L
  wtendsto_analyze_uniform (M.continuous.comp hc)
    (hu.mono fun _ h => M.continuous.comp h) (M.uniformContinuous.comp_tendstoUniformly ht)

theorem TorBall.of_uniform₂ [l.NeBot] {a : ι → ℝ}
    (ht : TendstoUniformly u f l) (ha : Tendsto a l (𝓝 r))
    (hb : ∀ᶠ i in l, TorBall w (u i) (a i)) : TorBall w f r :=
  have hu := hb.mono fun _ h => h.continuous
  have hc := ht.continuous hu.frequently
  of_test (TPer.of_tendsto (tendsto_pi_nhds.mpr ht.tendsto_at) (hb.mono fun _ h => h.per)) hc
    fun L hL => Ball.of_tendsto₂ (wtendsto_ray_uniform hc hu ht L).tendsto ha
      (hb.mono fun _ h => h.test hL)

theorem TorBall.of_uniform [l.NeBot] (ht : TendstoUniformly u f l)
    (hb : ∀ᶠ i in l, TorBall w (u i) r) : TorBall w f r :=
  .of_uniform₂ ht tendsto_const_nhds hb

theorem TorBall.synth_ray (hf : TorBall w f r) (hw : Fits w⁻¹ 1) (L : E →L[ℝ] ℝ) :
    synth (rayAnalyze L f) = (fun x => ↑(L (f x))) :=
  synth_analyze (hf.per.map (Complex.ofRealCLM.comp L))
    ((Complex.ofRealCLM.comp L).continuous.comp hf.continuous)
    ((hf.ray L).fits.summable hw)

theorem TorBall.norm_le (hf : TorBall w f r) (hw : Ball w⁻¹ 1 c) (x) : ‖f x‖ ≤ c * r := by
  refine real_dual_norm fun L hL => ?_
  simpa [hf.synth_ray hw.fits] using (hf.test hL).synth_le hw x

theorem TorBall.norm_le_sob (hf : TorBall (sob s) f r) (hs : (n : ℝ) / 2 < s) (x) :
    ‖f x‖ ≤ embedC n s * r :=
  hf.norm_le (ball_one_sob hs) x

theorem synth_equicont (hw : Fits w⁻¹ 1) (r : ℝ) (x : V n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ a, Ball w a r → dist (synth a y) (synth a x) < ε := by
  let K := {a | Ball w a r}
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_ball w r)
  suffices ∀ᶠ y in 𝓝 x, ∀ a ∈ (Set.univ : Set K), dist (synth a.val y) (synth a.val x) < ε by
    exact this.mono fun _ h a ha => h ⟨a, ha⟩ trivial
  refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
  have h : Tendsto (fun z : V n × K => z.2.val) (𝓝 (x, a)) (𝓝 a.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have hu := synth_uniform hw h (r := r) (.of_forall fun z => z.2.property)
  have ha : Ball w a.val r := a.property
  have hc := continuous_synth (ha.fits.summable hw)
  exact ((hu.tendsto_comp hc.continuousAt continuous_fst.continuousAt).dist
    (hu.tendsto_at x)).eventually (gt_mem_nhds (by simpa))

theorem torBall_equicont (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : Fits w⁻¹ 1) (r : ℝ) (x : V n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ f : V n → E, TorBall w f r → dist (f y) (f x) < ε := by
  refine (synth_equicont hw r x hε).mono fun y h f hf => ?_
  obtain ⟨L, hL, hx⟩ := dual_repr (f y - f x)
  have h' := h _ (hf.test hL)
  rw [hf.synth_ray hw, dist_eq_norm, ← Complex.ofReal_sub, ← map_sub, hx] at h'
  simpa [dist_eq_norm] using h'

theorem torBall_uniform (hw : Fits w⁻¹ 1) (ht : Tendsto u l (𝓝 f))
    (hb : ∀ᶠ i in l, TorBall w (u i) r) : TendstoUniformly u f l := by
  obtain rfl | hl := l.eq_or_neBot
  · exact Metric.tendstoUniformly_iff.mpr fun _ _ => eventually_bot
  have hp := TPer.of_tendsto ht (hb.mono fun _ h => h.per)
  have ht' := tendsto_pi_nhds.mp ht
  have hu : TendstoLocallyUniformly u f l := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_
    have he : 0 < ε / 3 := by positivity
    refine ⟨_, torBall_equicont E hw r x he, ?_⟩
    filter_upwards [hb, Metric.tendsto_nhds.mp (ht' x) _ he] with i hi hx y hy
    have hf := le_of_tendsto ((ht' y).dist (ht' x))
      (hb.mono fun _ h => (hy _ h).le)
    rw [dist_comm]
    exact (dist_triangle4 _ _ _ _).trans_lt
      ((add_lt_add_of_lt_of_le (add_lt_add (hy _ hi) hx) (dist_comm _ _ |>.trans_le hf)).trans_eq
        (add_thirds _))
  have hk := tendstoLocallyUniformly_iff_forall_isCompact.mp hu _ (isCompact_closedBall 0 (1 / 2))
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hb, Metric.tendstoUniformlyOn_iff.mp hk ε hε] with i hi hu x
  obtain ⟨k, hk⟩ := exists_norm_add_grid_le x
  rw [← hp x k, ← hi.per x k]
  exact hu _ (by simpa using hk)

theorem TorBall.of_tendsto [l.NeBot] (hw : Fits w⁻¹ 1) (ht : Tendsto u l (𝓝 f))
    (hb : ∀ᶠ i in l, TorBall w (u i) r) : TorBall w f r :=
  .of_uniform (torBall_uniform hw ht hb) hb

theorem isClosed_torBall (hw : Fits w⁻¹ 1) (r : ℝ) :
    IsClosed {f : V n → E | TorBall w f r} :=
  isClosed_iff_forall_filter.mpr fun _ _ _ hb ht =>
    TorBall.of_tendsto hw (tendsto_id'.mpr ht) (le_principal_iff.mp hb)

theorem isClosed_inter_torBall (hw : Fits w⁻¹ 1) (r : ℝ) (z : Wt (Λ n)) (s : ℝ) :
    IsClosed ({f : V n → E | TorBall w f r} ∩ {f | TorBall z f s}) := by
  refine isClosed_iff_forall_filter.mpr fun _ l _ hb ht => ?_
  have hb : ∀ᶠ f in l, TorBall w f r ∧ TorBall z f s := le_principal_iff.mp hb
  obtain ⟨h₁, h₂⟩ := eventually_and.mp hb
  have hu := torBall_uniform hw (tendsto_id'.mpr ht) h₁
  exact ⟨TorBall.of_uniform hu h₁, TorBall.of_uniform hu h₂⟩

theorem isCompact_torBall [FiniteDimensional ℝ E] (hw : Fits w⁻¹ 1) (r : ℝ) :
    IsCompact {f : V n → E | TorBall w f r} := by
  obtain ⟨c, hc⟩ := hw
  refine (isCompact_pi_infinite fun _ => isCompact_closedBall (0 : E) (c * r)).of_isClosed_subset
    (isClosed_torBall hc.fits _) fun _ (hf : TorBall _ _ _) x => ?_
  simpa using hf.norm_le hc x

theorem isCompact_inter_torBall [FiniteDimensional ℝ E]
    (hw : Fits w⁻¹ 1) (r : ℝ) (z : Wt (Λ n)) (s : ℝ) :
    IsCompact ({f : V n → E | TorBall w f r} ∩ {f | TorBall z f s}) :=
  (isCompact_torBall hw r).of_isClosed_subset (isClosed_inter_torBall hw r z s)
    Set.inter_subset_left

theorem isCompact_torBall_sob [FiniteDimensional ℝ E] (hs : (n : ℝ) / 2 < s) (r : ℝ) :
    IsCompact {f : V n → E | TorBall (sob s) f r} :=
  isCompact_torBall (fits_one_sob hs) r

/-! ## Strong topology -/

theorem tor_uniform_of_gauge (hw : Fits w⁻¹ 1) (ht : (torGauge w).Tendsto u l f) :
    TendstoUniformly u f l := by
  obtain ⟨c, hc⟩ := hw
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt hε c
  filter_upwards [ht δ hδ] with i hi x
  rw [dist_comm, dist_eq_norm]
  exact (TorBall.norm_le hi hc x).trans_lt he

theorem torGauge_complete [CompleteSpace E] (hw : Fits w⁻¹ 1) :
    (torGauge (E := E) w).Complete := by
  intro v hv h
  obtain ⟨c, hc⟩ := hw
  have hpt (x) : CauchySeq (fun i => v i x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt hε c
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (TorBall.norm_le (hN i hi j hj) hc x).trans_lt he
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hpt x)
  have ht : (torGauge w).Tendsto v atTop f := by
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact (eventually_ge_atTop N).mono fun i hi => TorBall.of_tendsto hc.fits
      (tendsto_const_nhds.sub (tendsto_pi_nhds.mpr hf)) ((eventually_ge_atTop N).mono (hN i hi))
  obtain ⟨i, hi⟩ := (ht 1 one_pos).exists
  obtain ⟨r, hr⟩ := hv i
  exact ⟨f, ⟨r+1, by simpa using (torGauge_valid w).sub hr hi⟩, ht⟩

section
variable {I : Type} {p q : Wt I}

theorem maps_projOp_finite (p q : Wt I) {S : Set I} (h : S.Finite) :
    Maps p q (projOp S) := by
  obtain ⟨c, hc⟩ := (h.image fun i => q i / p i).bddAbove
  refine ⟨max c 0, bd_diagOp (le_max_right ..) fun i => ?_⟩
  by_cases hi : i ∈ S
  · simpa [hi] using (div_le_iff₀ (p.pos i)).mp ((hc ⟨i, hi, rfl⟩).trans (le_max_left c 0))
  · simpa [hi] using mul_nonneg (le_max_right c 0) (p.nonneg i)

/-- Ehrling inequality. -/
theorem CompactWt.ehrling (h : CompactWt p q) (v : Wt I) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {x r s}, Ball p x r → Ball v x s → Ball q x (c * s + ε * r) := by
  obtain ⟨t, ht⟩ := h.bd_tail hε
  obtain ⟨c, hc⟩ := maps_projOp_finite v q t.finite_toSet
  refine ⟨c, hc.nonneg, fun {x _ _} hx hy => ?_⟩
  rw [← projOp_add_compl t x]
  exact (hc.ap hy).add (ht.ap hx)

end

theorem CompactWt.tor_of_lower (h : CompactWt w z) {v : Wt (Λ n)}
    (hv : (torGauge v).Tendsto u l f) (hb : ∀ᶠ i in l, TorBall w (u i - f) r) :
    (torGauge z).Tendsto u l f := by
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt (half_pos hε) r
  obtain ⟨c, -, hc⟩ := h.ehrling v hδ
  obtain ⟨d, hd, hd'⟩ := exists_pos_mul_lt (half_pos hε) c
  filter_upwards [hv d hd, hb] with i hi hb
  rw [mul_comm] at he
  exact TorBall.of_test hb.per hb.continuous fun L hL =>
    (hc (hb.test hL) (TorBall.test hi hL)).mono
      ((add_le_add hd'.le he.le).trans_eq (add_halves _))

theorem CompactWt.tor_of_uniform (h : CompactWt w z)
    (ht : TendstoUniformly u f l) (hb : ∀ᶠ i in l, TorBall w (u i) r) :
    (torGauge z).Tendsto u l f := by
  obtain rfl | hl := l.eq_or_neBot
  · exact fun _ _ => eventually_bot
  have hf := TorBall.of_uniform ht hb
  refine h.tor_of_lower (v := 1) ?_ (hb.mono fun _ hi => hi.sub hf)
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε, hb] with i hi hb
  refine torBall_of_bound (hb.per.sub hf.per) (hb.continuous.sub hf.continuous) fun x => ?_
  simpa [dist_eq_norm'] using (hi x).le

theorem CompactWt.tor_tendsto (h : CompactWt w z) (hw : Fits w⁻¹ 1)
    (ht : Tendsto u l (𝓝 f)) (hb : ∀ᶠ i in l, TorBall w (u i) r) :
    (torGauge z).Tendsto u l f :=
  h.tor_of_uniform (torBall_uniform hw ht hb) hb

theorem tor_tendsto_sob (hs : (n : ℝ) / 2 < s) (hts : t < s)
    (ht : Tendsto u l (𝓝 f)) (hb : ∀ᶠ i in l, TorBall (sob s) (u i) r) :
    (torGauge (sob t)).Tendsto u l f :=
  (compactWt_sob hts).tor_tendsto (fits_one_sob hs) ht hb

theorem CompactWt.compact_torBall [FiniteDimensional ℝ E]
    (h : CompactWt w z) (hw : Fits w⁻¹ 1) (r : ℝ) :
    (torGauge z).Compact {f : V n → E | TorBall w f r} := by
  obtain ⟨c, hc, hc'⟩ := h.bound
  refine ⟨fun _ hf => ⟨_, TorBall.wmono_mul hf hc.le hc'⟩, fun l hl => ?_⟩
  obtain ⟨f, hf, ht⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_torBall hw r) l hl
  exact ⟨f, hf, h.tor_tendsto (r := r) hw (tendsto_id'.mpr ht) hl⟩

theorem CompactWt.continuous_tor (h : CompactWt w z) (hw : Fits w⁻¹ 1) (r : ℝ) :
    ContinuousOn (torGauge z).norm {f : V n → E | TorBall w f r} := by
  let K := {f : V n → E | TorBall w f r}
  obtain ⟨c, hc, hc'⟩ := h.bound
  let Z : K → (torGauge_valid (E := E) z).Space := fun f =>
    ⟨f.val, _, TorBall.wmono_mul f.property hc.le hc'⟩
  have : Continuous Z :=
    continuous_iff_continuousAt.mpr fun _ => (torGauge_valid z).tendsto_iff.mpr
      (h.tor_tendsto (r := r) hw continuous_subtype_val.continuousAt
        (.of_forall fun f => f.property))
  exact continuousOn_iff_continuous_domRestrict.mpr this.norm

/-! ## Integration -/

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Product AE strong measurability from sections: AE continuous in second var. -/
theorem aeStrong_uncurry_productOrZero {X Y : Type*} [Nonempty X] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] {v : α → X → Y}
    (hm : ∀ x, AEStronglyMeasurable (fun a => v a x) μ)
    (hc : ∀ᵐ a ∂μ, Continuous (v a)) (ν : Measure X) :
    AEStronglyMeasurable (Function.uncurry v) (Extensions.MeasureTheory.Measure.productOrZero μ ν) := by
  classical
  have hf (t : SimpleFunc X X) :
      AEStronglyMeasurable (fun z => v z.1 (t z.2)) (Extensions.MeasureTheory.Measure.productOrZero μ ν) := by
    induction t using SimpleFunc.induction' with
    | const x => exact (hm x).comp_quasiMeasurePreserving (Extensions.MeasureTheory.Measure.quasiMeasurePreserving_fst_productOrZero μ ν)
    | @pcw f g s hs hf hg =>
      refine (AEStronglyMeasurable.piecewise (hs.preimage measurable_snd)
        hf.restrict hg.restrict).congr (.of_forall fun z => ?_)
      by_cases hz : z.2 ∈ s <;> simp [hz]
  have hi : StronglyMeasurable (id : X → X) := stronglyMeasurable_id
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => hf (hi.approx n)) ?_
  exact ((Extensions.MeasureTheory.Measure.quasiMeasurePreserving_fst_productOrZero μ ν).ae hc).mono fun z hz =>
    (hz.tendsto _).comp (hi.tendsto_approx _)

/-- Strong measurability for the usual product with an s-finite second factor. -/
theorem aeStrong_uncurry {X Y : Type*} [Nonempty X] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] {v : α → X → Y}
    (hm : ∀ x, AEStronglyMeasurable (fun a => v a x) μ)
    (hc : ∀ᵐ a ∂μ, Continuous (v a)) (ν : Measure X) [SFinite ν] :
    AEStronglyMeasurable (Function.uncurry v) (μ.prod ν) := by
  rw [← Extensions.MeasureTheory.Measure.productOrZero_eq]
  exact aeStrong_uncurry_productOrZero hm hc ν

/-- A dominated family of continuous fields. -/
structure DomFields (μ : Measure α) (v : α → V n → E) : Prop where
  meas (x) : AEStronglyMeasurable (fun a => v a x) μ
  cont : ∀ᵐ a ∂μ, Continuous (v a)
  dom : ∃ d : α → ℝ, Integrable d μ ∧ ∀ᵐ a ∂μ, ∀ x, ‖v a x‖ ≤ d a

variable {v : α → V n → E}

omit [NormedSpace ℝ E] in
theorem DomFields.integrable (h : DomFields μ v) (x) :
    Integrable (fun a => v a x) μ :=
  let ⟨_, hd, hb⟩ := h.dom
  hd.mono' (h.meas x) (hb.mono fun _ ha => ha x)

omit [NormedSpace ℝ E] in
theorem DomFields.integrable_uncurry (h : DomFields μ v) :
    Integrable (Function.uncurry v) (μ.prod tvol) :=
  let ⟨_, hd, hb⟩ := h.dom
  (hd.comp_fst tvol).mono' (aeStrong_uncurry h.meas h.cont _)
    ((Measure.quasiMeasurePreserving_fst.ae hb).mono fun _ ha => ha _)

theorem DomFields.continuous (h : DomFields μ v) :
    Continuous fun x => ∫ a, v a x ∂μ :=
  let ⟨_, hd, hb⟩ := h.dom
  continuous_of_dominated h.meas (fun x => hb.mono fun _ ha => ha x) hd h.cont

theorem tper_integral (hp : ∀ᵐ a ∂μ, TPer (v a)) :
    TPer (fun x => ∫ a, v a x ∂μ) :=
  fun x k => integral_congr_ae (hp.mono fun _ ha => ha x k)

theorem DomFields.map (h : DomFields μ v) (L : E →L[ℝ] F) :
    DomFields μ (fun a x => L (v a x)) := by
  refine ⟨fun x => L.continuous.comp_aestronglyMeasurable (h.meas x),
    h.cont.mono fun _ ha => L.continuous.comp ha, ?_⟩
  obtain ⟨d, hd, hb⟩ := h.dom
  exact ⟨_, hd.const_mul ‖L‖, hb.mono fun _ ha x =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ha x) (norm_nonneg _))⟩

variable {φ : α → V n → ℂ}

theorem DomFields.osc_mul (h : DomFields μ φ) (k : Λ n) :
    DomFields μ (fun a x => osc k x * φ a x) := by
  refine ⟨fun x => aestronglyMeasurable_const.mul (h.meas x),
    h.cont.mono fun _ ha => (continuous_osc k).mul ha, ?_⟩
  obtain ⟨d, hd, hb⟩ := h.dom
  exact ⟨d, hd, hb.mono fun _ ha x => by simpa using ha x⟩

theorem DomFields.integrable_analyze (h : DomFields μ φ) (k) :
    Integrable (fun a => analyze (φ a) k) μ :=
  (h.osc_mul (-k)).integrable_uncurry.integral_prod_left.congr
    (h.cont.mono fun _ ha => (analyze_eq (integrable_tvol ha) k).symm)

theorem DomFields.integrable_ray (h : DomFields μ v) (L : E →L[ℝ] ℝ) (k) :
    Integrable (fun a => rayAnalyze L (v a) k) μ :=
  (h.map (Complex.ofRealCLM.comp L)).integrable_analyze k

variable [SFinite μ]

theorem DomFields.analyze_integral (h : DomFields μ φ) (k) :
    analyze (fun x => ∫ a, φ a x ∂μ) k = ∫ a, analyze (φ a) k ∂μ := by
  rw [analyze_eq (integrable_tvol h.continuous)]
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (h.osc_mul (-k)).integrable_uncurry]
  exact integral_congr_ae (h.cont.mono fun _ ha => (analyze_eq (integrable_tvol ha) k).symm)

variable [CompleteSpace E]

theorem DomFields.ray_integral (h : DomFields μ v) (L : E →L[ℝ] ℝ) :
    rayAnalyze L (fun x => ∫ a, v a x ∂μ) = fun k => ∫ a, rayAnalyze L (v a) k ∂μ := by
  let M := Complex.ofRealCLM.comp L
  change analyze (fun x => M (∫ a, v a x ∂μ)) = _
  simp_rw [← M.integral_comp_comm (h.integrable _)]
  exact funext (h.map M).analyze_integral

variable {b : α → ℝ}

theorem DomFields.torBall_integral (h : DomFields μ v) (hb : Integrable b μ)
    (hv : ∀ᵐ a ∂μ, TorBall w (v a) (b a)) :
    TorBall w (fun x => ∫ a, v a x ∂μ) (∫ a, b a ∂μ) := by
  refine TorBall.of_test (tper_integral (hv.mono fun _ ha => ha.per)) h.continuous fun L hL => ?_
  rw [h.ray_integral]
  exact ball_integral (h.integrable_ray L) hb (hv.mono fun _ ha => ha.test hL)

omit [SFinite μ] [CompleteSpace E] in
theorem domFields_of_torBall (hw : Fits w⁻¹ 1)
    (hm : ∀ x, AEStronglyMeasurable (fun a => v a x) μ)
    (hb : Integrable b μ) (hv : ∀ᵐ a ∂μ, TorBall w (v a) (b a)) : DomFields μ v :=
  let ⟨c, hc⟩ := hw
  ⟨hm, hv.mono fun _ ha => ha.continuous, _, hb.const_mul c, hv.mono fun _ ha => ha.norm_le hc⟩

theorem torBall_integral (hw : Fits w⁻¹ 1)
    (hm : ∀ x, AEStronglyMeasurable (fun a => v a x) μ)
    (hb : Integrable b μ) (hv : ∀ᵐ a ∂μ, TorBall w (v a) (b a)) :
    TorBall w (fun x => ∫ a, v a x ∂μ) (∫ a, b a ∂μ) :=
  (domFields_of_torBall hw hm hb hv).torBall_integral hb hv

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
