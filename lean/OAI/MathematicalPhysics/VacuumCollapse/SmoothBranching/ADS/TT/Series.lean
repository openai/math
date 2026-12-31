module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Diff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterSine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
import Mathlib.Analysis.PSeries

/-!
# Rapidly converging expansions of TT waves

ADS qres (+ qecho), analytic classification on the empty
Einstein static universe.

* Series on the signed modes (`synth`), smooth bounds from
  rapidity and Parseval identities.
* Smooth TT data ↔ rapidly decreasing mode coefficients. The TT
  evolutor's spherical mean formula. Cutoff estimate and inversion
  of Cotton (cubic frequency multiplier on TT).
* Classification, including piecewise smooth solutions
  (`Quilt.Song`). On the two hemispheres assume smooth through
  the equator; match values; solve the same chiral Dirac equation on
  each side. Do **not** presume time periodicity, or matching
  derivatives.
  - After scalar projection in space, the equations hold
    globally in space: an integration by parts incurs no wall
    term precisely by matching.
  - Thus every slice is (at least) continuous with spatial
    spectrum supported on TT gaps; every amplitude satisfies
    its fixed-frequency exponential ODE in time.
  - Consequently amplitudes read off at t=0 have rapid decay
    controlled by pure time derivatives. So the solution agrees
    with a global smooth series (in particular all jets match).
* See also `TT.Free.reconstruct`, `TT.Free.projective`.

The quilt representation (store two sides as a pair, both
on the positive hemisphere, reading the second through the
antipode) also underlies echo kernels where sources can have a jump.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section

open Set MeasureTheory Filter
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise Real Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "SpaceF" => S3 → CM 3
local notation "WaveF" => ESU → CM 3

def phase (i : Index) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * note i * t)

def mode (i : Index) (x : ESU) : CM 3 :=
  phase i x.1 • wave i x.2

def synth (c : Index → ℂ) (x : ESU) : CM 3 :=
  ∑' i, c i • mode i x

def Weight (j : ℕ) (c : Index → ℂ) (B : ℝ) : Prop :=
  ∀ i, pitch i ^ j * ‖c i‖ ≤ B

def Fast (c : Index → ℂ) : Prop := ∀ j, ∃ B, Weight j c B

variable {c : Index → ℂ} {j : ℕ} {B : ℝ} {f g : SpaceF}

/-! ## Estimates -/

def tail (i : Index) : ℝ := ((pitch i:ℝ)^4)⁻¹

lemma pitch_pos (i) : 0 < (pitch i : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_pitch i)

lemma tail_pos (i) : 0 < tail i := inv_pos.mpr (pow_pos (pitch_pos i) _)

lemma sum_tail : Summable tail := by
  rw [summable_prod_of_nonneg fun i => (tail_pos i).le]
  refine ⟨fun b => ?_, (hasSum_fintype _).summable⟩
  rw [summable_sigma_of_nonneg fun k => (tail_pos (b, k)).le]
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => (tail_pos _).le) (fun n => ?_)
    ((summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
  simp [tsum_fintype, tail, pitch, GMode.freq]
  field_simp
  linarith

lemma phase_zero (i) : phase i 0 = 1 := by simp [phase]

lemma phase_add (i) (s t) : phase i (s+t) = phase i s * phase i t := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl

lemma phase_norm (i t) : ‖phase i t‖ = 1 := by simp [phase, Complex.norm_exp]

lemma phase_diff (i t) :
    HasDerivAt (phase i) (-Complex.I * note i * phase i t) t := by
  convert! ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * note i)).cexp using 1
  simp [phase, mul_comm]

lemma cm_mode (i) : Cm ESU ∞ (mode i) :=
  ((cd_fst reg_line).cm.postcomp (p := phase i) (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).smul
    ((both_wave i).cm.comp (cd_snd S3.reg))

lemma time_mode (i x) : Ederiv 0 (mode i) x = (-Complex.I * note i) • mode i x := by
  rw [mode, ← mul_smul]
  exact (hasDerivAt_Ederiv ((cm_mode i).one x)).unique ((phase_diff i x.1).smul_const (wave i x.2))

lemma times_mode (i n) :
    Ederivs (List.replicate n 0) (mode i) = fun x => (-Complex.I * note i)^n • mode i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [List.replicate_succ, Ederivs_cons, ih, Ederiv,
      frD_const_smul _ ((cm_mode i).one x)]
    rw [← Ederiv, time_mode, smul_smul, pow_succ]

lemma word_mode (w : List (Fin 4)) (i x) :
    Ederivs w (mode i) x = ((-Complex.I * note i)^(w.count 0) * phase i x.1) •
      Qderivs (spaceWord w) (wave i) x.2 := by
  rw [Ederivs_slice w ((cm_mode i).order _ x), times_mode]
  simp only [mode, smul_smul]
  exact S3.isDFrame.frDs_const_smul _ ((both_wave i).cm _) _

lemma mode_est (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, eNorm j (mode i) x ≤ C * pitch i ^ (j+6) := by
  choose D hd hb using wave_est
  let C := (Finset.Iic j).sup' Finset.nonempty_Iic D
  have le (k : ℕ) (hk : k ≤ j) : D k ≤ C := Finset.le_sup' _ (Finset.mem_Iic.mpr hk)
  have hc := (hd j).trans_le (le j le_rfl)
  refine ⟨C, hc, fun i x => frNorm_le_iff.mpr fun w hw => ?_⟩
  rw [← Ederivs, word_mode, norm_smul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I,
    norm_note, phase_norm, one_mul, mul_one]
  have := spaceWord_length w
  refine (mul_le_mul_of_nonneg_left ((frNorm_le_iff.mp (hb _ i _) (spaceWord w) le_rfl).trans
    (mul_le_mul_of_nonneg_right (le _ (by omega)) (by positivity))) (by positivity)).trans ?_
  rw [mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pitch _) (by omega)) hc.le

lemma term_est (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ i (z : ℂ) x,
      eNorm j (fun y => z • mode i y) x ≤ tail i * (D * (pitch i ^ (j+10) * ‖z‖)) := by
  obtain ⟨D, hd, h⟩ := mode_est j
  refine ⟨D, hd, fun i z x => frNorm_le_iff.mpr fun w hw => ?_⟩
  rw [ESU.isDFrame.frDs_const_smul _ ((cm_mode i).order _ x), norm_smul]
  refine (mul_le_mul_of_nonneg_left (frNorm_le_iff.mp (h i x) w hw)
    (norm_nonneg _)).trans_eq ?_
  rw [tail, inv_mul_eq_div, eq_div_iff (pow_ne_zero _ (pitch_pos _).ne')]
  ring

lemma Fast.main (hc : Fast c) (j : ℕ) :
    ∃ b, Summable b ∧ ∀ i x, eNorm j (fun y => c i • mode i y) x ≤ b i := by
  obtain ⟨B, hb⟩ := hc (j+10)
  obtain ⟨D, hd, h⟩ := term_est j
  exact ⟨_, sum_tail.mul_right (D * B), fun i x => (h ..).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) hd.le) (tail_pos i).le)⟩

lemma Fast.sums (hc : Fast c) :
    Cm ESU ∞ (synth c) ∧ ∀ w x,
      HasSum (fun i => Ederivs w (fun y => c i • mode i y) x) (Ederivs w (synth c) x) := by
  have H (w : List (Fin 4)) : ∃ b, Summable b ∧ ∀ i x, x ∈ univ →
      ‖Ederivs w (fun y => c i • mode i y) x‖ ≤ b i := by
    obtain ⟨_, hb, h⟩ := hc.main w.length
    exact ⟨_, hb, fun i x _ => frNorm_le_iff.mp (h i x) w le_rfl⟩
  obtain ⟨hs, he⟩ := ESU.isDFrame.tsum_smooth isOpen_univ
    (fun i x _ => cm_const.smul (cm_mode i) x) H
  refine ⟨fun x => hs x (mem_univ _), fun w x => ?_⟩
  obtain ⟨_, hb, h⟩ := H w
  unfold synth Ederivs
  rw [he w (mem_univ x)]
  exact (hb.of_norm_bounded (fun i => h i x (mem_univ _))).hasSum

lemma Fast.hasSum (hc : Fast c) (x) :
    HasSum (fun i => c i • mode i x) (synth c x) :=
  hc.sums.2 [] x

lemma total_pos : 0 < ∑' i, tail i :=
  sum_tail.tsum_pos (fun i => (tail_pos i).le) (true, ⟨0, 0, 0⟩) (tail_pos _)

lemma synth_est (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c}, Fast c → ∀ {B}, Weight (j+10) c B → ∀ x,
      eNorm j (synth c) x ≤ C * B := by
  obtain ⟨D, hd, h⟩ := term_est j
  refine ⟨_, mul_pos total_pos hd, fun {c} hc {B} hb x => frNorm_le_iff.mpr fun w hw => ?_⟩
  rw [mul_assoc]
  refine (hc.sums.2 w x).norm_le_of_bounded (sum_tail.hasSum.mul_right (D*B)) fun i => ?_
  exact (frNorm_le_iff.mp (h i (c i) x) w hw).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) hd.le) (tail_pos i).le)

/-! ## Dirac -/

open WCart (dirac M3 RHS)

abbrev Jet4 (A : Type) := A × (Fin 4 → A)

open Echo.D2 in
def diracL {E : Type} [Field E] (χ : E) : Jet4 (M3 E) →ₗ[E] RHS E where
  toFun X := dirac χ X.1 X.2
  map_add' X Y := by
    simp only [dirac_eq, Prod.fst_add, Prod.snd_add]
    simp only [Function.comp_def, Pi.add_apply, A_add, div_add, smul_add]
    exact Prod.ext (by dsimp; abel) rfl
  map_smul' z X := by
    simp only [dirac_eq, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    simp only [Function.comp_def, Pi.smul_apply, A_smul, div_smul]
    exact Prod.ext (by
      dsimp
      rw [smul_add z, smul_add z, smul_comm z, smul_comm z χ]) rfl

def diracC (χ : ℂ) := (diracL χ).toContinuousLinearMap

variable {F : WaveF}

lemma d_slice (χ) {t p} (hf : CmAt ESU 1 F (t, p)) :
    d χ F (t, p) = (Ederiv 0 F (t, p) + χ • curl (slice t F) p, div (slice t F) p) := by
  have h : jet F (t, p) ∘ Fin.succ = fun i => Qderiv i (slice t F) p :=
    funext (Ederiv_space hf)
  rw [d, WCart.dirac, h]
  rfl

lemma cm_slice {k} (hf : Cm ESU k F) (t) : Cm S3 k (slice t F) :=
  hf.comp (cd_const.prodMk S3.reg)

lemma Free.tt (hf : Free F) (t) : IsTT (slice t F) :=
  ⟨cm_slice hf.smooth t, fun _ => hf.stf _, funext fun p => by
    have h := congrFun hf.dirac (t, p)
    rw [d_slice _ (hf.smooth.one _)] at h
    exact congrArg Prod.snd h⟩

lemma slice_mode (i t) : slice t (mode i) = phase i t • wave i := rfl

lemma d_mode (i x) : d Complex.I (mode i) x = 0 := by
  obtain ⟨t, p⟩ := x
  rw [d_slice _ ((cm_mode i).one _), slice_mode, curl_smul (tt_wave i).smooth, curl_wave,
    time_mode]
  refine Prod.ext ?_ (congrFun ((tt_wave i).smul _).div_eq p)
  simp only [mode, Pi.smul_apply, smul_smul, ← add_smul]
  rw [show -Complex.I * note i * phase i t +
    Complex.I * (phase i t * note i) = 0 by ring, zero_smul]
  rfl

lemma Fast.jetSum (hc : Fast c) (x) :
    HasSum (fun i => c i • jet (mode i) x) (jet (synth c) x) :=
  Pi.hasSum.mpr fun j => (hc.sums.2 [j] x).congr_fun fun i =>
    (frD_const_smul ESU.frame ((cm_mode i).one x) (c i) j).symm

lemma Fast.free (hc : Fast c) : Free (synth c) := by
  refine ⟨hc.sums.1, fun x => ?_, funext fun x => ?_⟩
  · rw [stf_iff]
    refine (flaw.hasSum (hc.hasSum x)).unique (hasSum_zero.congr_fun fun i => ?_)
    exact (stf_iff _).mp ((((tt_wave i).stf x.2).smul (phase i x.1)).smul (c i))
  · refine ((diracC Complex.I).hasSum ((hc.hasSum x).prodMk (hc.jetSum x))).unique
      (hasSum_zero.congr_fun fun i => ?_)
    change diracC Complex.I (c i • (mode i x, jet (mode i) x)) = 0
    rw [map_smul]
    change c i • d Complex.I (mode i) x = 0
    rw [d_mode, smul_zero]

/-! ## Amplitudes -/

lemma Fast.ip_sum (hc : Fast c) (hf : Continuous f) (t) :
    HasSum (fun i => sliceIP f (c i • slice t (mode i))) (sliceIP f (slice t (synth c))) := by
  obtain ⟨b, hb, h⟩ := hc.main 0
  simp only [ip]
  refine hasSum_integral_of_dominated_convergence (fun i q => ‖hsB‖ * ‖f q‖ * b i)
    (fun i => (cont_hs hf ((cm_slice (cm_mode i) t).continuous.const_smul _)).aestronglyMeasurable)
    (fun i => .of_forall fun q => (hsB.le_opNorm₂ ..).trans ?_)
    (.of_forall fun q => hb.mul_left _) ?_
    (.of_forall fun q => (hsB (f q)).hasSum (hc.hasSum (t, q)))
  · exact mul_le_mul_of_nonneg_left (frNorm_le_iff.mp (h i (t, q)) [] le_rfl) (by positivity)
  · simp only [tsum_mul_left]
    exact S3.ci ((continuous_const.mul hf.norm).mul continuous_const)

lemma Fast.amplitude (hc : Fast c) (t i) :
    amp i (slice t (synth c)) = phase i t * c i := by
  have h := (hc.ip_sum (cont_wave i) t).div_const (power i.2.1)
  change HasSum (fun j => TT.amp i (c j • slice t (mode j))) _ at h
  rw [amp, ← h.tsum_eq]
  rw [tsum_eq_single i]
  · rw [slice_mode, amp_smul, amp_smul, amp_wave, ite_eq_left rfl, mul_one, mul_comm]
  · intro j h
    rw [slice_mode, amp_smul, amp_smul, amp_wave, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

lemma ip_amp (i) (f : SpaceF) :
    sliceIP (wave i) f = amp i f * power i.2.1 := by
  rw [amp, div_mul_cancel₀ _ (power_ne _)]

lemma Fast.parseval {d} (hc : Fast c) (hd : Fast d) (t) :
    HasSum (fun i => power i.2.1 * conj (c i) * d i)
      (sliceIP (slice t (synth c)) (slice t (synth d))) := by
  refine (hd.ip_sum (hc.free.tt t).smooth.continuous t).congr_fun fun i => ?_
  rw [slice_mode, ip_smul, ip_smul, ← ip_conj, ip_amp, hc.amplitude,
    map_mul, map_mul, Complex.conj_ofReal]
  have hp : phase i t * conj (phase i t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm, one_pow, Complex.ofReal_one]
  rw [mul_assoc (conj (phase i t)), ← mul_assoc (phase i t), hp]
  ring

lemma fast_amp (h : Cm S3 ∞ f) : Fast (fun i => amp i f) := by
  intro j
  obtain ⟨C, _, hc⟩ := amp_rapid j
  exact ⟨_, hc _ h _ le_rfl⟩

lemma IsTT.reconstruct (hf : IsTT f) :
    slice 0 (synth (fun i => amp i f)) = f :=
  ((fast_amp hf.smooth).free.tt 0).gapped.ext hf.gapped fun i => by
    rw [(fast_amp hf.smooth).amplitude, phase_zero, one_mul]

lemma Weight.mono {d : Index → ℂ} (hc : Weight j c B) (h : ∀ i, ‖d i‖ ≤ ‖c i‖) :
    Weight j d B :=
  fun i => (mul_le_mul_of_nonneg_left (h i) (pow_nonneg (pitch_pos _).le _)).trans (hc i)

lemma Fast.mono {d : Index → ℂ} (hc : Fast c) (h : ∀ i, ‖d i‖ ≤ ‖c i‖) : Fast d :=
  fun j => (hc j).imp (fun _ hj => hj.mono h)

lemma synth_amp_est (j : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f, Cm S3 ∞ f → ∀ {c : Index → ℂ},
      (∀ i, ‖c i‖ ≤ ‖amp i f‖) → ∀ x,
      eNorm j (synth c) x ≤ C * qSup k f univ := by
  obtain ⟨C, hc, h⟩ := synth_est j
  obtain ⟨D, hd, e⟩ := amp_rapid (j+10)
  refine ⟨2*(j+10)+2, _, mul_pos hc hd, fun f hf {c} hl x => ?_⟩
  rw [mul_assoc]
  exact h ((fast_amp hf).mono hl) (Weight.mono (e _ hf _ le_rfl) hl) x

/-! ## Cotton -/

lemma ofCotton_spec (hf : IsTT f) : IsTT (ofCotton f) ∧ cotton (ofCotton f) = f := by
  refine Classical.epsilon_spec (p := fun g => IsTT g ∧ cotton g = f) ?_
  let c i := amp i f / cubic i
  have hc : Fast c := (fast_amp hf.smooth).mono (fun i => by
    dsimp [c]; rw [norm_div]
    exact div_le_self (norm_nonneg _) (norm_cubic i))
  have ht := hc.free.tt 0
  refine ⟨_, ht, (tt_cotton ht.smooth ht.stf).gapped.ext hf.gapped fun i => ?_⟩
  rw [amp_cotton ht.smooth ht.stf, hc.amplitude, phase_zero, one_mul]
  exact mul_div_cancel₀ _ (cubic_ne i)

lemma ofCotton_est (j : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f, IsTT f →
      qSup j (ofCotton f) univ ≤ C * qSup k f univ := by
  obtain ⟨k, C, hc, h⟩ := synth_amp_est j
  refine ⟨k, C, hc, fun f hf => frSup_le (mul_nonneg hc.le frSup_nonneg) fun q _ => ?_⟩
  obtain ⟨ht, e⟩ := ofCotton_spec hf
  have b i : ‖amp i (ofCotton f)‖ ≤ ‖amp i f‖ := by
    conv_rhs => rw [← e, amp_cotton ht.smooth ht.stf, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (norm_cubic i)
  rw [← ht.reconstruct]
  refine le_trans ?_ (h _ hf.smooth b (0, q))
  have hd := (fast_amp ht.smooth).free.smooth
  apply frNorm_le_iff.mpr
  intro w hw
  unfold slice
  rw [← Qderivs, ← Ederivs_space w (hd.order _ _)]
  exact norm_frDs_le_frNorm (by simpa)

/-! ## Propagation by spherical means -/

lemma sine_mult (hf : Continuous f) (t m k) :
    project m k (S3.sine t f) =
      (Complex.sin ((m+1)*t)/(m+1)) • project m k f := by
  rw [project, S3.sine_project hf, ← Complex.coe_smul, left_smul (cont_right hf _)]
  push_cast
  rfl

lemma slope_mult (hf : Cm S3 ∞ f) (t m k) :
    project m k (S3.slopeSine t f) = Complex.cos ((m+1)*t) • project m k f := by
  rw [project, S3.slopeSine_project hf.one, ← Complex.coe_smul, left_smul (cont_right hf.continuous _)]
  push_cast
  rfl

def propagator (t : ℝ) (m k : ℕ) : ℂ :=
  Complex.exp (-2 * Complex.I * t) * (Complex.cos ((m+1)*t) +
    Complex.I * ((Complex.sin ((m+1)*t)/(m+1)) * (2 - κ m k)))

lemma IsTT.evol_mult (hf : IsTT f) (t) :
    Continuous (slice t (evol f)) ∧ ∀ m k, project m k (slice t (evol f)) =
      propagator t m k • project m k f := by
  let g := (2:ℂ) • f - curl f
  have hg : Cm S3 ∞ g := (zcm hf.smooth _).sub (cm_curl hf.smooth)
  have hs : Cm S3 ∞ (S3.slopeSine t f) :=
    cm_slice (S3.cm_slopeSine le_rfl (by simp) hf.smooth) t
  have hv := (S3.cm_sine_fixed le_rfl hg t)
  have ha := (zcm hv Complex.I).continuous
  rw [show slice t (evol f) = Complex.exp (-2 * Complex.I * t) •
    (S3.slopeSine t f + Complex.I • S3.sine t g) from rfl]
  refine ⟨continuous_const.smul (hs.continuous.add ha), fun m k => ?_⟩
  rw [project_smul (hs.continuous.add ha), project_add hs.continuous ha, project_smul hv.continuous,
    sine_mult hg.continuous, slope_mult hf.smooth,
    project_sub (zcm hf.smooth _).continuous (cm_curl hf.smooth).continuous,
    project_smul hf.smooth.continuous, project_curl hf.smooth hf.stf, ← sub_smul,
    smul_smul _ (2 - κ m k), smul_smul Complex.I, ← add_smul, smul_smul]
  rfl

lemma propagator_index (i : Index) (t) :
    propagator t (right i) (left i) = phase i t := by
  have hn : (right i : ℂ) + 1 ≠ 0 := by exact_mod_cast (right i).succ_ne_zero
  have hor : (2:ℂ) - note i = right i + 1 ∨ (2:ℂ) - note i = -(right i + 1:ℂ) := by
    cases h : i.1
    · left
      simp [note, sign, pitch, GMode.freq, right, h]; ring
    · right
      simp [note, sign, pitch, GMode.freq, right, h]; ring
  rw [propagator, κ_index, phase, show -Complex.I * note i * t =
    -2 * Complex.I * t + ((2:ℂ) - note i) * t * Complex.I by ring, Complex.exp_add,
    Complex.exp_mul_I]
  rcases hor with h|h
  · rw [h, div_mul_cancel₀ _ hn, mul_comm Complex.I]
  · rw [h, neg_mul ((right i:ℂ)+1), Complex.cos_neg, Complex.sin_neg, mul_neg, div_mul_cancel₀ _ hn,
      mul_comm Complex.I]

lemma slice_ext {F G : WaveF} (h : ∀ t, slice t F = slice t G) : F = G :=
  funext fun x => congrFun (h x.1) x.2

lemma IsTT.evol_eq (hf : IsTT f) : evol f = synth (fun i => amp i f) := by
  apply slice_ext
  intro t
  obtain ⟨h, hm⟩ := hf.evol_mult t
  have hc := fast_amp hf.smooth
  refine Gapped.ext ⟨h, fun m k neg => by rw [hm, hf.gapped.2 _ _ neg, smul_zero]⟩
    (hc.free.tt t).gapped fun i => ?_
  rw [← amp_project_self h, hm, amp_smul, amp_project_self hf.smooth.continuous,
    propagator_index, hc.amplitude]

lemma free_evol (hf : IsTT f) : Free (evol f) :=
  hf.evol_eq.symm ▸ (fast_amp hf.smooth).free

lemma evol_zero (hf : IsTT f) : slice 0 (evol f) = f := by rw [hf.evol_eq, hf.reconstruct]

lemma evol_est (j : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f, IsTT f →
      ∀ x, eNorm j (evol f) x ≤ C * qSup k f univ := by
  obtain ⟨k, C, hc, h⟩ := synth_amp_est j
  exact ⟨k, C, hc, fun _ hf => by rw [hf.evol_eq]; exact h _ hf.smooth (fun _ => le_rfl)⟩

attribute [local instance] S3.topGroup

lemma curl_near_zero {q} (h : f =ᶠ[𝓝 q] 0) : curl f q = 0 := by
  have hr : row f q = 0 := Prod.ext h.eq_of_nhds (funext fun i => by
    change Qderiv i f q = 0
    rw [Qderiv, frD_congr _ _ h, frD_zero]; rfl)
  rw [curl_op, Function.comp_apply, hr, map_zero]

lemma cone_evol (x : ESU) (h : ∀ n : S2, f =ᶠ[𝓝 (S3.polar (-x.1) n * x.2)] 0) :
    evol f x = 0 := by
  have sin {t : ℝ} {g : SpaceF} (hg : ∀ n : S2, g (S3.polar (-t) n * x.2) = 0) :
      S3.sine t g x.2 = 0 := by simp [S3.sine, hg]
  let P (z : ℝ × S2) := S3.polar (-z.1) z.2 * x.2
  have hP : Continuous P :=
    (S3.continuous_polar_of continuous_fst.neg continuous_snd).mul continuous_const
  have hh : {x.1} ×ˢ (univ : Set S2) ⊆ P ⁻¹' interior {q | f q = 0} := by
    rintro ⟨t, n⟩ ⟨(rfl : t = x.1), _⟩
    exact mem_interior_iff_mem_nhds.mpr (h n)
  obtain ⟨u, v, hu, _, hx, hv, hz⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_interior.preimage hP) hh
  have he : (fun t => S3.sine t f x.2) =ᶠ[𝓝 x.1] 0 := by
    filter_upwards [hu.mem_nhds (hx rfl)] with t ht
    exact sin fun n => interior_subset (s := {q | f q = 0}) (@hz (t, n) ⟨ht, hv (mem_univ _)⟩)
  rw [evol, S3.slopeSine, he.deriv_eq, sin]
  · simp
  intro n
  rw [Pi.sub_apply, Pi.smul_apply, (h n).eq_of_nhds, curl_near_zero (h n),
    Pi.zero_apply, smul_zero, sub_self]

/-! ## Symmetries and linearity -/

def reverse (c : Index → ℂ) (i : Index) : ℂ := conj (c (!i.1, i.2))

lemma phase_flip (i : Index) (t) : conj (phase (!i.1, i.2) t) = phase i t := by
  rw [phase, phase, ← Complex.exp_conj]
  congr 1
  rcases i with ⟨_|_, k⟩ <;> simp [note, sign, pitch]

lemma Weight.reverse (hc : Weight j c B) : Weight j (TT.reverse c) B := by
  intro i
  rw [TT.reverse, Complex.norm_conj]
  exact hc (!i.1, i.2)

lemma Fast.reverse (hc : Fast c) : Fast (TT.reverse c) :=
  fun j => (hc j).imp (fun _ hj => hj.reverse)

lemma Fast.synth_reverse (hc : Fast c) :
    synth (TT.reverse c) = bar (flip (synth c)) := by
  refine slice_ext fun t => ?_
  change _ = dual (slice t (synth c))
  refine (hc.reverse.free.tt t).gapped.ext (hc.free.tt t).gapped.mirror.bar fun i => ?_
  rw [hc.reverse.amplitude, amp_dual, hc.amplitude, map_mul, phase_flip]
  rfl

lemma reverse_amp_eq (h : mirror f = bar f) : reverse (fun i => amp i f) = fun i => amp i f :=
  funext fun i => by rw [reverse, ← amp_dual, dual, h, bar_twice]

lemma reality_evol (hf : IsTT f) (h : mirror f = bar f) : flip (evol f) = bar (evol f) := by
  rw [hf.evol_eq]
  conv_rhs => rw [← reverse_amp_eq h, (fast_amp hf.smooth).synth_reverse, bar_twice]

variable {d : Index → ℂ}

lemma Fast.add (hc : Fast c) (hd : Fast d) : Fast (c+d) := by
  intro j
  obtain ⟨A, ha⟩ := hc j
  obtain ⟨B, hb⟩ := hd j
  refine ⟨A+B, fun i => (mul_le_mul_of_nonneg_left (norm_add_le (c i) (d i))
    (pow_nonneg (pitch_pos i).le j)).trans ?_⟩
  rw [mul_add]
  exact add_le_add (ha i) (hb i)

lemma synth_zero : synth 0 = 0 := by ext x : 1; simp [synth]

lemma Fast.synth_add (hc : Fast c) (hd : Fast d) : synth (c+d) = synth c + synth d := by
  funext x
  rw [synth]
  exact (((hc.hasSum x).add (hd.hasSum x)).congr_fun fun i => add_smul ..).tsum_eq

lemma Fast.synth_smul (hc : Fast c) (z : ℂ) : synth (z • c) = z • synth c := by
  funext x
  rw [synth]
  exact (((hc.hasSum x).const_smul z).congr_fun fun i => (smul_smul z (c i) _).symm).tsum_eq

lemma Fast.shift_iff (hc : Fast c) (hd : Fast d) (t) :
    (∀ x, synth c (ESU.shift t x) = synth d x) ↔ ∀ i, phase i t * c i = d i := by
  constructor
  · intro h i
    have e : slice t (synth c) = slice 0 (synth d) := funext fun p => by
      simpa [slice, ESU.shift] using h (0, p)
    rw [← hc.amplitude, e, hd.amplitude, phase_zero, one_mul]
  · intro h x
    have e : slice (x.1 + t) (synth c) = slice x.1 (synth d) := by
      refine (hc.free.tt _).gapped.ext (hd.free.tt _).gapped fun i => ?_
      rw [hc.amplitude, hd.amplitude, phase_add, mul_assoc, h]
    exact congrFun e x.2

lemma phase_pi (i : Index) : phase i π * (-1:ℂ)^(right i) = -1 := by
  have hp (n : ℕ) : (-1:ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  obtain ⟨b, k⟩ := i
  have he : phase (false, k) π = (-1)^(k.1+3) := by
    rw [phase, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
    congr 1
    simp [note, sign, pitch, GMode.freq]
    ring
  cases b
  · rw [he]
    change _ * (-1)^(k.1+3+1) = _
    rw [pow_succ _ (k.1+3), ← mul_assoc, hp, one_mul]
  · rw [← phase_flip]
    change conj (phase (false, k) π) * (-1)^k.1 = _
    rw [he, map_pow, map_neg, map_one, pow_add, mul_comm ((-1)^k.1), mul_assoc, hp]
    norm_num

lemma synth_projective (c) (x) :
    synth c (ESU.shift π (ESU.opposite x)) = -synth c x := by
  unfold synth
  rw [← tsum_neg]
  apply tsum_congr
  intro i
  simp only [mode, ESU.shift, ESU.opposite, (both_wave i).antipode, phase_add, smul_smul]
  rw [mul_assoc (phase i _), phase_pi, mul_neg_one, mul_neg, neg_smul]

lemma hasSum_pos {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {g : Index → E} {a} (h : HasSum g a) (hz : ∀ k, g (false, k) = 0) :
    HasSum (fun k => g (true, k)) a := by
  have hi : Function.Injective (fun k : GMode => (true, k)) := fun _ _ e => congrArg Prod.snd e
  refine (hi.hasSum_iff ?_).mpr h
  rintro ⟨_|_, k⟩ hk
  · exact hz k
  · exact (hk ⟨k, rfl⟩).elim

lemma Fast.sum_pos (hc : Fast c) (hz : ∀ k, c (false, k) = 0) (x) :
    HasSum (fun k => c (true, k) • mode (true, k) x) (synth c x) :=
  hasSum_pos (g := fun i => c i • mode i x) (hc.hasSum x) (fun k => by rw [hz, zero_smul])

/-! ## Cutoff approximation -/

private lemma wt_le (hc : Weight (j+1) c B) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, d i = 0 ∨ d i = c i ∧ r ≤ pitch i) :
    Weight j d (B/r) := by
  intro i
  apply (le_div_iff₀ hr).mpr
  refine le_trans ?_ (hc i)
  rcases h i with he|⟨he, hi⟩
  · rw [he, norm_zero, mul_zero, zero_mul]; positivity
  · rw [he, pow_succ, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
      (norm_nonneg _)

lemma slice_add (t) (F G : WaveF) : slice t (F+G) = slice t F + slice t G := rfl

lemma slice_dual (t) (F : WaveF) : slice t (bar (flip F)) = dual (slice t F) := rfl

lemma approx : ∃ C : ℝ, 0 < C ∧ ∀ f, IsTT f → mirror f = bar f →
    ∀ (t B : ℝ), 0 < B → ∀ s : Finset GMode, (∀ k : GMode, k.freq < B → k ∈ s) →
      ∃ c : GMode → ℂ, ∀ p : S3,
        let g := ∑ k ∈ s, c k • slice t (mode (true, k))
        ‖f p - (g + dual g) p‖ ≤ C / B * qSup 100 f univ := by
  obtain ⟨A, ha, a⟩ := amp_rapid 11
  obtain ⟨D, hd, h⟩ := synth_est 0
  refine ⟨D*A, mul_pos hd ha, fun f hf hr t B hb s hs => ?_⟩
  let c i := amp i f
  have hc : Fast c := fast_amp hf.smooth
  let u (i : Index) := if i.1 ∧ i.2 ∈ s then c i else 0
  let v (i : Index) := if i.2 ∈ s then 0 else c i
  have huv : u + reverse u + v = c := by
    funext i
    have hc' : reverse c i = c i := congrFun (reverse_amp_eq hr) i
    unfold reverse at hc'
    by_cases hm : i.2 ∈ s
    · cases h : i.1
      · simpa [u, v, reverse, hm, h] using hc'
      · simp [u, v, reverse, hm, h]
    · simp [u, v, reverse, hm]
  have hu : Fast u := hc.mono (fun i => by dsimp [u]; split <;> simp)
  have hv : Fast v := hc.mono (fun i => by dsimp [v]; split <;> simp)
  have hvb : Weight (0+10) v (A * qSup 100 f univ / B) := by
    refine wt_le (a _ hf.smooth 100 (by decide)) hb fun i => ?_
    dsimp [v]
    split
    · exact Or.inl rfl
    · rename_i hm
      exact Or.inr ⟨rfl, le_of_not_gt (mt (hs _) hm)⟩
  let w (k : GMode) := u (true, k) / phase (true, k) t
  have hw : ∑ k ∈ s, w k • slice t (mode (true, k)) = slice 0 (synth u) := by
    funext p
    rw [Finset.sum_apply, slice, ← (hu.sum_pos (by simp [u]) (0, p)).tsum_eq, tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [slice, w, mode]
      rw [phase_zero, one_smul, smul_smul, div_mul_cancel₀ _
        (show phase (true, k) t ≠ 0 from Complex.exp_ne_zero _)]
    · intro k hk
      simp [u, hk]
  have he : f = slice 0 (synth c) := hf.reconstruct.symm
  rw [← huv, (hu.add hu.reverse).synth_add hv, hu.synth_add hu.reverse, hu.synth_reverse] at he
  rw [slice_add, slice_add, slice_dual] at he
  refine ⟨w, fun p => ?_⟩
  dsimp only
  rw [hw, show f p = _ from congrFun he p, Pi.add_apply, add_sub_cancel_left]
  refine (norm_le_frNorm ESU.frame 0 (synth v) (0, p)).trans ((h hv hvb (0, p)).trans_eq ?_)
  ring

end

open Set MeasureTheory Filter
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise Real Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Doubling and projecting a solution -/

namespace Quilt

def hemi : Set S3 := {q | 0 ≤ S3.z q}

def orient (b : Bool) (q : S3) := if b then q else -q
def side (q : S3) : Bool := decide (0 ≤ S3.z q)
def root (q : S3) := orient (side q) q

variable {E : Type*}

/-- `true`: positive hemisphere; `false`: negative one, represented on
the positive one via antipode. Use the positive value at the equator. -/
def stitch (g : Bool → S3 → E) (q : S3) : E := g (side q) (root q)

def Match (g : Bool → S3 → E) : Prop :=
  ∀ q, S3.z q = 0 → g true q = g false (-q)

lemma z_neg (q : S3) : S3.z (-q) = -S3.z q := rfl
lemma opp (q : S3) : - -q = q := Subtype.ext (neg_neg q.val)
lemma orient_twice (b q) : orient b (orient b q) = q := by cases b; exact opp _; rfl

lemma root_hemi (q) : root q ∈ hemi := by
  by_cases h : 0 ≤ S3.z q
  · simp [root, side, h, orient, hemi]
  · simp [root, side, h, orient, hemi]
    exact neg_nonneg.mpr (le_of_not_ge h)

variable {g : Bool → S3 → E}

lemma pos {q} (h : 0 ≤ S3.z q) : stitch g q = g true q := by
  simp [stitch, root, orient, side, h]

lemma neg {q} (h : S3.z q < 0) : stitch g q = g false (-q) := by
  simp [stitch, root, orient, side, not_le.mpr h]

lemma neg_ae : (fun q => stitch g (-q)) =ᵐ[area3.restrict hemi] g false := by
  filter_upwards [S3.ae_half_pos] with q h
  rw [neg (show S3.z (-q) < 0 from neg_lt_zero.mpr h), opp]

lemma Match.neg (hg : Match g) {q} (h : S3.z q ≤ 0) : stitch g q = g false (-q) := by
  rcases h.lt_or_eq with h|h
  · exact Quilt.neg h
  · rw [pos h.ge, hg _ h]

variable [NormedAddCommGroup E]

lemma integrable (hg : ∀ b, ContinuousOn (g b) hemi) : Integrable (stitch g) area3 := by
  rw [S3.area_split, integrable_add_measure]
  constructor
  · exact ((hg true).congr (fun _ h => pos h)).integrableOn_compact S3.compact_hemi
  · apply (S3.half_mp_neg.integrable_comp_emb S3.embedding_neg).mp
    exact Integrable.congr ((hg false).integrableOn_compact S3.compact_hemi) neg_ae.symm

lemma integrable_prob (hg : ∀ b, ContinuousOn (g b) hemi) : Integrable (stitch g) prob3 := by
  have h := integrable hg
  rwa [S3.area_eq_prob, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at h

variable [NormedSpace ℝ E]

lemma integral (hg : ∀ b, ContinuousOn (g b) hemi) :
    ∫ q, stitch g q ∂area3 = (∫ q in hemi, g true q ∂area3) + ∫ q in hemi, g false q ∂area3 := by
  rw [S3.integral_split_neg (integrable hg)]
  exact congrArg₂ (· + ·) (setIntegral_congr_fun S3.compact_hemi.measurableSet
    (fun _ h => pos h)) (integral_congr_ae neg_ae)

lemma equator_neg (u : S2) : S3.equator (-u) = -S3.equator u := by
  apply Subtype.ext
  change packQ (-u.val) 0 = -packQ u.val 0
  ext i
  fin_cases i <;> simp [packQ]

def Frayed (g : Bool → S3 → E) : Prop :=
  ∀ b q, q ∈ hemi → CmAt S3 1 (g b) q

def Q (i : Fin 3) (g : Bool → S3 → E) (b : Bool) := Qderiv i (g b)

lemma Frayed.cont (hg : Frayed g) (b) : ContinuousOn (g b) hemi :=
  fun _ h => (hg b _ h).continuousAt.continuousWithinAt

lemma Frayed.contQ (hg : Frayed g) (i b) : ContinuousOn (Q i g b) hemi :=
  fun _ h => ((hg b _ h).frD (r := 0) S3.isDFrame i
    (by simp)).continuousAt.continuousWithinAt

lemma stokes (hg : Frayed g) (i) :
    ∫ q, stitch (Q i g) q ∂area3 =
      (∫ u : S2, u.val i • g true (S3.equator u) ∂area2) -
      ∫ u : S2, u.val i • g false (-S3.equator u) ∂area2 := by
  have he : MeasurableEmbedding (fun u : S2 => -u) :=
    S2.area_mp_neg.measurable.measurableEmbedding
      (Function.LeftInverse.injective (g := Neg.neg) (fun _ => Subtype.ext (neg_neg _)))
  rw [integral (hg.contQ i)]
  unfold Q hemi
  rw [integral_Qderiv_half (hg true), integral_Qderiv_half (hg false),
    ← S2.area_mp_neg.integral_comp he (fun u => u.val i • g false (S3.equator u))]
  rw [sub_eq_add_neg, ← integral_neg]
  exact congrArg (_ + ·) (integral_congr_ae (.of_forall fun u => by
    dsimp; rw [equator_neg, ← neg_smul]; rfl))

lemma stokes_match (hg : Frayed g) (hm : Match g) (i) :
    ∫ q, stitch (Q i g) q ∂area3 = 0 := by
  rw [stokes hg]
  simp_rw [fun u => hm _ (S3.z_equator u)]
  rw [sub_self]

lemma cd_orient {k} (b) : Cd S3 S3 k (orient b) := by
  cases b
  · exact S3.cd_neg
  · exact S3.reg

section

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]
variable {a : S3 → R}

def test (a : S3 → R) (g : Bool → S3 → E) (b : Bool) (q : S3) :=
  a (orient b q) • g b q

omit [NormedSpace ℝ E] [NormedAlgebra ℝ R] [IsBoundedSMul R E] [IsScalarTower ℝ R E] in
lemma stitch_test (a : S3 → R) (g : Bool → S3 → E) (q) :
    stitch (test a g) q = a q • stitch g q := by
  rw [stitch, test, root, orient_twice]; rfl

lemma test_frayed (hg : Frayed g) (ha : Cm S3 1 a) : Frayed (test a g) :=
  fun b _ h => (ha.comp (cd_orient b) _).smul (hg b _ h)

omit [NormedSpace ℝ E] [NormedAlgebra ℝ R] [IsBoundedSMul R E] [IsScalarTower ℝ R E] in
lemma test_match (hm : Match g) (a : S3 → R) : Match (test a g) := by
  intro q h
  change a q • g true q = a (- -q) • g false (-q)
  rw [hm q h, opp]

omit [NormedSpace ℝ E] [NormedAlgebra ℝ R] [IsScalarTower ℝ R E] in
lemma integrable_test (hg : ∀ b, ContinuousOn (g b) hemi) (ha : Continuous a) :
    Integrable (fun q => a q • stitch g q) area3 := by
  simp_rw [← stitch_test]
  exact integrable (fun b =>
    ((ha.comp (cd_orient (k := 0) b).continuous).continuousOn.smul (hg b)))

lemma integral_parts (hg : Frayed g) (ha : Cm S3 1 a) (i) :
    ∫ q, stitch (Q i (test a g)) q ∂area3 =
      (∫ q, Qderiv i a q • stitch g q ∂area3) +
      ∫ q, a q • stitch (Q i g) q ∂area3 := by
  rw [← integral_add (integrable_test hg.cont (S3.continuous_Qderiv ha _))
    (integrable_test (hg.contQ i) ha.continuous)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have h (b p) : Qderiv i (a ∘ orient b) p = Qderiv i a (orient b p) := by
    cases b
    · exact Qderiv_neg_arg (ha _) i
    · rfl
  have e := frD_smul S3.frame
    (ha.comp (cd_orient (side q)) _) (hg (side q) _ (root_hemi q)) i
  change _ = Qderiv i _ _ • _ + a (orient (side q) (root q)) • _ at e
  rw [h, root, orient_twice] at e
  exact e

end

variable [CompleteSpace E]

lemma Q_project {f : S3 → E} (hf : Continuous f) (n i p) :
    (∫ q, Qderiv i (S3.kernel n p) q • f q ∂prob3) +
      Qderiv i (S3.project n f) p = 0 := by
  let k := S3.kernel n p
  have hk : S3.HasDegree n k := S3.kernel_deg n p
  let hF := S3.project_deg (S3.ci hf) n
  have h := integral_Qderiv_eq_zero (hk.cm.smul hF.cm) i
  rw [S3.int_area, smul_eq_zero] at h
  have h := h.resolve_left (by positivity)
  have e := S3.int_project (hk.Qderiv i).1 hf (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) n
  rw [(hk.Qderiv i).2] at e
  change (∫ q, Qderiv i k q • S3.project n f q ∂prob3) = ∫ q, Qderiv i k q • f q ∂prob3 at e
  rw [← e, ← (hF.Qderiv i).2, S3.project, ← integral_add]
  · refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) h
    exact (frD_smul _ (hk.cm q) (hF.cm q) i).symm
  · exact S3.ci ((hk.Qderiv i).1.smul hF.1)
  · exact S3.ci (hk.1.smul (hF.Qderiv i).1)

/-- A piecewise Q derivative crosses the Fourier projector: there
is no jump term if the values match. -/
lemma project_Q (hg : Frayed g) (hm : Match g) (hc : Continuous (stitch g)) (n i) :
    S3.project n (stitch (Q i g)) = Qderiv i (S3.project n (stitch g)) := by
  funext p
  have hk : Cm S3 1 (S3.kernel n p) := (S3.kernel_deg n p).cm
  have h := stokes_match (test_frayed hg hk) (test_match hm _) i
  rw [integral_parts hg hk, S3.int_area, S3.int_area, ← smul_add, smul_eq_zero] at h
  exact add_left_cancel ((h.resolve_left (by positivity)).trans (Q_project hc n i p).symm)

end Quilt

namespace Quilt

variable {E : Type*}

def slicePair (g : Bool → ESU → E) (t) (b) (q) := g b (t, q)
def sew (g : Bool → ESU → E) (x : ESU) : E := stitch (slicePair g x.1) x.2

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Seam (g : Bool → ESU → E) : Prop where
  smooth : ∀ b x, x ∈ ESU.half → CmAt ESU ∞ (g b) x
  matchesAt : ∀ t, Match (slicePair g t)

variable {g : Bool → ESU → E}

lemma Seam.frayed (h : Seam g) (t) : Frayed (slicePair g t) :=
  fun b q hq => (h.smooth b (t, q) hq).one.slice_right S3.reg

lemma Seam.sew_pos (_h : Seam g) {x} (hx : x ∈ ESU.half) : sew g x = g true x :=
  pos hx

lemma Seam.sew_neg (h : Seam g) {x} (hx : x ∈ ESU.half) :
    sew g (ESU.opposite x) = g false x := by
  change stitch (slicePair g x.1) (-x.2) = _
  rw [(h.matchesAt x.1).neg (show S3.z (-x.2) ≤ 0 from neg_nonpos.mpr hx), opp]
  rfl

lemma Seam.cont (h : Seam g) : Continuous (sew g) := by
  have hc b : ContinuousOn (g b) ESU.half :=
    fun x hx => (h.smooth b x hx).continuousAt.continuousWithinAt
  have hz : Continuous ESU.z := S3.continuous_z.comp continuous_snd
  have u : univ = ESU.half ∪ {x | ESU.z x ≤ 0} :=
    eq_comm.mp (eq_univ_of_forall fun x => le_total 0 (ESU.z x))
  rw [← continuousOn_univ, u]
  refine ((hc true).congr (fun _ hx => h.sew_pos hx)).union_of_isClosed ?_
    (isClosed_le continuous_const hz) (isClosed_le hz continuous_const)
  have he : MapsTo ESU.opposite {x | ESU.z x ≤ 0} ESU.half :=
    fun x hx => neg_nonneg.mpr (show ESU.z x ≤ 0 from hx)
  exact ((hc false).comp (ESU.cd_opposite (k := 0)).continuous.continuousOn
    he).congr (fun x hx => (h.matchesAt x.1).neg hx)

def time (g : Bool → ESU → E) (b) := Ederiv 0 (g b)
def times (n : ℕ) (g : Bool → ESU → E) (b) := Ederivs (List.replicate n 0) (g b)

lemma times_zero : times 0 g = g := rfl
lemma times_succ (n) : times (n+1) g = time (times n g) := by
  unfold times; rw [List.replicate_succ]; rfl

lemma Seam.time (h : Seam g) : Seam (time g) := by
  refine ⟨fun b _ hx => (h.smooth b _ hx).Ederiv _, fun t q hq => ?_⟩
  have e : (fun s => g true (s, q)) = fun s => g false (s, -q) :=
    funext fun s => h.matchesAt s q hq
  rw [slicePair, slicePair, Quilt.time, Quilt.time,
    Ederiv_time (h.smooth _ (t, q) hq.ge).one,
    Ederiv_time (h.smooth _ (t, -q) (neg_nonneg.mpr hq.le)).one, e]

lemma Seam.times (h : Seam g) (n) : Seam (times n g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [times_succ]; exact ih.time

lemma Seam.diff (h : Seam g) (t q) :
    HasDerivAt (fun s => sew g (s, q)) (sew (Quilt.time g) (t, q)) t :=
  hasDerivAt_Ederiv (h.smooth (side q) (t, root q) (root_hemi q)).one

end Quilt

namespace Quilt

structure Song (g : Bool → ESU → CM 3) : Prop extends Seam g where
  stf : ∀ b x, x ∈ ESU.half → IsSTF (g b x)
  dirac : ∀ b x, x ∈ ESU.half → d Complex.I (g b) x = 0

def part (g : Bool → ESU → CM 3) (t) := slice t (sew g)

variable {g : Bool → ESU → CM 3}

lemma Seam.part_cont (h : Seam g) (t) : Continuous (part g t) :=
  h.cont.comp (continuous_const.prodMk continuous_id')

lemma projected_op (h : Seam g) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (op : Row (CM 3) →L[ℂ] F) (t n) :
    op ∘ row (S3.project n (part g t)) =
      S3.project n (stitch (fun b => op ∘ row (slicePair g t b))) := by
  let u b := row (slicePair g t b)
  have hu : Integrable (stitch u) prob3 := integrable_prob fun b =>
    ((h.frayed t).cont b).prodMk (continuousOn_pi.mpr fun i => (h.frayed t).contQ i b)
  have e : row (S3.project n (part g t)) = S3.project n (stitch u) := by
    funext q
    refine Prod.ext (congrFun (S3.project_clm hu (ContinuousLinearMap.fst ..) n) q) ?_
    funext i
    change Qderiv i (S3.project n (stitch (slicePair g t))) q = _
    rw [← project_Q (h.frayed t) (h.matchesAt t) (h.part_cont t)]
    exact congrFun (S3.project_clm hu ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ..)) n) q
  rw [e]
  exact (S3.project_clm hu (op.restrictScalars ℝ) n).symm

lemma Song.eqns (h : Song g) (t b q) (hq : q ∈ hemi) :
    curl (slicePair g t b) q = Complex.I • time g b (t, q) ∧
    div (slicePair g t b) q = 0 := by
  have e := h.dirac b (t, q) hq
  rw [d_slice _ (h.smooth b _ hq).one] at e
  refine ⟨?_, congrArg Prod.snd e⟩
  have h' : time g b (t, q) = -(Complex.I • curl (slicePair g t b) q) :=
    eq_neg_of_add_eq_zero_left (congrArg Prod.fst e)
  rw [h', smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]

lemma Song.tt (h : Song g) (t n) : IsTT (S3.project n (part g t)) := by
  have hc := h.toSeam.part_cont t
  refine ⟨S3.cm_project (S3.ci hc) n, stf_s3_project hc
    (fun q => h.stf (side q) (t, root q) (root_hemi q)) n, ?_⟩
  change divL ∘ row _ = _
  rw [projected_op h.toSeam]
  refine Eq.trans ?_ (S3.project_zero n)
  exact congrArg (S3.project n) (funext fun q => (h.eqns t _ _ (root_hemi q)).2)

lemma Song.curl (h : Song g) (t n) :
    curl (S3.project n (part g t)) = Complex.I • S3.project n (part (time g) t) := by
  rw [curl_op, projected_op h.toSeam, ← right_smul (h.toSeam.time.part_cont t)]
  apply congrArg
  funext q
  have e := (h.eqns t (side q) _ (root_hemi q)).1
  rw [curl_op] at e
  exact e

lemma Song.gapped (h : Song g) (t) : Gapped (part g t) := by
  have hc := h.toSeam.part_cont t
  refine ⟨hc, fun n k hg => ?_⟩
  have e := (h.tt t n).gapped.2 n k hg
  rw [project, (S3.project_deg (S3.ci hc) n).2] at e
  exact e

def vol (g : Bool → ESU → CM 3) (i) (t) := amp i (part g t)

lemma Song.vol_time (h : Song g) (i t) :
    vol (time g) i t = -Complex.I * note i * vol g i t := by
  have ht := h.tt t (right i)
  have e := amp_curl ht.smooth ht.stf i
  rw [h.curl, amp_smul, amp_s3_self (h.toSeam.time.part_cont t),
    amp_s3_self (h.toSeam.part_cont t)] at e
  unfold vol
  rw [mul_assoc, ← e, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

lemma Seam.vol_diff (h : Seam g) (i t) : HasDerivAt (vol g i) (vol (Quilt.time g) i t) t := by
  unfold vol amp
  simp_rw [ip]
  refine (S3.deriv_int (μ := area3) (g' := fun s q => hsB (wave i q) (part (Quilt.time g) s q))
    (fun s => cont_hs (cont_wave i) (h.part_cont s)) ?_ ?_ t).div_const _
  · exact ((hsB.continuous.comp ((cont_wave i).comp continuous_snd)).clm_apply h.time.cont)
  · exact fun s q => (hsB (wave i q)).hasFDerivAt.comp_hasDerivAt _ (h.diff s q)

lemma Song.phase (h : Song g) (i t) : vol g i t = TT.phase i t * vol g i 0 := by
  have hd (s) : HasDerivAt (fun s => vol g i s / TT.phase i s) 0 s := by
    have e := (h.toSeam.vol_diff i s).div (phase_diff i s) (Complex.exp_ne_zero _)
    rw [h.vol_time, mul_assoc (-Complex.I * _), mul_left_comm (vol g i s), sub_self, zero_div] at e
    exact e
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [phase_zero, div_one] at he
  rw [← he, TT.phase, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

lemma Song.vol_times (h : Song g) (n i t) :
    vol (times n g) i t = (-Complex.I * note i)^n * vol g i t := by
  induction n generalizing t with
  | zero => rw [times_zero, pow_zero, one_mul]
  | succ n ih =>
    have hd := (h.toSeam.times n).vol_diff i t
    rw [funext ih] at hd
    rw [times_succ, hd.unique ((h.toSeam.vol_diff i t).const_mul _),
      h.vol_time, ← mul_assoc, pow_succ]

def stream (g : Bool → ESU → CM 3) (i) := vol g i 0

lemma Song.weight (h : Song g) (n) {B : ℝ}
    (hb : ∀ b q, q ∈ hemi → ‖times n g b (0, q)‖ ≤ B) :
    Weight n (stream g) (gain * B) := by
  intro i
  have e := amp_bound ((h.toSeam.times n).part_cont 0) zero_le_one
    (fun q => (one_mul _).trans_le (hb (side q) _ (root_hemi q))) i
  rw [one_mul, ← vol, h.vol_times, norm_mul, norm_pow, norm_mul,
    norm_neg, Complex.norm_I, norm_note, one_mul] at e
  exact e

lemma Song.fast (h : Song g) : Fast (stream g) := by
  intro n
  have hb (b) := S3.compact_hemi.exists_bound_of_continuousOn
    (((h.toSeam.times n).frayed 0).cont b)
  choose B he using hb
  exact ⟨_, h.weight n fun b q hq => (he b q hq).trans
    (Finset.le_sup' B (Finset.mem_univ b))⟩

lemma Song.reconstruct (h : Song g) : synth (stream g) = sew g := by
  apply slice_ext
  intro t
  change _ = part g t
  refine (h.fast.free.tt t).gapped.ext (h.gapped t) fun i => ?_
  rw [h.fast.amplitude]
  exact (h.phase i t).symm

lemma d_opposite (χ : ℂ) (f : ESU → CM 3) (x) :
    d χ (f ∘ ESU.opposite) x = d χ f (ESU.opposite x) :=
  congrArg (fun j => WCart.dirac χ (f _) j) (funext fun i => Ederiv_opposite i f x)

lemma exists_song {f} (hf : Free f) : ∃ g, Song g ∧ sew g = f := by
  let g (b : Bool) := if b then f else f ∘ ESU.opposite
  refine ⟨g, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro (_|_) x _
    · exact hf.smooth.comp ESU.cd_opposite x
    · exact hf.smooth x
  · intro t q _
    change f (t, q) = f (t, - -q)
    rw [opp]
  · rintro (_|_) x _
    · exact hf.stf (ESU.opposite x)
    · exact hf.stf x
  · rintro (_|_) x _
    · exact (d_opposite _ f _).trans (congrFun hf.dirac _)
    · exact congrFun hf.dirac x
  · funext x
    rw [sew, stitch, root]
    cases side x.2
    · change f (x.1, - -x.2) = f x
      rw [opp]
    · rfl

end Quilt

lemma Free.reconstruct {f} (hf : Free f) :
    synth (fun i => amp i (slice 0 f)) = f := by
  obtain ⟨g, h, rfl⟩ := Quilt.exists_song hf
  exact h.reconstruct

lemma evol_slice {f} (hf : Free f) : evol (slice 0 f) = f :=
  (hf.tt 0).evol_eq.trans hf.reconstruct

lemma Free.projective {f} (hf : Free f) (x) :
    f (ESU.shift π (ESU.opposite x)) = -f x := by
  rw [← hf.reconstruct, synth_projective]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
