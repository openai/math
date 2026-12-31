module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Mode

/-!
# Physical and oscillator energy

We show that, in our normalization, the physical half-space L² norm
of the rescaled Weyl field measures the 3/2 amplitude norm.
Combine the profiles into one complex tensor `signal`:
for real data its real and imaginary parts are precisely
the two physical tensors. Viewing this as synthesis in a second,
also orthogonal family (now with the sign recorded as helicity)
avoids cross terms. To pass to the physical half we use energy of the
mirror of a truncated field.

This completes the mode correspondence interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open RM Micro Years Wave.WStable MeasureTheory TT.Theory
open scoped ContDiff ComplexConjugate Real Matrix InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean FastInstances.Elementwise

sb_fix_matrix

variable [JointAPI] [BaseAPI] [TT.Theory] [WaveTTAPI]

open CEFE
open scoped ContDiff

/-! ## Pair of profiles -/

def flare (i : Tone) : S3 → CM 3 :=
  match i.1 with
  | .pos => TT.mirror (blade i)
  | .neg => blade i

def rayPair (i : Tone) (p : ESU) : CM 3 × CM 3 :=
  beat i p.1 • (flare i p.2, TT.mirror (flare i) p.2)

/-- Components are the would-be sum and difference E ± iB. -/
def decodeRaw (P : CM 3 × CM 3) : Two LorAlg :=
  packEye (((2 : ℂ)⁻¹ • (P.1 + P.2)).map Complex.re)
    ((-(Complex.I / 2) • (P.1 - P.2)).map Complex.re)

lemma pack_add (E H F G) :
    packEye (E+F) (H+G) = packEye E H + packEye F G := by
  unfold packEye
  simp only [show ∀ A B : Mat 3 3, (A+B).col = A.col + B.col from fun _ _ => rfl,
    Pi.add_apply, neg_add]
  rfl

lemma pack_smul (c : ℝ) (E H) :
    packEye (c • E) (c • H) = c • packEye E H := by
  unfold packEye
  simp only [show ∀ A : Mat 3 3, (c • A).col = c • A.col from fun _ => rfl, Pi.smul_apply,
    ← smul_neg]
  rfl

def decode : CM 3 × CM 3 →L[ℝ] Two LorAlg :=
  LinearMap.toContinuousLinearMap
    { toFun := decodeRaw
      map_add' := by
        intro P Q; simp only [decodeRaw, ← pack_add]
        congr 1 <;> ext <;> simp <;> ring
      map_smul' := by
        intro c P; simp only [decodeRaw, RingHom.id_apply, ← pack_smul]
        congr 1 <;> ext <;> simp <;> ring }

lemma flare_cm (i) : Cm S3 ∞ (flare i) := by
  unfold flare
  split
  · exact cm_mirror (both_cm (both_blade _))
  exact both_cm (both_blade _)

lemma rayPair_cm (i) : Cm ESU ∞ (rayPair i) := by
  have b : Cm line ∞ (beat i) := by
    rw [cm_iff_contDiff]
    change ContDiff ℝ ∞ (fun t => Complex.exp (-Complex.I * i.freq * Complex.ofRealCLM t))
    fun_prop
  exact (b.comp (cd_fst (reg_linear _))).smul
    (((flare_cm i).prodMk (cm_mirror (flare_cm i))).comp (cd_snd S3.reg))

lemma rayPair_eq (i c p) :
    eyeOne i c p = decode (c • rayPair i p) := by
  rcases p with ⟨t,q⟩
  rw [eyeOne, (eye_eq ..).1, (eye_eq ..).2]
  change _ = decodeRaw _
  simp only [decodeRaw, rayPair, Prod.smul_fst, Prod.smul_snd]
  rcases i with ⟨s,_⟩
  cases s <;> simp only [Sense.val, flare, mirror_mirror, Complex.ofReal_neg, Complex.ofReal_one] <;>
    congr 2 <;> module

lemma eyeOne_cm (i c) : Cm ESU ∞ (eyeOne i c) := by
  rw [show eyeOne i c = _ from funext (rayPair_eq i c)]
  exact (cm_const (y := decode)).clm_apply ((cm_const (y := c)).smul (rayPair_cm i))

section
variable [Request] [Design] [Moment]

def profiles (x : Tune) (p : ESU) : CM 3 × CM 3 :=
  ∑ i, x i • rayPair i.tone p

lemma eye_profiles (x : Tune) (p : ESU) :
    eyeMix x p = decode (profiles x p) := by simp only [eyeMix, profiles, map_sum, rayPair_eq]

lemma eyeMix_linear : IsLinearMap ℝ eyeMix where
  map_add x y := by
    funext p
    simp only [Pi.add_apply, eye_profiles, profiles, PiLp.add_apply, add_smul,
      Finset.sum_add_distrib, map_add]
  map_smul c x := by
    funext p
    simp only [Pi.smul_apply, eye_profiles, profiles, PiLp.smul_apply, smul_assoc,
      ← Finset.smul_sum, map_smul]

lemma cm_eyeMix (x : Tune) : Cm ESU ∞ (eyeMix x) := Cm.sum fun _ _ => eyeOne_cm _ _

def signal (x : Tune) (t : ℝ) : S3 → CM 3 :=
  ∑ i, (x i * beat i.tone t) • flare i.tone

lemma signal_cm (x : Tune) (t : ℝ) : Cm S3 ∞ (signal x t) := by
  unfold signal
  change Cm S3 ∞ (fun q => (∑ i, (x i * beat i.tone t) • flare i.tone) q)
  simp only [Finset.sum_apply]
  exact Cm.sum fun i _ => (cm_const (y := x i * beat i.tone t)).smul (flare_cm _)

def mirrorLin : (S3 → CM 3) →ₗ[ℂ] (S3 → CM 3) where
  toFun := TT.mirror
  map_add' := mirror_add
  map_smul' := mirror_smul

lemma profiles_pair (x : Tune) (t q) :
    profiles x (t,q) = (signal x t q, TT.mirror (signal x t) q) := by
  change _ = (_, mirrorLin (signal x t) q)
  unfold profiles signal
  simp only [rayPair, ← mul_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)

lemma mirror_flare (i) : TT.mirror (flare i) = TT.bar (flare i.flip) := by
  rw [eq_comm]
  have h : flare i.flip = TT.bar (TT.mirror (flare i)) := by
    rcases i with ⟨s,k⟩
    cases s
    · change blade _ = TT.bar (TT.mirror (TT.mirror _)); rw [mirror_mirror]; exact blade_flip _
    · change TT.mirror (blade _) = _
      rw [blade_flip, mirror_bar]
      rfl
  rw [h]; ext; simp [TT.bar]

lemma mirror_signal {x : Tune} (hx : Tune.real x) (t) :
    TT.mirror (signal x t) = TT.bar (signal x t) := by
  change mirrorLin _ = _
  nth_rw 1 [← show Tune.rev x = x from hx]
  simp only [signal, map_sum, map_smul, Tune.rev_apply]
  rw [← sum_flip]
  ext
  simp only [TT.bar, Finset.sum_apply, Matrix.sum_apply, Matrix.map_apply, map_sum, Pi.smul_apply,
    Matrix.smul_apply, Cal.flip_flip, smul_eq_mul, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h : mirrorLin (flare i.flip.tone) = TT.bar (flare i.tone) := by
    exact (mirror_flare i.flip.tone).trans (by
      rw [show i.flip.tone.flip = i.flip.flip.tone from rfl, Cal.flip_flip])
  rw [h, show i.flip.tone = i.tone.flip from rfl, beat_flip]
  rfl
end

/-! ## Algebraic energies -/

def encode : CM 3 →ₗ[ℝ] Two LorAlg where
  toFun g := packEye (g.map Complex.re) (g.map Complex.im)
  map_add' := by
    intro g h
    rw [← pack_add]
    congr 1
  map_smul' := by
    intro c g
    rw [RingHom.id_apply, ← pack_smul]
    congr 1 <;> ext <;> simp

lemma conjugate_decode (g : CM 3) : decode (g, g.map (starRingEnd ℂ)) = encode g := by
  change decodeRaw _ = packEye _ _
  simp only [decodeRaw]
  congr 1 <;> ext <;> simp [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] <;> ring

lemma encode_inj : Function.Injective encode := by
  intro g h e
  ext i j
  have f := congrArg (fun x : Two LorAlg => (x.1 j).1 i) e
  have z := congrArg (fun x : Two LorAlg => (x.1 j).2 i) e
  exact Complex.ext (neg_inj.mp f) (neg_inj.mp z)

abbrev Boxes := EuclideanSpace ℂ (Fin 3 × Fin 3)

-- Explicit modifier avoids a Lean compiler panic on this Euclidean-space construction.

noncomputable def box : CM 3 →ₗ[ℝ] Boxes where
  toFun g := WithLp.toLp 2 fun i => g i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma box_inj : Function.Injective box := by
  intro g h e
  ext i j
  exact congrArg (fun x : Boxes => x (i,j)) e

set_option backward.isDefEq.respectTransparency.types false in
lemma box_trace (g) : (‖box g‖ : ℂ)^2 = (gᴴ * g).trace := by
  trans ⟪box g, box g⟫_ℂ
  · symm; exact inner_self_eq_norm_sq_to_K _
  rw [PiLp.inner_apply]
  simp [box, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    show ∀ x : ℂ, conj x * x = (Complex.normSq x : ℂ) by intro; rw [mul_comm, Complex.mul_conj],
    Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm]

lemma box_ip (f : S3 → CM 3) :
    ((∫ q, ‖box (f q)‖ ^ 2 ∂area3 : ℝ) : ℂ) = TT.sliceIP f f := by
  rw [← integral_complex_ofReal, TT.sliceIP]
  simp only [Complex.ofReal_pow, box_trace]

lemma compare_sq {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X →ₗ[ℝ] Y) (hf : Function.Injective f) (g : X →ₗ[ℝ] Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖g x‖^2 ≤ C * ‖f x‖^2 := by
  obtain ⟨h,e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let L := LinearMap.toContinuousLinearMap (g ∘ₗ h)
  refine ⟨(‖L‖+1)^2, by positivity, fun x => ?_⟩
  have o : L (f x) = g x := congrArg g (LinearMap.congr_fun e x)
  rw [← mul_pow, ← o]
  exact pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm _).trans (by gcongr; linarith)) _

lemma box_ind (f : S3 → CM 3) {s : Set S3} (hs : MeasurableSet s) :
    ((∫ q in s, ‖box (f q)‖ ^ 2 ∂area3 : ℝ) : ℂ) =
    TT.sliceIP (s.indicator f) (s.indicator f) := by
  rw [← box_ip, ← integral_indicator hs]
  congr 2; ext
  simp [Set.indicator]
  split <;> simp

/-! ## The two halves -/
local notation "N" => Set.ofPred (fun q => 0 ≤ S3.z q)

lemma box_half {f} (hm : TT.mirror f = TT.bar f) (hi : Integrable (fun q => ‖box (f q)‖^2) area3) :
    (∫ q, ‖box (f q)‖^2 ∂area3) ≤ 2 * ∫ q in N, ‖box (f q)‖^2 ∂area3 := by
  let U := {q | 0 < S3.z q}
  have hc := (S3.cm_z (k := ∞)).continuous
  have n : MeasurableSet N := (isClosed_le continuous_const hc).measurableSet
  have u : MeasurableSet U := (isOpen_lt continuous_const hc).measurableSet
  have e : TT.mirror ((Nᶜ).indicator f) = TT.bar (U.indicator f) := by
    funext q
    have s : S3.mirror q ∈ Nᶜ ↔ q ∈ U := by simp [U, S3.z_mirror]
    by_cases h : q ∈ U
    · simp only [TT.mirror, Set.indicator_of_mem (s.mpr h), TT.bar, Set.indicator_of_mem h]
      exact congrFun hm q
    · simp only [TT.mirror, Set.indicator_of_notMem (s.not.mpr h), TT.bar, Set.indicator_of_notMem h]
      simp [TT.mirrorPoint]

  have h : (∫ q in Nᶜ, ‖box (f q)‖^2 ∂area3) = ∫ q in U, ‖box (f q)‖^2 ∂area3 := by
    apply Complex.ofReal_injective
    rw [box_ind f n.compl, ← sliceIP_mirror, e, ip_bar, ← box_ind f u, Complex.conj_ofReal]
  rw [← integral_add_compl n hi, h, two_mul]
  gcongr 1
  exact setIntegral_mono_set hi.integrableOn (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun q (hq : 0 < S3.z q) => hq.le)

variable [TimeAPI]
local notation "D" => 2 * Action.electricScale ^ 2

/-! ## Spectrum -/

local notation "L" => lightCoeff Sense.neg

lemma flare_neg (k) : L (flare (.neg,k)) = wing .neg (.neg,k) := rfl

lemma flare_pos (k) :
    L (flare (.pos,k)) = sreflectWave .wall (wing .neg (.pos,k)) :=
  (sreflectWave_lightCoeff _ (both_cm (both_blade _)).continuous).symm

lemma flare_pair (i j : Tone) :
    pair (L (flare i)) (L (flare j)) =
      if i = j then 2 * (elAmp i.vol : ℂ)^2 else 0 := by
  rcases i with ⟨s,k⟩; rcases j with ⟨t,l⟩
  cases s <;> cases t <;> simp only [Prod.mk.injEq, true_and]
  · rw [flare_pos, flare_pos, pair_mirror _ (pure_wing ..).finite, reflect_twice]; exact wing_same ..
  · rw [flare_pos, flare_neg, pair_mirror _ (pure_wing ..).finite, orth_wing]; simp
  · rw [flare_pos, flare_neg, orth_wing]; simp
  · exact wing_same ..

section
variable [Request] [Design] [Moment]

lemma energy_signal (x : Tune) (t : ℝ) :
    (∫ q, ‖box (signal x t q)‖ ^ 2 ∂area3) = ∑ i : Cal, ‖x i‖^2 * (2 * elAmp i.vol ^ 2) := by
  apply Complex.ofReal_injective
  have h := (signal_cm x t).continuous
  rw [box_ip, ← pair_light Sense.neg h h]
  simp only [signal, map_sum, map_smul, pair_sum_left, pair_sum_right, pair_smul_left,
    pair_smul_right, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => by
    rw [flare_pair, ite_eq_right ((tone_inj _ _).not.mpr h), mul_zero]), flare_pair, ite_eq_left rfl]
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_mul, norm_beat, mul_one]
  push_cast
  rfl

lemma amp_sq (i : Cal) :
    (i.vol : ℝ)^3 ≤ 2 * elAmp i.vol ^ 2 ∧
    2 * elAmp i.vol ^ 2 ≤ (D) * (i.vol : ℝ)^3 := by
  have v : 3 ≤ (i.vol : ℝ) := vol_min i.tone
  have d : 1 ≤ Action.electricScale := by
    unfold Action.electricScale
    nlinarith [Real.two_le_pi]
  have e : (i.vol : ℝ)^3 ≥ 2 * i.vol := by
    have : (2 : ℝ) ≤ (i.vol : ℝ)^2 := by nlinarith
    nlinarith
  rw [elAmp, mul_pow, Real.sq_sqrt (by linarith)]
  constructor
  · have := mul_le_mul_of_nonneg_right (one_le_pow₀ d (n := 2))
      (by linarith : 0 ≤ (i.vol : ℝ)^3 - i.vol)
    linarith
  · rw [← mul_assoc]
    gcongr
    linarith

lemma tune_sq (x : Tune) :
    ‖tunePow (3/2) x‖^2 = ∑ i : Cal, ‖x i‖^2 * (i.vol : ℝ)^3 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [tunePow_apply, norm_mul, Complex.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num [mul_comm]

lemma energy_bounds (x : Tune) (t : ℝ) :
    ‖tunePow (3/2) x‖^2 ≤ (∫ q, ‖box (signal x t q)‖ ^ 2 ∂area3) ∧
    (∫ q, ‖box (signal x t q)‖ ^ 2 ∂area3) ≤ (D) * ‖tunePow (3/2) x‖^2 := by
  rw [tune_sq, energy_signal, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (amp_sq i).1 (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (D)]
    exact mul_le_mul_of_nonneg_left (amp_sq i).2 (sq_nonneg _)

lemma encode_eye {x : Tune} (hx : Tune.real x) (t q) :
    encode (signal x t q) = eyeMix x (t,q) := by
  rw [eye_profiles, profiles_pair, mirror_signal hx]
  exact (conjugate_decode _).symm
end

lemma energy_eyeMix : ∃ C : ℝ, 0 < C ∧
    ∀ [Request] [Design] [Moment] (t : ℝ) (x : Tune), Tune.real x →
      let a := ‖tunePow (3 / 2) x‖ ^ 2
      let b := ∫ q in {q | 0 ≤ S3.z q}, ‖eyeMix x (t, q)‖ ^ 2 ∂area3
      a ≤ C * b ∧ b ≤ C * a := by
  obtain ⟨A,hA,ha⟩ := compare_sq encode encode_inj box
  obtain ⟨B,hB,hb⟩ := compare_sq box box_inj encode
  refine ⟨max (2*A) (B*(D)), by positivity, ?_⟩
  intro _ _ _ t x hx
  dsimp only
  simp only [← encode_eye hx]
  have c := (signal_cm x t).continuous
  have u := memLp_one_iff_integrable.mp <| memLp_area3
    (((encode.continuous_of_finiteDimensional.comp c).norm.pow 2))
  have v := memLp_one_iff_integrable.mp <| memLp_area3
    (((box.continuous_of_finiteDimensional.comp c).norm.pow 2))
  constructor
  · apply (energy_bounds x t).1.trans
    apply (box_half (mirror_signal hx t) v).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..)
      (integral_nonneg fun _ => sq_nonneg _))
    rw [mul_assoc, ← integral_const_mul A]
    exact mul_le_mul_of_nonneg_left (integral_mono v.integrableOn
      (u.const_mul A).integrableOn fun _ => ha _) (by norm_num)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (energy_bounds x t).2 hB.le)
    rw [← integral_const_mul]
    apply le_trans _ (integral_mono u (v.const_mul B) (fun _ => hb _))
    exact setIntegral_le_integral u (.of_forall fun _ => sq_nonneg _)

/-! ## Mode correspondence -/

theorem mode [Request] [Design] [Moment] : Mode where
  tau_ringKey := tau_ringKey
  finite_note := finite_note
  atTime_note := atTime_note
  tt_note := tt_note
  mirror_note := mirror_note
  inversion_note := inversion_note
  cbar_note := cbar_note
  csp_note := csp_note
  cone_note := cone_note
  opD_note := opD_note
  bound_note := bound_note
  finite_mix := finite_mix
  atTime_mix := atTime_mix
  tt_mix := tt_mix
  mirror_mix := mirror_mix
  inversion_mix := inversion_mix
  cbar_mix := cbar_mix
  cone_mix := cone_mix
  csp_mix := csp_mix
  opD_mix := opD_mix
  net_mix := net_mix
  wnorm_mix := wnorm_mix
  net_integral := net_integral
  finite_mixAt := finite_mixAt
  tt_mixAt := tt_mixAt
  mirror_mixAt := mirror_mixAt
  inversion_mixAt := inversion_mixAt
  scbar_mixAt := scbar_mixAt
  sp_mixAt := sp_mixAt
  hear_mixAt := hear_mixAt
  wnorm_mixAt := wnorm_mixAt
  bound_mixAt := bound_mixAt
  mixAt_hear := mixAt_hear
  hear_sp := hear_sp
  continuous_hear := continuous_hear
  hear_wall := hear_wall
  hear_inversion := hear_inversion
  hear_scbar := hear_scbar
  norm_hear_le := norm_hear_le
  bound_hear := bound_hear
  eyeMix_linear := eyeMix_linear
  cm_eyeMix := cm_eyeMix

theorem correspondence : ModeAPI where
  mode := mode
  finite_basis := finite_basis
  pair_basis := pair_basis
  mirror_basis := mirror_basis
  inversion_basis := inversion_basis
  scbar_basis := scbar_basis
  tt_basis := tt_basis
  sp_basis := sp_basis
  pair_oneAt := pair_oneAt
  bound_oneAt := bound_oneAt
  energy_eyeMix := energy_eyeMix

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Jac.correspondence

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
