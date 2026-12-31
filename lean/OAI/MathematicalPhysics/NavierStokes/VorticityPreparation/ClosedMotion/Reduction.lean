module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Evolution
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Stencil
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Unforced
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Schedule

/-!
# Reduction to producing a complex mosaic

Here we do both ends of the argument: taking estimates on a
complex ball back to the real slice with all desired derivatives
(`reduce`), and choosing the finite mesh of localized tiles sufficient
to reach such complex estimates via a short final drift-free evolution
(`Request.wait`).

## The complex criterion

All parameters of a preparation task are bundled in `Request`. The
goal `ComplexPreparation` only requires an estimate for values, not
derivatives. We also work with finitely many amplitude functionals,
which will give the finite rank on the real slice.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.HeatKernel OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.ClosedMotion

open SobolevSolution Wave Set Filter
open scoped ContDiff Topology FastVector FastLp FastSob

@[expose] public section

structure Request where
  B : Set R3
  Bplus : Set R3
  S : Submodule ℝ (R3 → R3)
  controls : IsControlSpace B Bplus S
  track : ∀ v : R3 → R3, ContDiff ℝ ∞ v → coordDivergence v = 0 →
    (∀ y ∉ B, v y = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ F, PotentialSynthesis.Tracks S v ε F
  K : Set R3
  U : Set R3
  compact : IsCompact K
  opened : IsOpen U
  bounded : IsCompact (closure U)
  inner : K ⊆ U
  outer : U ⊆ B
  w : Weight
  good : Good w
  a : ℝ
  b : ℝ
  pos : 0 < a
  l : ℕ
  ε : ℝ
  εpos : 0 < ε
  d : ℝ
  dpos : 0 < d
  R : ℝ

lemma good_up {w : Weight} (hw : Good w) : Good (w.up 1) :=
  ⟨hw.1.trans (Nat.le_succ _), hw.2⟩

/-- Impulse space over either field. -/
def targets (𝕜 : Type) [RCLike 𝕜] {w : Weight} (hw : Good w) (K : Set R3) :
    Submodule 𝕜 (HartleySpace (w.up 1) (V 3 𝕜)) where
  carrier := {u | ∀ x ∉ K, u x = 0}
  zero_mem' x _ := HartleySpace.zero_apply (good_up hw).1 x
  add_mem' := fun hu hv x hx => by rw [HartleySpace.add_apply
    (good_up hw).1, hu x hx, hv x hx, add_zero]
  smul_mem' := fun c _ hu x hx => by rw [HartleySpace.smul_apply (good_up hw).1, hu x hx, smul_zero]

lemma closed_targets (𝕜 : Type) [RCLike 𝕜] {w : Weight} (hw : Good w) (K : Set R3) :
    IsClosed (targets 𝕜 hw K : Set (HartleySpace (w.up 1) (V 3 𝕜))) := by
  change IsClosed {u : HartleySpace (w.up 1) (V 3 𝕜) | ∀ x ∉ K, u x = 0}
  simp only [← HartleySpace.toBoundedContinuous_apply (good_up hw).1, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      HartleySpace.toBoundedContinuous.continuous)
    continuous_const

namespace Request

variable (Q : Request)

abbrev Z := targets ℂ Q.good Q.K
abbrev Zr := targets ℝ Q.good Q.K

def embed : Q.Zr →L[ℝ] Q.Z :=
  ((HartleySpace.map (ofRealVec ℂ)).comp Q.Zr.subtypeL).codRestrict
    (Q.Z.restrictScalars ℝ) (fun p x hx => by
      change HartleySpace.map (ofRealVec ℂ) p.val x = _
      rw [HartleySpace.map_apply (good_up Q.good).1, p.property x hx, map_zero])

lemma embed_apply (p : Q.Zr) : (Q.embed p).val = HartleySpace.map (ofRealVec ℂ) p.val := rfl

lemma embed_le (p : Q.Zr) : ‖Q.embed p‖ ≤ ‖p‖ := by
  exact ((real_ext (𝕜 := ℂ)).norm_hartleySpace p.val).le

abbrev interval : Set ℝ := Icc Q.a Q.b

lemma positive {ν} (h : ν ∈ Q.interval) : 0 < ν := Q.pos.trans_le h.1

/-- Finite amplitude functionals, real on the real slice. -/
structure Amplitudes (ι : Type) where
  coeff : ι → Q.Z →L[ℂ] ℂ
  real : ∀ i p, (coeff i (Q.embed p)).im = 0

variable {Q} {ι : Type} [Fintype ι]

def Amplitudes.mix (C : Q.Amplitudes ι) (p : Q.Z) (f : ι → X) : X :=
  ∑ i, C.coeff i p • f i

/-- Real seeds with jointly compact support. -/
structure IsFamily (Q : Request) (a : ι → Wave R3) : Prop where
  compact : ∃ K, IsCompact K ∧ K ⊆ Q.U ∧ ∀ i x, x ∉ K → a i x = 0
  div : ∀ i, coordDivergence (a i) = 0

def seed (C : Q.Amplitudes ι) (a : ι → Wave R3) (s : ℝ) (p : Q.Z) : X :=
  C.mix p (fun i => s • Wave.send (ofRealVec ℂ) (a i))

def coeffR (C : Q.Amplitudes ι) (i : ι) : Q.Zr →L[ℝ] ℝ :=
  Complex.reCLM.comp (((C.coeff i).restrictScalars ℝ).comp Q.embed)

def basisMap (C : Q.Amplitudes ι) (a : ι → Wave R3) : Q.Zr →L[ℝ] Sobolev Q.l R3 :=
  ∑ i, (coeffR C i).smulRight (Wave.lift Q.l (a i))

/-- The price of this family before scaling to make the data small. -/
def price (C : Q.Amplitudes ι) (a : ι → Wave R3) : ℝ :=
  ‖basisMap C a‖

/-- Success criterion on complex values alone. -/
def Hits (Q : Request) (T δ : ℝ) (F : Motion) (f : Q.Z → X) : Prop :=
  let h := extendDrift ℂ F.velocity
  ∀ ν ∈ Q.interval, ∀ p, ‖p‖ ≤ Q.R →
    Live ν h (f p) T ∧
    ‖solLiftD Q.w ν 1 h (Wave.lift 2 (f p)) T - target Q.w p‖ ≤ δ

def Prepared (Q : Request) (T δ : ℝ) : Prop :=
  ∃ F, IsExperiment Q.S T Q.d F ∧
    ∃ (ι : Type) (_ : Fintype ι) (C : Q.Amplitudes ι) (a : ι → Wave R3) (s : ℝ),
      Q.IsFamily a ∧ 0 < s ∧ s * price C a < Q.ε ∧ Q.Hits T δ F (seed C a s)

end Request

def ComplexPreparation : Prop :=
  ∀ (Q : Request) (δ : ℝ), 0 < δ → ∀ᶠ T in 𝓝[>] (0 : ℝ), Q.Prepared T δ

end

open _root_.MeasureTheory
/-!
## Velocity ↔ vorticity

We check the vorticity formulation, including uniqueness in the
`C_t H³ ∩ C¹_t H¹` class. This file bridges between the shared
`SobolevSolution` API (projected velocity equation) and (eq:curl) of Paper I.
-/

namespace Vorticity

variable {ν T : ℝ} {h : ℝ → R3 → R3}

lemma coe_axpy {a b : Sobolev 0 R3} (ha : Continuous a) (hb : Continuous b)
    (x : R3) : (a + ν • b) x = a x + ν • b x := by
  refine congrFun (HartleySpace.coe_eq (ha.add (hb.const_smul ν))
    ((HartleySpace.toL2_ae _).symm.trans ?_)) x
  rw [map_add, map_smul]
  exact (Lp.coeFn_add ..).trans ((HartleySpace.toL2_ae a).add
    ((Lp.coeFn_smul ..).trans ((HartleySpace.toL2_ae b).const_smul ν)))

lemma pointwise (hT : 0 < T) (hh : Wind h)
    {f u} (hu : CurlSolves ν 1 h f T u)
    (hs : ContDiffOn ℝ ∞ u (Icc 0 T)) {t} (ht : t ∈ Icc 0 T)
    (hsm : ContDiff ℝ ∞ (u t)) (x : R3) :
    HasDerivWithinAt (fun s => curl (u s) x)
      (curl (fun y => cross (u t y + h t y) (curl (u t) y)) x +
        ν • coordLaplacian (curl (u t)) x) (Icc 0 T) t := by
  let v := fun s => HartleySpace.curl (.polynomial 2) (u s)
  have hv s (hs : s ∈ Icc 0 T) : (v s : R3 → R3) = curl (u s) :=
    funext (hu.equation s hs).1
  obtain ⟨b, hb, he⟩ := (hu.equation t ht).2
  simp only [one_smul] at hb
  have hb' : (b : R3 → R3) = fun y => cross (u t y + h t y) (v t y) := funext hb
  rw [← hv t ht, ← hb']

  let d := derivWithin v (Icc 0 T) t
  have hd : HasDerivWithinAt v d (Icc 0 T) t :=
    (((HartleySpace.curl _).contDiff.comp_contDiffOn hs).differentiableOn
      (by simp) t ht).hasDerivWithinAt
  have hde : HartleySpace.toWeight (.polynomial 0) d =
    HartleySpace.curl _ b + ν • HartleySpace.coordLaplacian _ (v t) :=
    (uniqueDiffOn_Icc hT t ht).eq_deriv _
      ((HartleySpace.toWeight _).hasFDerivAt.comp_hasDerivWithinAt t hd) he
  have hcv : ContDiff ℝ ∞ (v t) := by rw [hv _ ht]; exact contDiff_curl hsm (by simp)
  have hcb : ContDiff ℝ ∞ b := by rw [hb']; exact contDiff_cross (hsm.add (hh.smoothAt t)) hcv
  have h2 : 2 ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))
  have hl := funext (HartleySpace.coordLaplacian_apply (v := .polynomial 0) (by exact le_rfl)
    (hcv.of_le h2))
  have hc := funext (HartleySpace.curl_apply (v := .polynomial 0)
    (by exact Weight.polynomial_mono (by decide))
    (hcb.of_le (by simp)))
  rw [← hl, ← hc, ← coe_axpy, ← hde, HartleySpace.coe_toWeight (Weight.polynomial_mono (by decide))]
  · let A : Sobolev 2 R3 →L[ℝ] R3 :=
      (BoundedContinuousFunction.evalCLM ℝ x).comp HartleySpace.toBoundedContinuous
    have hA g : A g = g x := HartleySpace.toBoundedContinuous_apply le_rfl g x
    rw [← hA]
    exact (A.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_mem
      (fun s hs => by rw [Function.comp_apply, hA, hv s hs]) ht
  · rw [hc]; exact (contDiff_curl hcb (k := 0) (by simp)).continuous
  · rw [hl]; exact (contDiff_coordLaplacian hcv (m := 0) (by simp)).continuous

lemma reaches {f : Wave R3}
    (hν : 0 < ν) (hh : Wind h) (hf : coordDivergence f = 0)
    (hl : Live ν h f T) (hT : 0 < T) :
    Reaches ν h f T (evolve ν h f T) := by
  let u := solutionWithDrift ν 1 h (Wave.lift 3 f)
  have hk : 2 ≤ 3 := by decide
  have br w : CurlSolves ν 1 h (Wave.lift 3 f) T w ↔ _ :=
    curlSolves_iff hν (hh.drift 3) (fun t =>
      (solenoidal_iff_coordDivergence ((hh.smoothAt t).of_le (by simp))).mpr (hh.div t))
      (by rw [Wave.coe_lift]; exact
        (solenoidal_iff_coordDivergence (f.smooth.of_le (by simp))).mpr hf) hT
  have hu := (br u).mpr ((hh.lwp hν hk).solves (hl.life hν hh hk))
  have he t (ht : t ∈ Icc 0 T) := ((hl.mono ht).lift_evolve hν hh hk).symm
  have hc t ht := (congrArg HartleySpace.toFun (he t ht)).trans (coe_lift ..)
  obtain ⟨hs, hs'⟩ := hl.smooth hν hh hT
  exact ⟨_, coe_lift .., u, hu,
    hs'.congr (fun _ hz => congrFun (hc _ hz.1) _),
    fun t ht => pointwise hT hh hu ((hs 3).congr he) ht
      (by rw [hc t ht]; exact Wave.smooth _),
    congrFun (hc T ⟨hT.le, le_rfl⟩),
    fun w hw => ((hh.lwp hν hk).maximal ((br w).mp hw)).2⟩

end Vorticity
/-!
## From complex preparation to simultaneous preparation

On the larger complex ball, holomorphic dependence at the desired
regularity follows from short-time smoothing during the final rest.
Use Cauchy estimates, then pass back to the real vorticity equation.
-/

section

open Request Metric

/-! ### Reality and holomorphy of the target -/

variable {w : Weight}

lemma target_embed (Q : Request) (p : Q.Zr) :
    HartleySpace.map (reVec ℂ) (target Q.w (Q.embed p)) = target Q.w p := by
  have hl : HartleySpace.leray (Q.embed p).val = HartleySpace.map
    (ofRealVec ℂ) (HartleySpace.leray p.val) := by
    exact (real_ext.leray_map p.val).symm
  apply HartleySpace.ext
  intro x
  rw [target, target, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    HartleySpace.map_apply Q.good.1, HartleySpace.coe_toWeight
      (Q.w.le_up 1), HartleySpace.coe_toWeight (Q.w.le_up 1),
    hl, HartleySpace.map_apply (good_up Q.good).1, reVec_ofRealVec]

lemma differentiable_target (Q : Request) :
    Differentiable ℂ (fun p : Q.Z => target Q.w p.val) := by
  let T := target (𝕜 := ℂ) Q.w
  let L : HartleySpace (Q.w.up 1) C3 →L[ℂ] HartleySpace Q.w C3 := {
    toFun := T
    cont := T.continuous
    map_add' := map_add T
    map_smul' := fun z u => by
      change HartleySpace.toWeight _ (HartleySpace.leray (z • u)) = z • T u
      rw [HartleySpace.leray_smul, HartleySpace.toWeight_smul (Q.w.le_up 1)]
      rfl
  }
  exact (L.comp Q.Z.subtypeL).differentiable

lemma re_op_le : ‖HartleySpace.map (w := w) (reVec (d := 3) ℂ)‖ ≤ 1 := by
  have hv : ‖reVec (d := 3) ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
      rw [one_mul]; exact norm_reVec_le _)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x =>
    (HartleySpace.norm_map_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))

/-! ### The seed map -/

variable {Q : Request} {ι : Type} [Fintype ι]

section

variable (C : Q.Amplitudes ι) (a : ι → Wave R3) (s : ℝ)

lemma differentiable_seed :
    Differentiable ℂ (fun p => Wave.lift 2 (seed C a s p)) := by
  simp only [seed, Amplitudes.mix, map_sum, Wave.lift_smul (𝕜 := ℂ)]
  exact Differentiable.fun_sum fun i _ => (C.coeff i).differentiable.smul (differentiable_const _)

def realSeed (p : Q.Zr) : Wave R3 :=
  ∑ i, coeffR C i p • s • a i

def encoder : Q.Zr →L[ℝ] Sobolev Q.l R3 :=
  s • basisMap C a

lemma real_seed (p : Q.Zr) :
    seed C a s (Q.embed p) = Wave.send (ofRealVec ℂ) (realSeed C a s p) := by
  have he i : C.coeff i (Q.embed p) = (coeffR C i p : ℂ) :=
    Complex.ext rfl (C.real i p)
  simp [seed, Amplitudes.mix, realSeed, he]

lemma encoder_apply (p : Q.Zr) : encoder C a s p = Wave.lift Q.l (realSeed C a s p) := by
  simp [realSeed, encoder, basisMap, Finset.smul_sum, smul_comm s]

lemma encoder_coe (p : Q.Zr) :
    (encoder C a s p : R3 → R3) = realSeed C a s p := by
  rw [encoder_apply, Wave.coe_lift]

lemma real_div (ha : Q.IsFamily a) (p : Q.Zr) :
    coordDivergence (realSeed C a s p) = 0 := by
  let u i := coeffR C i p • s • a i
  have he : (realSeed C a s p : R3 → R3) = fun y => ∑ i, u i y :=
    funext (sum_apply _ u)
  funext x
  rw [he, coordDivergence_op.sum (fun i _ => (u i).diff x)]
  exact Finset.sum_eq_zero (fun i _ => by
    change coordDivergence (fun y => _ • s • a i y) x = _
    rw [coordDivergence_op.const_smul, coordDivergence_op.const_smul,
      ha.div, Pi.zero_apply, smul_zero, smul_zero])

lemma encoder_seed (hs : 0 < s) (ha : Q.IsFamily a) (hp : s * price C a < Q.ε) :
    IsSeed Q.U Q.ε (encoder C a s) := by
  obtain ⟨K, hc, hK, he⟩ := ha.compact
  have ht (p) : tsupport (encoder C a s p : R3 → R3) ⊆ K := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    exact by_contra fun hn => hx (by
      simp [encoder_coe, realSeed, fun i => he i x hn])
  have small : ‖encoder C a s‖ < Q.ε := by
    refine ((basisMap C a).opNorm_smul_le s).trans_lt ?_
    rw [Real.norm_of_nonneg hs.le]
    exact hp
  refine ⟨?_, small,
    fun p => by rw [encoder_coe]; exact Wave.smooth _,
    fun p => hc.of_isClosed_subset (isClosed_tsupport _) (ht p),
    fun p => (ht p).trans hK,
    fun p => by rw [encoder_coe]; exact real_div C a s ha p⟩
  let g i := (s • a i : Wave R3).toFun
  let F := ∑ i, (coeffR C i).toLinearMap.smulRight (g i)
  refine ⟨F, ?_, fun p x => by simp [F, g, encoder_coe, realSeed]⟩
  let W := Submodule.span ℝ (range g)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  rintro _ ⟨p, rfl⟩
  dsimp only [F]
  rw [LinearMap.sum_apply]
  exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

end

/-! ### Variation estimates -/

/-- Accuracy of a holomorphic map on a larger complex ball gives accuracy
through prescribed variations after restriction to the real slice. -/
lemma variations {E F U V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [CompleteSpace V]
    {M R δ : ℝ} {J : ℕ} (hrad : M + 2 * (J + 1 : ℝ) ≤ R)
    {L : E →L[ℝ] U} (hL : ∀ p, ‖L p‖ ≤ ‖p‖) {P : V →L[ℝ] F} (hP : ‖P‖ ≤ 1)
    {A T : U → V} (hd : DifferentiableOn ℂ A (ball 0 R)) (ht : Differentiable ℂ T)
    {t : E → F} (he : ∀ p, P (T (L p)) = t p)
    (herr : ∀ q, ‖q‖ ≤ R → ‖A q - T q‖ ≤ δ) :
    let S := P ∘ A ∘ L
    (∀ p, ‖p‖ < M + 1 → ‖L p‖ < R) ∧
    (∀ p, ‖p‖ < M + 1 → ContDiffAt ℝ ∞ S p) ∧
    ∀ p, ‖p‖ ≤ M → ∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun q => S q - t q) p‖ ≤ δ := by
  intro S
  have hb : M + 1 ≤ R := by
    refine le_trans ?_ hrad
    gcongr
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_left (by positivity))
  have hem p (hp : ‖p‖ < M + 1) : ‖L p‖ < R := (hL p).trans_lt (hp.trans_le hb)
  refine ⟨hem, fun p hp => ?_, fun p hp j hj => ?_⟩
  · have hat := (Holo.contDiffOn isOpen_ball hd).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hem p hp)))
    exact P.contDiff.contDiffAt.comp p ((hat.restrict_scalars ℝ).comp p L.contDiff.contDiffAt)
  · have : (fun p => S p - t p) = P ∘ (A - T) ∘ L :=
      funext fun _ => by simp [S, he]
    rw [this]
    have hsub : ball (L p) (2 * (j + 1 : ℝ)) ⊆ ball 0 R := by
      intro y hy
      refine (dist_triangle y (L p) 0).trans_lt ?_
      rw [dist_zero_right, add_comm]
      exact (add_lt_add_of_le_of_lt ((hL p).trans hp)
        ((mem_ball.mp hy).trans_le (by gcongr))).trans_le hrad
    have hL' : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by simpa using hL)
    have hr : 0 < 2 * (j + 1 : ℝ) := by positivity
    have hc := Holo.real_cauchy hL' hP hr ((hd.sub ht.differentiableOn).mono hsub)
      (fun y hy => herr y (mem_ball_zero_iff.mp (hsub hy)).le) j
    rwa [div_self hr.ne', one_pow, one_mul] at hc

lemma success {J : ℕ} {M T : ℝ} {F : Motion}
    (hrad : M + 2 * (J + 1 : ℝ) ≤ Q.R)
    (hT : 0 < T) (hF : IsExperiment Q.S T Q.d F)
    (C : Q.Amplitudes ι) (a : ι → Wave R3) (ha : Q.IsFamily a)
    (s : ℝ) (hit : Q.Hits T (Q.ε / 2) F (seed C a s)) :
    Success Q.a Q.b T M J Q.ε F (encoder C a s) := by
  have hh : Wind F.velocity := by
    obtain ⟨_, hc, _, he⟩ := Q.controls.support
    exact ⟨hF.smooth, ⟨_, hc, fun t => he _ (hF.allowed t)⟩,
      fun t => Q.controls.divg_zero _ (hF.allowed t)⟩
  let h := extendDrift ℂ F.velocity
  have hh' : Wind h := hh.extend ℂ
  have hb := half_pos hT
  have he := add_halves T
  have hz : EqOn (fun t => h (T / 2 + t)) 0 (Icc 0 (T / 2)) := by
    intro t ht; funext x
    simp [h, extendDrift, hF.stopped _ (le_add_of_nonneg_right ht.1)]
  intro ν hν
  have hpos := Q.positive hν
  let A := fun p => solLiftD Q.w ν 1 h (lift 2 (seed C a s p)) T
  have l := hh'.lwp hpos le_rfl
  have g := good_polynomial le_rfl
  let A₀ : Q.Zr → HartleySpace Q.w R3 := HartleySpace.map (reVec ℂ) ∘ A ∘ Q.embed
  have hd : DifferentiableOn ℂ A (ball 0 Q.R) := by
    intro p hp
    have hl := (hit ν hν p (mem_ball_zero_iff.mp hp).le).1
    exact ((l.holo_solLiftD g Q.good hl.2 hb.le hb he hz).comp p
      (differentiable_seed C a s p)).differentiableWithinAt
  obtain ⟨hemb, hv⟩ := variations hrad Q.embed_le re_op_le hd (differentiable_target Q)
    (target_embed Q) (fun q hq => (hit ν hν q hq).2)
  refine ⟨A₀, fun p hp => ?_, hv⟩
  have hl : Live ν h (seed C a s (Q.embed p)) T :=
    (hit ν hν _ (hemb p hp).le).1
  have het := l.coe_solLiftD g Q.good hl.2 hb.le hb he hz
  rw [← hl.lift_evolve hpos hh' le_rfl, coe_lift] at het
  change (A (Q.embed p) : R3 → C3) = _ at het
  rw [real_seed] at hl het
  obtain ⟨hlr, hreal⟩ := hl.real hpos hh
  have he' : (A₀ p : R3 → R3) = evolve ν F.velocity (realSeed C a s p) T := by
    funext x
    unfold A₀
    rw [Function.comp_apply, Function.comp_apply, HartleySpace.map_apply Q.good.1, het,
      hreal, send_apply, reVec_ofRealVec]
  rw [encoder_coe, he']
  exact Vorticity.reaches hpos hh (real_div _ _ _ ha p) hlr hT

public theorem reduce (H : ComplexPreparation) :
    SimultaneousPreparation := by
  intro x r R hr hR
  obtain ⟨S, hS, track⟩ := PotentialSynthesis.tracking x r R hr hR
  refine ⟨S, hS, ?_⟩
  intro K U hK hU hKU hUB w hw hσ
  have hg : Good w := ⟨(by decide : 2 ≤ 3).trans hw, hσ⟩
  refine ⟨targets ℝ hg K, fun _ => Iff.rfl, closed_targets ℝ hg K, ?_⟩
  intro l J M a b ε d _ ha _ hε hd
  have hb : IsCompact (closure U) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
      (hUB.trans ball_subset_closedBall)
  let Q : Request :=
    ⟨_, _, S, hS, track, K, U, hK, hU, hb, hKU,
      subset_closure.trans hUB, w, hg, a, b, ha, l, ε, hε, d, hd,
      M + 2 * (J + 1 : ℝ)⟩
  filter_upwards [self_mem_nhdsWithin, H Q _ (half_pos Q.εpos)] with T hT hp
  obtain ⟨F, hF, ι, inst, C, v, s, hv, hs, hp, hit⟩ := hp
  exact ⟨F, hF, encoder C v s, encoder_seed C v s hs hv hp,
    success (M := M) (J := J) (by exact le_rfl) hT hF C v hv s hit⟩

end

/-!
## Choosing a mesh for the final wait

We may prescribe the final time, once short enough, and only then
choose the mesh. If we can produce, at *some* time before the final
half, a sufficiently good approximation in L² ∩ L⁸ of the projected
mesh impulse, the final drift-free evolution gives the desired
approximation in the target Gevrey or Sobolev space.

As in Paper I ("Passing to the limit after a short evolution"), this
uses stability at positive times given a weak comparison of inputs; here we take
the comparison after a fixed heat time, as in the shared smoothing theory.
-/

@[expose] public section

open scoped RealInnerProductSpace

/-! ### Lipschitz tests from heat flow -/

lemma heat_inner {t} (ht : 0 ≤ t) (f g : Sobolev 0 C3) :
    ⟪f, HartleySpace.heat t g⟫ = ⟪HartleySpace.heat t f, g⟫ := by
  rw [f.hasHart.inner (g.hasHart.heat ht), (f.hasHart.heat ht).inner g.hasHart]
  simp only [real_inner_smul_left, real_inner_smul_right]

lemma lip_heat {t} (ht : 0 < t) :
    ∃ L, ∀ f : Sobolev 0 C3, ‖f‖ ≤ 1 → LipschitzWith L (HartleySpace.heat t f) := by
  let H : Sobolev 0 C3 →L[ℝ] Sobolev 3 C3 := HartleySpace.heatTo _ t
  obtain ⟨L, hL⟩ := lip_bound (E := C3) _ (norm_nonneg H)
  refine ⟨L, fun f hf => ?_⟩
  have hw := Weight.polynomial_mono (Nat.zero_le 3)
  have he : HartleySpace.toWeight (.polynomial 0) (H f) = HartleySpace.heat t f := by
    exact ((f.hasHart.heatTo ht.le (by simp [ht.ne'])).toWeight hw).eq
      (f.hasHart.heat ht.le) (by simp)
  rw [← he, HartleySpace.coe_toWeight hw]
  exact hL _ (H.unit_le_opNorm _ hf)

namespace Request

/-! ### Amplitudes on the mesh and their mosaics -/

variable (Q : Request)

def Inside (m : Mesh Q.K) : Prop :=
  ∀ i, m.zone i ⊆ Q.U

lemma order : 2 ≤ (Q.w.up 1).order := (good_up Q.good).1

lemma sup (p : Q.Z) (x) :
    ‖p.val x‖ ≤ supFactor (Q.w.up 1) C3 * ‖p‖ :=
  sup_bound Q.order _ _

lemma support (p : Q.Z) : Function.support p.val ⊆ Q.K :=
  fun x hx => by_contra fun hn => hx (p.property x hn)

lemma integrable (p : Q.Z) : Integrable p.val :=
  (HartleySpace.continuous Q.order _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact Q.compact (Q.support p))

def meshCoord (m : Mesh Q.K) (i : m.Index) : Q.Z →ₗ[ℂ] ℂ where
  toFun p := m.coeff p.val i
  map_add' p q := by
    unfold Mesh.coeff
    change (_ • (∫ x in _, (p.val + q.val) x)) _ = _
    simp only [HartleySpace.add_apply Q.order,
      integral_add (Q.integrable p).integrableOn (Q.integrable q).integrableOn, smul_add]
    rfl
  map_smul' z p := by
    unfold Mesh.coeff
    change (_ • (∫ x in _, (z • p.val) x)) _ = _
    simp only [HartleySpace.smul_apply Q.order, integral_smul]
    rw [smul_comm _ z]
    rfl

def meshAmplitudes (m : Mesh Q.K) : Q.Amplitudes m.Index where
  coeff i := (Q.meshCoord m i).mkContinuous
    (supFactor (Q.w.up 1) C3 * Mesh.factor)
    (fun p => (m.coeff_le_uniform (Q.sup p) i).trans_eq (mul_right_comm ..))
  real i p := by
    change (m.coeff (Q.embed p).val i).im = 0
    let g := (Q.embed p).val
    have he x : imVec ℂ (g x) = 0 := by
      unfold g
      rw [embed_apply, HartleySpace.map_apply Q.order, imVec_ofRealVec]
    unfold Mesh.coeff
    change imVec ℂ ((m.δ ^ 3)⁻¹ • ∫ x in m.cell i.1, g x) i.2 = _
    rw [map_smul, ← ContinuousLinearMap.integral_comp_comm _
      (Q.integrable (Q.embed p)).integrableOn]
    dsimp only [g] at he
    simp [he]

lemma meshAmplitudes_coeff (m : Mesh Q.K) (i) (p) :
    (Q.meshAmplitudes m).coeff i p = m.coeff p.val i := rfl

def IsTexture (s : Mesh.Shape) (m : Mesh Q.K) (f : m.Index → X) : Prop :=
  ∀ i x, f i x = s.ψ i.2 (m.coord i x) • unitVec i.2

/-- Spatial mosaic of the profiles `f` with coefficients from impulse `p`.
Typically the profiles are supported in individual slots, but also used
after linear operations, such as projection, that destroy this property. -/
def mosaic (m : Mesh Q.K) (f : m.Index → X) (p : Q.Z) : X :=
  (Q.meshAmplitudes m).mix p f

variable {s : Mesh.Shape} {m : Mesh Q.K} {f : m.Index → X}

lemma mosaic_coe (hf : Q.IsTexture s m f) (p : Q.Z) :
    (Q.mosaic m f p : R3 → C3) = m.fill s p.val := by
  funext x
  simp only [mosaic, Amplitudes.mix, Wave.sum_apply, Wave.smul_apply,
    meshAmplitudes_coeff, hf _ _, Mesh.fill, Mesh.tile]

def ceil : ℝ := supFactor (Q.w.up 1) C3 * Q.R

lemma sup_le (p : Q.Z) (hp : ‖p‖ ≤ Q.R) (x) : ‖p.val x‖ ≤ Q.ceil :=
  (Q.sup p x).trans (mul_le_mul_of_nonneg_left hp (supFactor_nonneg ..))

lemma mosaic_bound (s : Mesh.Shape) :
    ∃ B, ∀ m, Q.Inside m → ∀ f, Q.IsTexture s m f →
      ∀ p, ‖p‖ ≤ Q.R → ‖Wave.P (Q.mosaic m f p)‖ ≤ B := by
  obtain ⟨C, _, hc⟩ := Wave.compact_bound (E := C3) Q.bounded
  obtain ⟨D, hD, hd⟩ := Wave.P_bound
  refine ⟨D * (C * (Q.ceil * Mesh.factor * s.size)), fun m hm f hf p hp => ?_⟩
  refine (hd _).trans (mul_le_mul_of_nonneg_left (hc _ ?_ _ ?_) hD.le)
  · rw [mosaic_coe Q hf]
    exact (m.fill_supp _ _).trans ((iUnion_subset hm).trans subset_closure)
  · rw [mosaic_coe Q hf]
    exact m.fill_bound s (Q.sup_le p hp)

abbrev down {w : Weight} : HartleySpace w C3 →L[ℝ] Sobolev 0 C3 := HartleySpace.toWeight _

private lemma dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {c : ℝ} (h : ∀ g, ‖g‖ ≤ 1 → ‖⟪g, v⟫‖ ≤ c) : ‖v‖ ≤ c := by
  by_cases hv : v = 0
  · simpa [hv] using h 0 (by simp)
  have hp := norm_pos_iff.mpr hv
  have := h (‖v‖⁻¹ • v) (by simp [norm_smul, hp.ne'])
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
    inv_mul_cancel_left₀ hp.ne', Real.norm_of_nonneg hp.le] at this
  exact this

lemma mesh_heat (s : Mesh.Shape) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, Q.Inside m ∧ ∀ f, Q.IsTexture s m f →
      ∀ p : Q.Z, ‖p‖ ≤ Q.R →
        ‖HartleySpace.heat t (Wave.lift 0 (Q.mosaic m f p) - down p.val)‖ ≤ ε := by
  obtain ⟨L, hL⟩ := lip_heat ht
  let A := Q.ceil * Mesh.factor * s.size + Q.ceil
  let B := volume.real (closure Q.U)
  have hc : Continuous (fun r : ℝ => (L : ℝ) * (10 * r) * A * B) := by fun_prop
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt (x := 0) (ge_mem_nhds (by simpa using hε)))
  obtain ⟨m, hδ, hm⟩ := Mesh.exists_inside Q.compact Q.opened Q.inner hr
  refine ⟨m, hm, fun f hf p hp => dual (fun g hg => ?_)⟩
  rw [heat_inner ht.le, inner_sub_right,
    HartleySpace.inner_eq_integral, HartleySpace.inner_eq_integral,
    Wave.coe_lift, mosaic_coe Q hf, down, HartleySpace.coe_toWeight
      (Weight.polynomial_le (Nat.zero_le _))]
  refine (m.fill_test s (fun i => (hm i).trans subset_closure)
    (Q.inner.trans subset_closure) Q.bounded.measure_lt_top (hL _ hg)
    (HartleySpace.continuous Q.order _) (Q.sup_le p hp) (Q.support p)).trans ?_
  have : m.δ ∈ Metric.closedBall (0 : ℝ) r := by
    simpa [Metric.mem_closedBall, abs_of_pos m.pos] using hδ
  exact hr' this

/-! ### Comparing to the target -/

def base (p : Q.Z) : Sobolev 2 C3 :=
  HartleySpace.toWeight _ (target Q.w p.val)

lemma base_down (p : Q.Z) : down (Q.base p) = HartleySpace.leray (down p.val) := by
  have h02 := Weight.polynomial_mono (Nat.zero_le 2)
  have h2 := Weight.polynomial_le Q.good.1
  unfold base target down
  rw [ContinuousLinearMap.comp_apply,
    HartleySpace.toWeight_toWeight h02 h2,
    HartleySpace.toWeight_toWeight (h02.trans h2) (Q.w.le_up 1),
    HartleySpace.leray_toWeight (Weight.polynomial_le (Nat.zero_le _))]

lemma target_bound (p : Q.Z) : ‖target Q.w p.val‖ ≤ ‖p‖ :=
  (HartleySpace.norm_toWeight_le (Q.w.le_up 1) _).trans (HartleySpace.norm_leray_le _)

lemma base_bound : ∃ B, ∀ p, ‖p‖ ≤ Q.R → maxL2L8Norm (Q.base p) ≤ B := by
  obtain ⟨C, hc, h⟩ := x8_order_two (E := C3)
  exact ⟨_, fun p hp => (h _).trans (mul_le_mul_of_nonneg_left
    ((HartleySpace.norm_toWeight_le (Weight.polynomial_le Q.good.1) _).trans
      ((Q.target_bound p).trans hp)) hc)⟩

lemma target_free (p : Q.Z) {ν t} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    ‖free ν (target Q.w p.val) t - target Q.w p.val‖ ≤ Real.sqrt (ν * t) * ‖p‖ := by
  exact (Wave.heat_initial Q.w (mul_nonneg hν ht) _).trans
    (mul_le_mul_of_nonneg_left (HartleySpace.norm_leray_le _) (Real.sqrt_nonneg _))

lemma base_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ν ∈ Q.interval, ∀ p : Q.Z, ‖p‖ ≤ Q.R →
      ‖solLift Q.w ν 1 (Q.base p) t - target Q.w p.val‖ ≤ ε := by
  obtain ⟨r, hr, C, hc, h⟩ := short_bound ℂ Q.w Q.good.1 Q.pos
  have ev₁ : ∀ᶠ t in 𝓝 (0 : ℝ), Real.sqrt t * Q.R ≤ r :=
    (Real.continuous_sqrt.mul continuous_const).continuousAt.eventually
      (ge_mem_nhds (by simpa using hr))
  have ev₂ : ∀ᶠ t in 𝓝 (0 : ℝ), C * Real.sqrt t * Q.R ^ 2 + Real.sqrt (Q.b * t) * Q.R ≤ ε := by
    have hc' : Continuous (fun t => C * Real.sqrt t * Q.R ^ 2 + Real.sqrt (Q.b * t) * Q.R) := by
      fun_prop
    exact hc'.continuousAt.eventually (ge_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ev₁, mem_nhdsWithin_of_mem_nhds ev₂] with t ht h₁ h₂ ν hν p hp
  have ht' := (show 0 < t from ht).le
  let v := target Q.w p.val
  have hv : ‖v‖ ≤ Q.R := (Q.target_bound p).trans hp
  have hs := h hν.1 (c := 1) v ht'
  rw [abs_one, mul_one, mul_one] at hs
  obtain ⟨hl, _, hn⟩ := hs ((mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans h₁)
  have co := compatible (good_polynomial le_rfl) Q.good (Q.positive hν) 1 (f := Q.base p)
    (g := v) (congrFun (HartleySpace.coe_toWeight (Weight.polynomial_le Q.good.1) v))
  rw [(co.2 t ht' (by rwa [co.1])).1]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (free ν v t) v).trans
    ((add_le_add (hn.trans ?_) ((Q.target_free p (Q.positive hν).le ht').trans ?_)).trans h₂)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _)
      (mul_nonneg hc.le (Real.sqrt_nonneg _))
  · exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hν.2 ht')) hp
      (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Weak comparison (L² distance after a little free heat) with the target,
given a strong comparison with an intermediate field (projected mosaic)
and heat cancellation between this mosaic and target. Both mosaic and
target compared *before* projection. -/
lemma weak_test (p : Q.Z) {t} (ht : 0 ≤ t)
    (w z : X) :
    ‖HartleySpace.heat t (down (Wave.lift 2 z - Q.base p))‖ ≤
      ‖z - Wave.P w‖ + ‖HartleySpace.heat t (Wave.lift 0 w - down p.val)‖ := by
  let e := Wave.lift 0 w - down p.val
  have h02 := Weight.polynomial_mono (Nat.zero_le 2)
  have dec : down (Wave.lift 2 z - Q.base p) = Wave.lift 0 (z - Wave.P w) + HartleySpace.leray e := by
    rw [map_sub, Q.base_down, down, Wave.lower (Nat.zero_le 2)]
    unfold e
    rw [map_sub, Wave.lift_P, map_sub, sub_add_sub_cancel]
  rw [dec, map_add, HartleySpace.heat, ← HartleySpace.leray_heatTo ht (fun _ => le_rfl)]
  refine (norm_add_le ..).trans (add_le_add ((HartleySpace.norm_heat_le ht _).trans ?_)
    (HartleySpace.norm_leray_le _))
  rw [← Wave.lower (Nat.zero_le 2), ← HartleySpace.toL2_norm,
    HartleySpace.toL2_toWeight h02, Wave.norm_eq]
  exact le_max_left ..

/-- Mesh sufficient to reach final accuracy `δ` by waiting on any datum
within `κ` of the projected mosaic in L² ∩ L⁸. -/
def Ready (s : Mesh.Shape) (T δ : ℝ) (m : Mesh Q.K) (κ : ℝ) : Prop :=
  ∀ f, Q.IsTexture s m f →
    ∀ t ∈ Icc (T / 2) T, ∀ ν ∈ Q.interval, ∀ p : Q.Z, ‖p‖ ≤ Q.R →
    ∀ z : X, ‖z - Wave.P (Q.mosaic m f p)‖ ≤ κ →
      Live ν 0 z t ∧
        ‖solLift Q.w ν 1 (Wave.lift 2 z) t - target Q.w p.val‖ ≤ δ

theorem wait
    (s : Mesh.Shape) {δ} (hδ : 0 < δ) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∃ m, Q.Inside m ∧ ∃ κ > 0, Q.Ready s T δ m κ := by
  obtain ⟨B₁, h₁⟩ := Q.mosaic_bound s
  obtain ⟨B₂, h₂⟩ := Q.base_bound
  let B := max (1 + B₁) B₂
  have g := good_polynomial le_rfl
  obtain ⟨_, _, smooth⟩ := smooth_short Q.pos 1 B
  obtain ⟨t₁, ht₁, hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Q.base_near (half_pos hδ))
  filter_upwards [Ioc_mem_nhdsGT smooth.pos, Ioc_mem_nhdsGT (show 0 < t₁ from ht₁)]
    with T hT hT'
  obtain ⟨τ, hτ, r, hr, hs⟩ := smooth.stable ℂ g Q.good (half_pos hT.1) (half_pos hδ)
  obtain ⟨m, hm, hm'⟩ := Q.mesh_heat s hτ (half_pos hr)
  refine ⟨m, hm, min 1 (r / 2), lt_min one_pos (half_pos hr), ?_⟩
  intro f hf t ht ν hν p hp z hz
  have hn := hν.1
  have hc : |(1 : ℝ)| ≤ 1 := abs_one.le
  have htp := (half_pos hT.1).trans_le ht.1
  have hb : maxL2L8Norm (lift 2 z) ≤ B := by
    rw [← Wave.norm_eq]
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (hz.trans (min_le_left ..)) (h₁ m hm f hf p hp)).trans (le_max_left ..))
  have hw := (Q.weak_test p hτ.le (Q.mosaic m f p) z).trans
    ((add_le_add (hz.trans (min_le_right ..)) (hm' f hf p hp)).trans_eq (add_halves _))
  have ht₀' := ht.2.trans hT.2
  refine ⟨⟨htp.le, lt_of_le_of_lt (EReal.coe_le_coe ht₀')
    (smooth.lifespan_gt g hn hc hb)⟩, ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add
    (hs hn hc hb ((h₂ p hp).trans (le_max_right ..)) hw t ⟨ht.1, ht₀'⟩)
    (hnear ⟨htp, ht.2.trans hT'.2⟩ ν hν p hp)).trans_eq (add_halves _))

lemma Ready.finish {Q : Request} {m : Mesh Q.K} {s T δ κ}
    (hr : Q.Ready s T δ m κ)
    {f} (hf : Q.IsTexture s m f)
    {ν} (hν : ν ∈ Q.interval) {p : Q.Z} (hp : ‖p‖ ≤ Q.R)
    {h} (hh : Wind h) {r} (ht : r ≤ T / 2) {g : X}
    (hl : Live ν h g r)
    (hz : EqOn (fun t => h (r + t)) 0 (Icc 0 (T - r)))
    (hclose : ‖evolve ν h g r - Wave.P (Q.mosaic m f p)‖ ≤ κ) :
    Live ν h g T ∧ ‖solLiftD Q.w ν 1 h (Wave.lift 2 g) T - target Q.w p.val‖ ≤ δ := by
  have ht' : T - r ∈ Icc (T / 2) T :=
    ⟨le_sub_comm.mpr (by rwa [sub_half]), sub_le_self _ hl.1⟩
  obtain ⟨hl', he⟩ := hr f hf _ ht' ν hν p hp _ hclose
  have hn := Q.positive hν
  have hT := (hl.follow hn hh Wind.zero hl' hz).1
  have heq : r + (T - r) = T := add_sub_cancel ..
  rw [heq] at hT
  refine ⟨hT, ?_⟩
  rw [((hh.lwp hn le_rfl).solLiftD_restart hT.2 hl.1 hl'.1 heq hz Q.w).2,
    ← hl.lift_evolve hn hh le_rfl]
  exact he

end Request
end

end VorticityPreparation.ClosedMotion

end

end OAI.MathematicalPhysics.NavierStokes
