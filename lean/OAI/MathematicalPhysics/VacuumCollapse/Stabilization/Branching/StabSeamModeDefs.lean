module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.TapeImage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# Echo word drives

`score` moves a word to every page origin. Its drive motivates `Voice`:
decompose into twisted monomials with controlled absolute rates, allowing
the twisting factor and the matrix coefficient to be complex.
A finite choir of such voices can also be used in its own right; then
`symbol` always refers to the *zeroth* page and is independent of twist.

At the end we generate tape pulses and compute voice tags for them
(`Generic.Pulse.exists_good`).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

section
namespace Stab
open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Weyl

local notation "Word" => WOp (Fin 2) (Fin 2)

variable {θ : Turf}

namespace Take

variable (τ : Take θ)

/-- Drive by a sequence of word instructions (page-wise). -/
def wordDrive : (ℤ → Word) →ₗ[ℝ] Drive :=
  Drive.signal.comp (LinearMap.pi fun n =>
    ((WOp.turnₗ θ.L).flip τ.tape).comp (LinearMap.proj n))

lemma wordDrive_apply (w : ℤ → Word) :
    τ.wordDrive w = Drive.signal (fun n => (w n).turn θ.L τ.tape) := rfl

def score : Word →ₗ[ℝ] (ℤ → Word) :=
  LinearMap.pi fun n => τ.rates.move (n * τ.P)

lemma score_apply (w : Word) (n : ℤ) : τ.score w n = τ.rates.move (n * τ.P) w := rfl

/-- Metric response to an echo word. -/
def mode [Tracks] : Word →ₗ[ℝ] Bichar.Met :=
  τ.dI ∘ₗ Body.u ∘ₗ Song.body ∘ₗ τ.response ∘ₗ τ.wordDrive ∘ₗ τ.score

lemma mode_apply [Tracks] (w : Word) :
    τ.mode w = τ.dI (τ.response (τ.wordDrive (τ.score w))).u := rfl

end Take

structure Voice where
  z : ℂ
  ν : ℝ
  m : Mono
  A : Cx (Mat 2 2)

namespace Voice

variable (v : Voice)

structure OK (τ : Take θ) (r : ℕ) : Prop where
  rate : ‖v.z‖ = Real.exp (v.ν * τ.rates.κ * τ.P)
  lower : -(θ.α ^ 9) ≤ v.ν
  upper : v.ν ≤ θ.B / 1000
  depth : 1000 * v.m.depth < θ.B
  nonneg : 0 ≤ v.m.order
  order : v.m.order ≤ r

def word : Cx Word :=
  Cx.map (WOp.singleₗ v.m) v.A

lemma word_apply (w : ℂ) : v.word w = WOp.single v.m (v.A w) := rfl

def tag (θ : Turf) (p : Page) : Cx Page :=
  Cx.map ((WOp.turnₗ θ.L).flip p) v.word

lemma tag_apply (θ : Turf) (p : Page) (w : ℂ) :
    v.tag θ p w = (v.word w).turn θ.L p := rfl

def drive (τ : Take θ) : Cx Drive :=
  Drive.wind v.z (v.tag θ τ.tape)

def song [Tracks] (τ : Take θ) : Cx (Song θ) :=
  Cx.map τ.response (v.drive τ)

lemma song_apply [Tracks] (τ : Take θ) (w : ℂ) :
    v.song τ w = τ.response (v.drive τ w) := rfl

/-- Real symbol in complex probe `w`. -/
def symbol (r : ℕ) (x ξ : V 3) (w : ℂ) : Mat 2 2 :=
  if v.m.order = r then v.m.symbol x ξ • v.A w else 0

end Voice

structure Choir where
  r : ℕ
  n : ℕ
  voice : Fin n → Voice

namespace Choir

variable (c : Choir)

def OK (τ : Take θ) : Prop := ∀ i, (c.voice i).OK τ c.r

def song [Tracks] (τ : Take θ) : Song θ := ∑ i, (c.voice i).song τ 1

def symbol (x ξ : V 3) : Mat 2 2 := ∑ i, (c.voice i).symbol c.r x ξ 1

def metric [Tracks] (τ : Take θ) : Bichar.Met := τ.dI (c.song τ).u

def empty : Choir := ⟨0, 0, Fin.elim0⟩

lemma ok_empty (τ : Take θ) : empty.OK τ := fun i => Fin.elim0 i

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma song_empty [Tracks] (τ : Take θ) : empty.song τ = 0 := by simp [song, empty]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma symbol_empty (x ξ : V 3) : empty.symbol x ξ = 0 := by simp [symbol, empty]

@[simp] lemma metric_empty [Tracks] (τ : Take θ) : empty.metric τ = 0 := by simp [metric]

end Choir

end Stab
end

/-!
# Longitudinally oscillating tape pulses

Cd3, Cf. We use exact moments by oscillating already at the level of
the high primitive. Thus the word acts by true differentiation on a
compact profile. Demodulated amplitudes can be taken smooth functions
of reciprocal frequency, with exact support.
-/

namespace Generic.Pulse
open SmoothBranching.Extensions
open SmoothBranching

open Branching.Stab SmoothBranching.Stab SmoothBranching.Weyl _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "E" => V 3
local notation "A" => (Fin 2 → ℂ)

structure Envelope (S : Set E) (b : ℝ → E → A) : Prop where
  cd : ContDiff ℝ ∞ (Function.uncurry b)
  off : ∀ y x, x ∉ S → b y x = 0

def exp (ψ : E → ℝ) (k : ℝ) (x : E) : ℂ := Complex.exp (Complex.I * k * ψ x)

structure Good (θ : Turf) (ψ : E → ℝ) (a : E → A) (q : ℝ → Cx Page) : Prop where
  off (k z x) : x ∉ tsupport a → q k z x = 0
  bound (n : ℕ) (z : ℂ) : ∃ C : ℝ, ∀ k : ℝ, 1 ≤ k → size n (q k z) ≤ C * k ^ n
  wave : ∃ b, Envelope (tsupport a) b ∧ b 0 = a ∧
    ∀ k, 0 < k → ∀ (z : ℂ) x i, Dv θ.L (Page.long θ (q k z)) x i =
      (z * exp ψ k x * b k⁻¹ x i).re
  tag (v : Voice) (r : ℕ) (w : ℂ) :
    v.m.depth ≤ θ.μ → 0 ≤ v.m.order → v.m.order ≤ r →
    ∃ b, Envelope (tsupport a) b ∧
      (∀ x i, b 0 x i = Complex.I ^ r *
        (∑ j, v.symbol r x (grad ψ x) w i j * a x j)) ∧
      ∀ k, 0 < k → ∀ (z : ℂ) x i, Dv θ.L (v.tag θ (Page.long θ (q k z)) w) x i =
        k ^ r * (z * exp ψ k x * b k⁻¹ x i).re

/-! ## Construction

`Format`: the desired demodulated form, also allowing positive integer
powers or power zero out front. A spatial partial derivative raises the
power by one (`raise` iterates). This also bounds the ordinary iterated
Fréchet derivatives by compactness.
-/

section

variable {ψ : E → ℝ} {S : Set E} {b : ℝ → E → A}

lemma Envelope.entry (h : Envelope S b) (j : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × E => b p.1 p.2 j) := contDiff_pi.mp h.cd j

lemma envelope (hs : IsClosed S)
    (hc : ∀ j p, p.2 ∈ S → ContDiffAt ℝ ∞ (fun p : ℝ × E => b p.1 p.2 j) p)
    (ho : ∀ y x, x ∉ S → b y x = 0) : Envelope S b := by
  refine ⟨contDiff_pi.mpr fun j => contDiff_iff_contDiffAt.mpr fun p => ?_, ho⟩
  by_cases hp : p.2 ∈ S
  · exact hc _ _ hp
  · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    exact (continuous_snd.continuousAt.eventually
      (hs.isOpen_compl.eventually_mem hp)).mono fun _ h => congrFun (ho _ _ h) j

def bump (ψ : E → ℝ) (b : ℝ → E → A) (i : Fin 3) (y : ℝ) (x : E) (j : Fin 2) : ℂ :=
  Complex.I * pd i ψ x * b y x j + y * pd i (fun x => b y x j) x

lemma Envelope.bump' (hs : IsClosed S) (hψ : ∀ x ∈ S, ContDiffAt ℝ ∞ ψ x)
    (h : Envelope S b) (i : Fin 3) : Envelope S (bump ψ b i) := by
  refine envelope hs ?_ ?_
  · intro j p hp
    have hu := (h.entry j).comp (contDiff_fst.fst.prodMk contDiff_snd)
      (𝕜 := ℝ) («E» := (ℝ × E) × E)
    have hd := (ContDiff.fderiv (n := ∞) (f := fun p : ℝ × E => fun x => b p.1 x j)
      hu contDiff_snd (by simp)).clm_apply (contDiff_const (c := Pi.single i 1))
    have ht := ((hψ _ hp).pd (m := ∞) i (by simp)).comp p contDiffAt_snd
    exact ((contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ht)).mul
      (h.entry j).contDiffAt).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul hd.contDiffAt)
  · intro y x hx
    ext j : 1
    have he : (fun x => b y x j) =ᶠ[𝓝 x] fun _ => 0 :=
      (hs.isOpen_compl.eventually_mem hx).mono fun _ hx => congrFun (h.off _ _ hx) _
    simp [bump, h.off _ _ hx, pd, he.fderiv_eq]

def Format (ψ : E → ℝ) (b : ℝ → E → A) (n : ℕ) (k : ℝ) (z : ℂ) (f : Page) : Prop :=
  ∀ x j, f x j = k ^ n * (z * exp ψ k x * b k⁻¹ x j).re

lemma Format.bump' (hs : IsClosed S) (hψ : ∀ x ∈ S, ContDiffAt ℝ ∞ ψ x)
    (h : Envelope S b) {n : ℕ} {k : ℝ} (hk : 0 < k) {z : ℂ} {f : Page}
    (hf : Format ψ b n k z f) (i : Fin 3) : Format ψ (bump ψ b i) (n+1) k z (D1 i f) := by
  intro x j
  rw [D1_apply, show (fderiv ℝ f x) (Pi.single i 1) j =
    (fderiv ℝ (fun x => f x j) x) (Pi.single i 1) by rw [fderiv_apply f.differentiableAt]; rfl,
    funext fun x => hf x j]
  by_cases hx : x ∈ S
  · have ht := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hψ _ hx).differentiableAt (by simp)).hasFDerivAt)
    have hb := (((h.entry j).comp (contDiff_const (c := k⁻¹) |>.prodMk contDiff_id)).contDiffAt
      (x := x)).differentiableAt (by simp)
    change DifferentiableAt ℝ (fun x => b k⁻¹ x j) x at hb
    have he := ((ht.const_mul (Complex.I * (k : ℂ))).cexp.const_mul z).mul hb.hasFDerivAt
    have hd := ((Complex.reCLM.hasFDerivAt.comp _ he).const_mul (k ^ n))
    refine (DFunLike.congr_fun hd.fderiv _).trans ?_
    change k ^ n * (z * exp ψ k x * pd i (fun x => b k⁻¹ x j) x +
      b k⁻¹ x j * (z * (exp ψ k x * (Complex.I * ↑k * ↑(pd i ψ x))))).re = _
    rw [pow_succ, mul_assoc (k ^ n), show ∀ t : ℂ, k * t.re = ((k : ℂ) * t).re from fun _ => by simp]
    refine congrArg (fun t : ℂ => k ^ n * t.re) ?_
    rw [bump, Complex.ofReal_inv]
    linear_combination -(z * exp ψ k x * pd i (fun x => b k⁻¹ x j) x) *
      mul_inv_cancel₀ (show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne')
  · have he : (fun x => k ^ n * (z * exp ψ k x * b k⁻¹ x j).re) =ᶠ[𝓝 x] fun _ => 0 :=
      (hs.isOpen_compl.eventually_mem hx).mono fun _ hx => by simp [h.off _ _ hx]
    rw [he.fderiv_eq]
    simp [(h.bump' hs hψ i).off _ _ hx]

lemma raise (hs : IsClosed S) (hψ : ∀ x ∈ S, ContDiffAt ℝ ∞ ψ x)
    (h : Envelope S b) (u : Multi) :
    ∃ d, Envelope S d ∧
      (∀ x j, d 0 x j = Complex.I ^ u.size * u.eval (grad ψ x) * b 0 x j) ∧
      ∀ {k z f}, 0 < k → Format ψ b 0 k z f → Format ψ d u.size k z (Dp u f) := by
  induction u using Multi.induction with
  | zero => exact ⟨b, h, by simp, by simp⟩
  | step u i ih =>
    obtain ⟨d, hd, d0, dh⟩ := ih
    refine ⟨_, hd.bump' hs hψ i, fun x j => ?_, fun {k z f} hk hf => ?_⟩
    · simp [bump, d0, grad, pow_succ]
      ring
    · rw [add_comm, Dp_add, Dp_unit]
      simpa [Nat.add_comm] using (dh hk hf).bump' hs hψ hd hk i

lemma successor (f : Page) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ n (D1 i f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hi : ∀ i, (iteratedFDeriv ℝ n (fderiv ℝ f) x) v (Pi.single i 1) =
      iteratedFDeriv ℝ n (D1 i f) x v := by
    intro i
    let L : (E →L[ℝ] V 2) →L[ℝ] V 2 :=
      ContinuousLinearMap.apply ℝ _ (Pi.single i 1)
    have e : (D1 i f : E → V 2) = L ∘ fderiv ℝ f := funext (D1_apply i f)
    rw [e, L.iteratedFDeriv_comp_left
      ((f.smooth ⊤).fderiv_right (m := ∞) (by simp)).contDiffAt (i := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
    rfl
  have hy : y = ∑ i, y i • (Pi.single i 1 : E) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, hi, norm_smul, mul_comm]
  exact mul_le_mul (ContinuousMultilinearMap.le_opNorm ..)
    (norm_le_pi_norm y i) (norm_nonneg _) (by positivity)

lemma zeroth (hs : IsCompact S) (h : Envelope S b) (z : ℂ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {k}, 1 ≤ k → ∀ {f}, Format ψ b n k z f →
      ∀ (i : ℕ), i ≤ p → ∀ x, ‖x‖ ^ i * ‖f x‖ ≤ C * k ^ n := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod hs)
    |>.exists_bound_of_continuousOn h.cd.continuous.continuousOn
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  refine ⟨(max 1 R)^p * (‖z‖ * |B|), by positivity, ?_⟩
  intro n k hk f hf i hi x
  by_cases hx : x ∈ S
  · have hz : ‖f x‖ ≤ k ^ n * (‖z‖ * |B|) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [hf, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ k^n)]
      refine mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
      rw [norm_mul, norm_mul, show ‖exp ψ k x‖ = 1 by simp [exp, Complex.norm_exp], mul_one]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans
        ((hB (k⁻¹, x) ⟨⟨by positivity, inv_le_one_of_one_le₀ hk⟩, hx⟩).trans (le_abs_self B)))
        (norm_nonneg _)
    rw [mul_assoc _ _ (k ^ n), mul_comm _ (k ^ n)]
    refine mul_le_mul ?_ hz (norm_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) ((hR x hx).trans (le_max_right _ _)) i).trans
      (pow_le_pow_right₀ (le_max_left _ _) hi)
  · have e : f x = 0 := funext fun j => by rw [hf]; simp [h.off _ _ hx]
    rw [e, norm_zero, mul_zero]
    positivity

lemma iter_bound (hs : IsCompact S) (hψ : ∀ x ∈ S, ContDiffAt ℝ ∞ ψ x)
    (h : Envelope S b) (z : ℂ) (p j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {k}, 1 ≤ k → ∀ {f}, Format ψ b n k z f →
      ∀ i ≤ p, ∀ x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j f x‖ ≤ C * k ^ (n + j) := by
  induction j generalizing b with
  | zero => simpa using zeroth (ψ := ψ) hs h z p
  | succ j ih =>
    choose c hc hci using fun i => ih (h.bump' hs.isClosed hψ i)
    refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => hc _, ?_⟩
    intro n k hk f hf i hi x
    apply (mul_le_mul_of_nonneg_left (successor ..) (by positivity)).trans
    rw [Finset.mul_sum, Finset.sum_mul, show n + j.succ = n+1+j by omega]
    exact Finset.sum_le_sum fun i' _ =>
      hci i' hk (hf.bump' hs.isClosed hψ h (by positivity) i') i hi x

lemma size_format (hs : IsCompact S) (hψ : ∀ x ∈ S, ContDiffAt ℝ ∞ ψ x)
    (h : Envelope S b) (z : ℂ) (n : ℕ) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ f, Format ψ b 0 k z f →
      size n f ≤ C * k ^ n := by
  choose c hc hci using fun j => iter_bound hs hψ h z n j
  refine ⟨∑ j ∈ Finset.Iic n, c j, fun k hk f hf =>
    size_le (mul_nonneg (Finset.sum_nonneg fun _ _ => hc _) (by positivity)) ?_⟩
  intro i hi j hj x
  apply (hci j hk hf i hi x).trans
  rw [zero_add]
  have hle := Finset.single_le_sum (f := c) (fun _ _ => hc _) (Finset.mem_Iic.mpr hj)
  exact mul_le_mul hle (pow_le_pow_right₀ hk hj) (by positivity) ((hc _).trans hle)

lemma exists_format (hs : IsCompact S) (hψ : ∀ x ∈ S, ContDiffAt ℝ ∞ ψ x)
    (h : Envelope S b) (k : ℝ) :
    ∃ f : Cx Page, ∀ z, Format ψ b 0 k z (f z) := by
  let w (z : ℂ) (x : E) (j : Fin 2) := (z * exp ψ k x * b k⁻¹ x j).re
  have h0 (z) : ∀ x, x ∉ S → w z x = 0 :=
    fun x hx => funext fun j => by simp [w, h.off _ _ hx]
  have hc (z : ℂ) : ContDiff ℝ ∞ (w z) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ S
    · have he : ContDiffAt ℝ ∞ (exp ψ k) x :=
        (contDiffAt_const.mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hψ _ hx))).cexp
      refine contDiffAt_pi.mpr fun j => ?_
      have hb := ((h.entry j).comp
        ((contDiff_const (c := k⁻¹)).prodMk contDiff_id)).contDiffAt (x := x)
      exact Complex.reCLM.contDiff.contDiffAt.comp _
        (((contDiffAt_const (c := z)).mul he).mul hb)
    · exact contDiffAt_const.congr_of_eventuallyEq <|
        (hs.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hx => h0 z _ hx
  have hk (z) : HasCompactSupport (w z) := HasCompactSupport.of_support_subset_isCompact hs
    (fun _ hx => by_contra fun hx' => hx (h0 z _ hx'))
  let f (z : ℂ) := (hk z).toSchwartzMap (hc z)
  have hu (a b) : f (a+b) = f a + f b := by
    ext x j
    change w (a+b) x j = w a x j + w b x j
    unfold w
    rw [add_mul, add_mul, Complex.add_re]
  have hv (r : ℝ) (a) : f (r • a) = r • f a := by
    ext x j
    change w (r • a) x j = r • w a x j
    unfold w
    rw [smul_mul_assoc, smul_mul_assoc]
    exact Complex.smul_re _ _
  refine ⟨Cx.ofLinear ⟨⟨f, hu⟩, hv⟩, fun z x j => ?_⟩
  rw [pow_zero, one_mul]
  rfl

end

section

/-! Now divide by a high power and set the normalization. The test
multi-indices have size `N+r`, yielding power `r` after the division. -/

structure Core (N : ℕ) (ψ : E → ℝ) (a : E → A) (q : ℝ → Cx Page) : Prop where
  off (k z x) : x ∉ tsupport a → q k z x = 0
  bound (n : ℕ) (z : ℂ) : ∃ C : ℝ, ∀ k : ℝ, 1 ≤ k → size n (q k z) ≤ C * k ^ n
  all (u : Multi) (r : ℕ) (hu : u.size = N+r) :
    ∃ b, Envelope (tsupport a) b ∧
      (∀ x j, ((↑(pd 0 ψ x : ℝ) : ℂ) ^ N * b 0 x j) =
        Complex.I ^ r * u.eval (grad ψ x) * a x j) ∧
      ∀ k, 0 < k → ∀ z, Format ψ b r k z (Dp u (q k z))

variable {ψ : E → ℝ} {a : E → A}

lemma core (N : ℕ) (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (hψ : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ ψ x)
    (hp : ∀ x ∈ tsupport a, pd 0 ψ x ≠ 0) : ∃ q, Core N ψ a q := by
  let b (_ : ℝ) (x : E) (j : Fin 2) := a x j / (Complex.I * pd 0 ψ x) ^ N
  have hx (x) (hx : x ∈ tsupport a) : (Complex.I * pd 0 ψ x) ^ N ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hp _ hx)))
  have hb : Envelope (tsupport a) b := by
    refine envelope (isClosed_tsupport _) (fun j p hm => ?_) (fun _ _ hm => ?_)
    · have ht := ((hψ _ hm).pd (m := ∞) 0 (by simp)).comp p contDiffAt_snd
      have hu := (((contDiffAt_const (c := Complex.I)).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ht)).pow N).inv (by exact hx _ hm)
      simpa only [b, div_eq_mul_inv] using!
        (((contDiff_pi.mp ha j).comp contDiff_snd).contDiffAt).mul hu
    · funext j; simp [b, image_eq_zero_of_notMem_tsupport hm]
  choose f hf using exists_format hs hψ hb
  refine ⟨fun k => (k ^ N)⁻¹ • f k, ⟨fun k z x hm => ?_, fun n z => ?_,
    fun u r hu => ?_⟩⟩
  · ext j
    change (k ^ N)⁻¹ * f k z x j = 0
    rw [hf k z]
    simp [hb.off _ _ hm]
  · obtain ⟨C, hC⟩ := size_format hs hψ hb z n
    refine ⟨C, fun k hk => le_trans ?_ (hC k hk _ (hf k z))⟩
    rw [Cx.real_smul_apply, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (size_nonneg ..) (inv_le_one_of_one_le₀ (one_le_pow₀ hk))
  · obtain ⟨d, hd, d0, hh⟩ := raise hs.isClosed hψ hb u
    rw [hu] at d0 hh
    refine ⟨d, hd, fun x j => ?_, fun k hk z x j => ?_⟩
    · by_cases hm : x ∈ tsupport a
      · rw [d0, show b 0 x j = _ / _ from rfl, ← mul_div_assoc, ← mul_div_assoc,
          div_eq_iff (hx _ hm), mul_pow, pow_add]
        ring
      · simp [hd.off _ _ hm, image_eq_zero_of_notMem_tsupport hm]
    · rw [Cx.real_smul_apply, map_smul]
      change (k ^ N)⁻¹ * _ = _
      rw [hh hk (hf k z), pow_add, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hk.ne')]

variable {N : ℕ} {q : ℝ → Cx Page}

lemma Core.extract (h : Core N ψ a q) (hp : ∀ x ∈ tsupport a, grad ψ x 0 ≠ 0)
    (u : Multi) (r : ℕ) (hu : u.size = N+r) (t : E → ℝ)
    (ht : ∀ x ∈ tsupport a, u.eval (grad ψ x) = grad ψ x 0 ^ N * t x) :
    ∃ b, Envelope (tsupport a) b ∧
      (∀ x j, b 0 x j = Complex.I ^ r * t x * a x j) ∧
      ∀ k, 0 < k → ∀ z, Format ψ b r k z (Dp u (q k z)) := by
  obtain ⟨b,hb,h0,hk⟩ := h.all u r hu
  refine ⟨b,hb,fun x j => ?_,hk⟩
  by_cases hx : x ∈ tsupport a
  · have he := h0 x j
    rw [ht _ hx, Complex.ofReal_mul, Complex.ofReal_pow] at he
    apply mul_left_cancel₀ (pow_ne_zero N (Complex.ofReal_ne_zero.mpr (hp _ hx)))
    refine he.trans ?_
    ring
  · simp [hb.off _ _ hx, image_eq_zero_of_notMem_tsupport hx]

lemma shift_size {m : Mono} (hm : 0 ≤ m.order) (h : m.need ≤ N) :
    (m.shift N).size = N + m.order.toNat := by
  apply (Nat.cast_injective (R := ℤ))
  simp only [Multi.size, Nat.cast_sum, m.shift_cast h, Nat.cast_add, Int.toNat_of_nonneg hm]
  simp [Finset.sum_add_distrib, Mono.order, add_comm]

lemma mc (z : ℂ) (a : Fin 2 → ℝ) (x : Fin 2 → ℂ) :
    -- real-part distribution over a sum is by linearity
    (z * ∑ j, a j * x j).re = ∑ j, a j * (z * x j).re := by
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  simp

theorem exists_good (θ : Turf) (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (hψ : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ ψ x)
    (hp : ∀ x ∈ tsupport a, grad ψ x 0 ≠ 0) :
    ∃ q, Good θ ψ a q := by
  let N := θ.L + θ.μ
  obtain ⟨q,hq⟩ := core N ha hs hψ hp
  refine ⟨q, ⟨hq.off,hq.bound,?_,?_⟩⟩
  · obtain ⟨b,hb,h0,hk⟩ := hq.extract hp (Pi.single 0 N) 0 (by simp) (fun _ => 1) (by simp)
    refine ⟨b,hb, by ext; simp [h0], fun k hn z x i => ?_⟩
    rw [Page.long, ← Dv_add]
    exact (hk k hn z x i).trans (by rw [pow_zero, one_mul])
  · intro v r w hd h0 hr
    let m := v.m
    let n := m.order.toNat
    have hm : m.need ≤ N := m.need_depth.trans (hd.trans (Nat.le_add_left ..))
    have he : (n : ℤ) = m.order := Int.toNat_of_nonneg h0
    have hnr : n ≤ r := by rw [← he] at hr; exact_mod_cast hr
    obtain ⟨b,hb,hb0,hk⟩ := hq.extract hp (m.shift N) n (shift_size h0 hm)
      (fun x => m.dEval (grad ψ x)) (fun x hx => Mono.dEval_shift hm (hp x hx))
    let Q (y : ℝ) (x : E) (i j : Fin 2) := y ^ (r-n) * Multi.eval m.p x * v.A w i j
    refine ⟨(fun y x i => ∑ j, Q y x i j * b y x j), ⟨?_, ?_⟩, ?_, ?_⟩
    · have hc : ContDiff ℝ ∞ (Multi.eval m.p) := by
        unfold Multi.eval
        fun_prop
      refine contDiff_pi.mpr fun i => ContDiff.sum fun j _ => ?_
      exact ((Complex.ofRealCLM.contDiff.comp
        (((contDiff_fst.pow _).mul (hc.comp contDiff_snd)).mul contDiff_const))).mul (hb.entry j)
    · intro y x hx; ext i : 1
      simp [hb.off _ _ hx]
    · intro x i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Voice.symbol]
      split
      next h =>
        have hn : n = r := by rw [←he] at h; exact_mod_cast h
        rw [hb0]
        simp only [Q, Matrix.smul_apply, smul_eq_mul, hn, Nat.sub_self, pow_zero, one_mul,
          Mono.symbol, Complex.ofReal_mul]
        ring
      next h =>
        have hn : r - n ≠ 0 := Nat.sub_ne_zero_of_lt
          (lt_of_le_of_ne hnr (fun e => h (he.symm.trans (by rw [e]))))
        simp [Q, zero_pow hn]
    · intro k hn z x i
      rw [Voice.tag_apply, Voice.word_apply, Page.long, WOp.Dv_turn, ← Dv_add,
        WOp.act_single, Mono.act_Dv hm, mat_apply, Xp_apply]
      · rw [Matrix.mulVec, dotProduct, mc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, hk k hn z]
        have hpow : k^n = k^r * k⁻¹^(r-n) := by
          rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hn.ne'), ← pow_add,
            Nat.add_sub_of_le hnr]
        rw [hpow]
        unfold Q
        ring
      · exact (mom_Dv θ.μ _).mono ((WOp.depth_single ..).trans hd)

end

end Generic.Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
