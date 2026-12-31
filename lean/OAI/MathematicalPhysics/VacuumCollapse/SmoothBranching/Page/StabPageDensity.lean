module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageApprox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Approx
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Elementary band approximation

For the working tape (cf. manuscript Vp). Using a band chosen before
the late year step. Proof of `Page.Copy.approx`.

1. Cut out a low band off the built tape p. Write s → 0 for the removed-band
   scale. At frequency ξ = s ζ the low piece of the transform is

       s^μ χ(ζ) (i ζ)^μ F(s ζ,y)

   where F is the transform of the primitive. After pulling out the power,
   this family extends continuously (in Schwartz) to s = 0. Thus in physical
   space we have s^(μ+1) G_s(s v,y) with the family G extending continuously
   too. Paying s^{-μ} for weights this still tends to zero through size μ.

2. High frequency cutoff on a fixed tape is simpler: the multipliers χ(s ξ)
   tend to one with all derivatives bounded independently of s. Convergence
   in Schwartz follows also from Ascoli after the boundedness and pointwise test.

3. Transform now compactly supported in the frequency band and footprint.
   Trigonometric approximation times an elementary mask, supported in a
   slightly enlarged footprint and band. Symmetrize.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open Weyl Set _root_.Filter Topology Approx
open scoped ContDiff SchwartzMap FastInstances FastInstances.Normed Weyl.Fast ComplexConjugate

local notation "Tape" => FProfile (Fin 2)
local notation "I" => Complex.I

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma shrunk (T : V 3 →L[ℝ] E) (h : ‖T‖ ≤ 1) (f : 𝓢(E,F)) (i : ℕ) (x) :
    ‖iteratedFDeriv ℝ i (f ∘ T) x‖ ≤ ‖iteratedFDeriv ℝ i f (T x)‖ := by
  rw [T.iteratedFDeriv_comp_right (f.smooth i) x le_rfl]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_one₀ (n := i) (norm_nonneg T) h))

lemma compact_tends {K : Set E} (hK : IsCompact K) {ι : Type} {l : Filter ι}
    {f : ι → 𝓢(E,F)} {g : 𝓢(E,F)} (hf : ∀ i, Function.support (f i) ⊆ K)
    (hg : Function.support g ⊆ K) (hc : ∀ x, TendsCAt ∞ l (fun i => f i) g x) :
    Tendsto f l (𝓝 g) := by
  have hn : TendsCOn ∞ l (fun i => f i) g K := fun x _ => hc x
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨R,hR⟩ := exists_gt (max 0 C)
  obtain ⟨hR, hCR⟩ := max_lt_iff.mp hR
  rw [tendsto_schwartz_iff]
  intro k n
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (apply_nonneg ..), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε

  obtain ⟨_,hl,_,hk,he⟩ := mem_prod_iff.mp
    ((hn.tendsto_jnorm_sub hK (k := n) (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).eventually
      (gt_mem_nhds (div_pos hδ (pow_pos hR k))))
  filter_upwards [hl] with i hi
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound _ _ _ _ hδ.le fun x => ?_) hδε
  by_cases hx : x ∈ K
  · have h : jnorm n (f i - g : 𝓢(E,F)) x < δ / R ^ k :=
      he (a := (i,x)) ⟨hi, subset_of_mem_nhdsSet hk hx⟩
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((hC x hx).trans hCR.le) k) (norm_nonneg _))
      ((le_div_iff₀' (pow_pos hR k)).mp (jnorm_le_iff.mp h.le n le_rfl))
  · have hz : ⇑(f i - g) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have ef : f i y = 0 := of_not_not fun e => hy (hf i e)
      have eg : g y = 0 := of_not_not fun e => hy (hg e)
      simp [ef, eg]
    rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa using hδ.le
end

/-! ## Low frequency removal -/

def χ (t : ℝ) := Real.smoothTransition (2 - t^2)

lemma smooth_χ : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma χ_one {t} (h : |t| ≤ 1) : χ t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have := pow_le_one₀ (n := 2) (abs_nonneg _) h
    rw [sq_abs] at this
    linarith)

lemma bound_χ {t} (h : χ t ≠ 0) : |t| ≤ 2 := by
  by_contra! hn
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn.le 2
  rw [sq_abs] at this
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))

lemma χ_neg (t : ℝ) : χ (-t) = χ t := by simp [χ]

/-- Dilation logarithm vector. -/
def z (s : ℝ) : V 3 := Pi.single 0 (Real.log s)

lemma dil_eq {s} (hs : 0 < s) (x) :
    dilation (z s) x = putV x (s * x 0) := by
  ext i
  obtain rfl | hi := eq_or_ne i 0
  · simp [z, Real.exp_log hs]
  · simp [z, hi]

lemma small_dilate {s} (hs : 0 < s) (h1 : s ≤ 1) (f : Page) (k : ℕ) :
    size k (dilate (z s) f) ≤ size k f / s^k := by
  let L : V 3 →L[ℝ] V 3 := dilation (z s)
  have hL (x) : s * ‖x‖ ≤ ‖L x‖ := by
    rw [← le_div_iff₀' hs, pi_norm_le_iff_of_nonempty]
    intro i
    rw [le_div_iff₀' hs]
    refine le_trans ?_ (norm_le_pi_norm (L x) i)
    change _ ≤ ‖dilation (z s) x i‖
    obtain rfl | hi := eq_or_ne i 0
    · rw [dil_eq hs, putV_zero, norm_mul, Real.norm_of_nonneg hs.le]
    · rw [dil_eq hs, putV_ne _ _ hi]
      exact mul_le_of_le_one_left (norm_nonneg _) h1

  have hup : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul, pi_norm_le_iff_of_nonempty]
    intro i
    refine le_trans ?_ (norm_le_pi_norm x i)
    change ‖dilation (z s) x i‖ ≤ _
    obtain rfl | hi := eq_or_ne i 0
    · rw [dil_eq hs, putV_zero, norm_mul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    · rw [dil_eq hs, putV_ne _ _ hi]
  apply size_le (div_nonneg (size_nonneg ..) (pow_nonneg hs.le _))
  intro i hi j hj x
  rw [le_div_iff₀' (pow_pos hs k), ← mul_assoc]
  refine le_trans ?_ (le_size hi hj f (L x))
  refine mul_le_mul ?_ (shrunk L hup f _ _) (norm_nonneg _) (by positivity)
  calc
    _ ≤ s^i * ‖x‖^i := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hs.le h1 hi) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hL x) i

lemma low_exists {p : Page} {θ} (hp : Built θ p) :
    ∃ g : ℝ → Tape, ContinuousAt g 0 ∧ (∀ s, Hermitian (g s)) ∧
    ∀ s : ℝ, 0 < s → ∀ x,
      vertHat (s^(θ.μ+1) • dilate (z s) (vertSyn (g s))) x =
        χ (x 0 / s) • vertHat p x := by
  obtain ⟨R,hR,f,hf,rfl⟩ := hp
  let u (s : ℝ) (x : V 3) :=
    χ (x 0) • (I * (x 0 : ℂ))^θ.μ • vertHat f (putV x (s * x 0))

  have hsmooth : ContDiff ℝ ∞ (Function.uncurry u) := by
    have hc := smooth_χ
    have h : ContDiff ℝ ∞ (vertHat f) := (vertHat f).smooth _
    unfold u Function.uncurry putV
    simp_rw [show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealCLM by rfl]
    fun_prop
  have hi : In R f := hf.trans inter_subset_left
  have hu (s) : Function.support (u s) ⊆ box (max R 2) := by
    intro x hx
    have hχ : χ (x 0) ≠ 0 := fun e => hx (by simp [u,e])
    have ne : putV x (s * x 0) ∈ Function.support (vertHat f) :=
      fun e => hx (by simp [u,e])
    exact ⟨ann_mono hR (le_max_left ..)
      ((putV_mem_ann _ _).mp (hi.tsupp_hat (subset_closure ne))),
      (bound_χ hχ).trans (le_max_right ..)⟩
  have hc (s) : HasCompactSupport (u s) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_box _) (hu s)
  have us (s) : ContDiff ℝ ∞ (u s) := by
    change ContDiff ℝ ∞ (Function.uncurry u ∘ (fun x => (s,x)))
    exact hsmooth.comp (by fun_prop)
  let g : ℝ → Tape := fun s =>
    (hc s).toSchwartzMap (us s)
  have hg (s) : Hermitian (g s) := by
    intro x i
    change u s (putV x (-x 0)) i = conj (u s x i)
    have h := hermitian_vertHat f (putV x (s * x 0)) i
    simp only [putV_zero, putV_putV] at h
    simp [u, χ_neg, h, Complex.real_smul]
  refine ⟨g, ?_, hg, ?_⟩
  · refine compact_tends (f := g) (g := g 0) (isCompact_box _) hu (hu 0) ?_
    intro x
    change TendsCAt ∞ (𝓝 (0:ℝ)) u (u 0) x
    have hp : TendsCAt ∞ (𝓝 (0:ℝ)) (fun s x => (s,x)) (fun x => (0,x)) x :=
      (tendsCAt_const tendsto_id).prodMk tendsCAt_id
    have hh := hp.andThen hsmooth.contDiffAt.tendsCAt
    exact hh

  intro s hs x
  have hd : dilation (putV (z s) (-z s 0)) x = putV x (x 0 / s) := by
    ext i
    obtain rfl | hi := eq_or_ne i 0
    · simp [z, Real.exp_neg, Real.exp_log hs, div_eq_inv_mul]
    · simp [z, hi]
  rw [map_smul, vertHat_dilate, vertHat_vertSyn (hg s), long, vertHat_Dv_apply,
    smul_apply, smul_apply, dilate_apply, hd]
  rw [show Real.exp (-z s 0) = s⁻¹ by simp [z, Real.exp_neg, Real.exp_log hs]]
  change s^(θ.μ+1) • s⁻¹ • u s (putV x (x 0 / s)) = _
  rw [smul_smul, pow_succ, mul_inv_cancel_right₀ hs.ne']
  dsimp only [u]
  rw [putV_zero, mul_div_cancel₀ _ hs.ne', putV_putV, putV_self, smul_comm (s^θ.μ),
    ← Complex.coe_smul (s^θ.μ), smul_smul, Complex.ofReal_pow, ← mul_pow]
  rw [mul_left_comm, ← Complex.ofReal_mul, mul_div_cancel₀ _ hs.ne']

lemma low {p : Page} {θ R} (hp : Built θ p) (hi : In R p)
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : Page, In R q ∧ size θ.μ (q-p) < ε ∧
      ∃ d : ℝ, 0 < d ∧ ∀ x, |x 0| ≤ d → vertHat q x = 0 := by
  obtain ⟨g,hg,_,hat⟩ := low_exists hp
  have hc : ContinuousAt (fun s => s * size θ.μ (vertSyn (g s))) 0 :=
    continuousAt_id.mul ((size_continuous _).continuousAt.comp (vertSyn.continuous.continuousAt.comp hg))
  have ht := (hc.continuousWithinAt (s := Ici 0)).tendsto
  rw [zero_mul] at ht
  obtain ⟨s,hsmall,hs,h1⟩ := (((ht.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually
    (gt_mem_nhds he)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  change s * size θ.μ (vertSyn (g s)) < ε at hsmall
  let e := s^(θ.μ+1) • dilate (z s) (vertSyn (g s))
  refine ⟨p-e, hi.sub (in_of_hat ?_), ?_, s, hs, ?_⟩
  · intro x hx
    apply hi.tsupp_hat
    apply subset_closure
    intro hx'
    apply hx
    rw [hat s hs, hx', smul_zero]
  · rw [sub_sub_cancel_left, map_neg_eq_map]
    dsimp only [e]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), pow_succ', mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((le_div_iff₀' (pow_pos hs _)).mp (small_dilate hs h1.le ..)) hs.le) hsmall

  · intro x hx
    have hx' : |x 0 / s| ≤ 1 := by rw [abs_div, abs_of_pos hs, div_le_one hs]; exact hx
    rw [map_sub, sub_apply, hat s hs, χ_one hx', one_smul, sub_self]

/-! ## High frequency removal -/

lemma upper_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : 𝓢(V 3, E)) :
    ∃ g : ℝ → 𝓢(V 3, E), Tendsto g (𝓝 0) (𝓝 f) ∧
      ∀ s x, g s x = χ (s * x 0) • f x := by
  have hc : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -2) (b := 2)) (fun _ hx => abs_le.mp (bound_χ hx))
  let u : 𝓢(ℝ,ℝ) := hc.toSchwartzMap smooth_χ
  let L (s : ℝ) : V 3 →L[ℝ] ℝ := s • ContinuousLinearMap.proj 0
  let g (s) := SchwartzMap.smulLeftCLM E (u ∘ L s) f
  have h (s) : Function.HasTemperateGrowth (u ∘ L s) := by fun_prop
  have eqn (s x) : g s x = χ (s*x 0) • f x :=
    SchwartzMap.smulLeftCLM_apply_apply (h s) _ _
  refine ⟨g, schwartz_of_pointwise (fun x => ?_) (fun k n => ?_), eqn⟩
  · simp only [eqn]
    have e : χ (0 * x 0) = 1 := χ_one (by simp)
    simpa [e, -zero_mul] using ((smooth_χ.continuous.tendsto (0 * x 0)).comp
      ((tendsto_id (α := ℝ)).mul_const (x 0))).smul_const (f x)

  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
    SchwartzMap.seminorm ℝ 0 i u * SchwartzMap.seminorm ℝ k (n-i) f, ?_⟩
  filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with s hs
  have hl : ‖L s‖ ≤ 1 := by
    apply (L s).opNorm_le_bound zero_le_one
    intro x
    change ‖s * x 0‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (abs_le.mpr hs) (norm_le_pi_norm x 0) (norm_nonneg _) zero_le_one
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (apply_nonneg ..)) (apply_nonneg ..))
  intro x
  rw [show ⇑(g s) = _ from SchwartzMap.smulLeftCLM_apply (h s) f]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le
    ((u.smooth n).comp (L s).contDiff) (f.smooth n) x le_rfl) (by positivity)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (SchwartzMap.le_seminorm ..) (by positivity)
    (mul_nonneg (by positivity) (apply_nonneg ..))
  exact (shrunk _ hl ..).trans (by simpa using SchwartzMap.le_seminorm ℝ 0 i u (L s x))

lemma error {p q r : Page} {k : ℕ} {ε}
    (hq : size k (q-p) < ε/2) (hr : size k (r-q) < ε/2) :
    size k (r-p) < ε := by
  rw [← sub_add_sub_cancel r q p]
  exact lt_of_le_of_lt (map_add_le_add ..) ((add_lt_add hr hq).trans_eq (add_halves _))

def window (B : ℝ) : Set (V 3) :=
  {x | B⁻¹ ≤ |x 0| ∧ |x 0| ≤ B}

lemma band_of_support {p : Page} {B}
    (h : Function.support (vertHat p) ⊆ window B) : Band B p :=
  fun _ hx => closure_minimal h
    (isClosed_Icc.preimage (continuous_apply 0).abs) hx

lemma band_approx {p : Page} {θ R} (hp : Built θ p) (hi : In R p)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : Page, In R r ∧ size θ.μ (r-p) < ε ∧ ∃ B > 0, Band B r := by
  obtain ⟨q,hq,heq,d,hd,zero⟩ := low hp hi (half_pos he)
  obtain ⟨g,hg,he'⟩ := upper_family (vertHat q)
  let r s := vertSyn (g s)
  have ht : Tendsto r (𝓝 0) (𝓝 q) := by
    simpa [r, Function.comp_def] using (vertSyn.continuous.tendsto _).comp hg
  have hst := ((size_continuous θ.μ).tendsto _).comp (ht.sub_const q)
  rw [sub_self, map_zero] at hst
  obtain ⟨s,herr,hs⟩ := (((hst.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
    (gt_mem_nhds (half_pos he))).and self_mem_nhdsWithin).exists
  change 0 < s at hs

  have hr : vertHat (r s) = g s := by
    apply vertHat_vertSyn
    intro x i
    simp [he', χ_neg, hermitian_vertHat q x i, Complex.real_smul]
  have support : Function.support (vertHat (r s)) ⊆ ann R ∩ window (max d⁻¹ (2/s)) := by
    intro x hx
    have hχ : χ (s * x 0) ≠ 0 := fun hn => hx (by rw [hr, he', hn, zero_smul])
    have hne : x ∈ Function.support (vertHat q) := fun hn => hx (by rw [hr, he', hn, smul_zero])
    have hd' : d < |x 0| := lt_of_not_ge fun e => hne (zero _ e)
    have hs' : |x 0| ≤ 2 / s := by
      apply (le_div_iff₀' hs).mpr
      simpa [abs_mul,abs_of_pos hs] using bound_χ hχ
    refine ⟨hq.tsupp_hat (subset_closure hne), ?_, hs'.trans (le_max_right ..)⟩
    simpa using (inv_anti₀ (inv_pos.mpr hd) (le_max_left _ (2/s))).trans
      (by simpa using hd'.le)
  exact ⟨r s, in_of_hat (support.trans inter_subset_left), error heq herr, _,
    lt_max_of_lt_left (inv_pos.mpr hd), band_of_support (support.trans inter_subset_right)⟩

/-! ## Alphabet -/

@[expose] public def cap (n : ℕ) (x : V 3) : ℝ :=
  ∏ i, Real.smoothTransition (n - x i ^ 2)

lemma smooth_cap (n) : ContDiff ℝ ∞ (cap n) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold cap
  fun_prop

@[expose] public def Snippet (u : V 3 → ℝ) : Prop :=
  ∃ n t v, Trig (ratFreq 3) t ∧ Trig (ratFreq 3) v ∧
    u = fun x => (cap n x * step t x) * v x

lemma Snippet.smooth {u} (h : Snippet u) : ContDiff ℝ ∞ u := by
  obtain ⟨n,t,v,ht,hv,rfl⟩ := h
  exact ((smooth_cap n).mul ht.smooth_step).mul hv.smooth

@[expose] public def reflect (x : V 3) : V 3 := putV x (-x 0)

lemma sm_reflect : ContDiff ℝ ∞ reflect := by unfold reflect putV; fun_prop

@[expose] public def fold (u : V 3 → ℂ) (x : V 3) : ℂ :=
  (u x + conj (u (reflect x))) / 2

@[expose] public def Clue (v : V 3 → ℂ) : Prop :=
  ∃ u, Snippet (fun x => (u x).re) ∧ Snippet (fun x => (u x).im) ∧ v = fold u

@[instance_reducible, expose] public def makeAlphabet : Alphabet where
  Simple p := HasCompactSupport (vertHat p) ∧ ∀ i, Clue (fun x => vertHat p x i)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Page.makeAlphabet
attribute [local instance] makeAlphabet

public theorem simple_zero : Simple 0 := by
  change HasCompactSupport _ ∧ _
  rw [map_zero]
  have z : Snippet (fun _ => 0) :=
    ⟨0,0,0,Trig.zero _, Trig.zero _, funext fun _ => (mul_zero _).symm⟩
  refine ⟨HasCompactSupport.zero, fun _ => ⟨fun _ => 0, z, z, funext fun _ => ?_⟩⟩
  simp [fold]

open Metric

lemma cap_support (n) :
    Function.support (cap n) ⊆ closedBall 0 (Real.sqrt n) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
  intro i
  have h := (Finset.prod_ne_zero_iff.mp (show cap n x ≠ 0 from hx)) i (Finset.mem_univ _)
  have hb : (x i)^2 < n := lt_of_not_ge fun e =>
    h (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e))
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hb.le

lemma snip {K U : Set (V 3)} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    {u : V 3 → ℝ} (hu : ContDiff ℝ ∞ u) (hk : Function.support u ⊆ K) :
    ∃ a : ℕ → V 3 → ℝ, (∀ i, Snippet (a i)) ∧ (∀ i, Function.support (a i) ⊆ U) ∧
      ∀ x, TendsCAt ∞ atTop a u x := by
  obtain ⟨ε,he,ht⟩ := hK.exists_thickening_subset_open hU hs
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n,hn⟩ := exists_nat_gt (C^2 + 1)

  have hc (x) (hx : x ∈ K) : cap n x = 1 := by
    refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ?_
    have h := pow_le_pow_left₀ (abs_nonneg (x i)) ((norm_le_pi_norm x i).trans (hC x hx)) 2
    rw [sq_abs] at h
    linarith
  obtain ⟨t,htrig,h1,h2⟩ := rat_mask K (isCompact_closedBall 0 (Real.sqrt n)) he
  obtain ⟨v,hv,hl⟩ := exists_trig le_rfl hu (invariant_ratFreq _)
  have eq : u = fun x => (cap n x * step t x) * u x := by
    funext x
    by_cases h : u x = 0
    · simp [h]
    · have hx := hk h
      have he : step t x = 1 :=
        h1 x ⟨hx, cap_support n (by rw [Function.mem_support, hc x hx]; exact one_ne_zero)⟩
      simp [hc x hx, he]
  refine ⟨_, (fun i => ⟨n,t,v i,htrig,hv i,rfl⟩), ?_, ?_⟩
  · intro i x hx
    have hnz : cap n x ≠ 0 ∧ step t x ≠ 0 := by
      rw [Function.mem_support] at hx
      exact mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1
    exact ht (h2 ⟨subset_closure hnz.2, cap_support _ hnz.1⟩)
  · intro x
    rw [eq]
    exact ((smooth_cap n).mul htrig.smooth_step).contDiffAt.tendsCAt.mul (hl x (mem_univ _))

lemma fold_symmetric (u : V 3 → ℂ) (x) :
    fold u (reflect x) = conj (fold u x) := by
  simp [map_ofNat, fold, reflect, add_comm]

lemma clue {K U : Set (V 3)} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hsym : ∀ x, reflect x ∈ U → x ∈ U)
    {u : V 3 → ℂ} (hu : ContDiff ℝ ∞ u) (hk : Function.support u ⊆ K)
    (h : ∀ x, u (reflect x) = conj (u x)) :
    ∃ c : ℕ → V 3 → ℂ,
      (∀ i, Clue (c i)) ∧ (∀ i x, c i (reflect x) = conj (c i x)) ∧
      (∀ i, Function.support (c i) ⊆ U) ∧ (∀ i, ContDiff ℝ ∞ (c i)) ∧
      ∀ x, TendsCAt ∞ atTop c u x := by
  have supp (L : ℂ →L[ℝ] ℝ) : Function.support (L ∘ u) ⊆ K := by
    intro x hx
    exact hk (fun e => hx (by simp [e]))
  obtain ⟨a,ha,haU,ha'⟩ := snip hK hU hs (Complex.reCLM.contDiff.comp hu) (supp _)
  obtain ⟨b,hb,hbU,hb'⟩ := snip hK hU hs (Complex.imCLM.contDiff.comp hu) (supp _)
  let v (i : ℕ) (x : V 3) : ℂ := ⟨a i x, b i x⟩
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hv (i) : ContDiff ℝ ∞ (v i) := L.contDiff.comp ((ha i).smooth.prodMk (hb i).smooth)

  have zero (i x) (hx : x ∉ U) : v i x = 0 := Complex.ext
    (of_not_not fun ne => hx (haU i ne))
    (of_not_not fun ne => hx (hbU i ne))
  have tends (x) : TendsCAt ∞ atTop v u x := ((ha' x).prodMk (hb' x)).clm L
  have op : ContDiff ℝ ∞ (fun p : ℂ × ℂ => (p.1 + conj p.2)/2) := by
    exact (contDiff_fst.add (Complex.conjCLE.contDiff.comp contDiff_snd)).div_const _
  refine ⟨fun i => fold (v i), fun i => ⟨v i,ha i,hb i,rfl⟩, fun i => fold_symmetric _, ?_, ?_, ?_⟩
  · intro i x hx
    by_contra hn
    exact hx (by simp [fold, zero i x hn, zero i (reflect x) (mt (hsym x) hn)])
  · intro i
    have r := op.comp ((hv i).prodMk ((hv i).comp sm_reflect))
    exact r
  · have eq : fold u = u := by
      funext x
      simp [fold, h]
    intro x
    rw [← eq]
    have r := ((tends x).prodMk (sm_reflect.contDiffAt.tendsCAt.andThen (tends _))).andThen
      op.contDiffAt.tendsCAt
    exact r

lemma encode {p : Page} {B R R' : ℝ} (hi : In R p) (hb : Band B p)
    (hR : 0 < R) (hr : R < R') (hB : 0 < B) {k : ℕ} {ε : ℝ} (he : 0 < ε) :
    ∃ q : Page, In R' q ∧ size k (q-p) < ε ∧ Simple q ∧ ∃ B > 0, Band B q := by
  let K := tsupport (vertHat p)
  have hK : IsCompact K := hb.compact hi
  obtain ⟨B',hb'⟩ := exists_gt B
  let F (x : V 3) := ‖(fun i : Fin 2 => x i.succ)‖
  let U := (F ⁻¹' Ioo R'⁻¹ R') ∩ ((fun x : V 3 => |x 0|) ⁻¹' Ioo B'⁻¹ B')
  have hU : IsOpen U := (isOpen_Ioo.preimage
    ((continuous_pi fun i => continuous_apply i.succ).norm)).inter
    (isOpen_Ioo.preimage (continuous_apply 0).abs)
  have hsym (x) : reflect x ∈ U → x ∈ U := by simp [U, F, reflect]
  have hk : K ⊆ U := by
    intro x hx
    obtain ⟨a,b⟩ := hi.tsupp_hat hx
    obtain ⟨c,d⟩ := hb x hx
    exact ⟨⟨(inv_strictAnti₀ hR hr).trans_le a, b.trans_lt hr⟩,
      ⟨(inv_strictAnti₀ hB hb').trans_le c, d.trans_lt hb'⟩⟩
  have horiz : U ⊆ ann R' := fun _ hx => ⟨hx.1.1.le, hx.1.2.le⟩
  have vert : U ⊆ window B' := fun _ hx => ⟨hx.2.1.le, hx.2.2.le⟩

  have box' : U ⊆ box (max R' B') := fun _ hx =>
    ⟨ann_mono (hR.trans hr) (le_max_left ..) (horiz hx),
      (vert hx).2.trans (le_max_right ..)⟩
  have sm (i) : ContDiff ℝ ∞ (fun x => vertHat p x i) :=
    contDiff_pi.mp ((vertHat p).smooth _) i
  have supp (i) : Function.support (fun x => vertHat p x i) ⊆ K :=
    fun _ hx => subset_closure (fun hz => hx (by simp [hz]))
  choose c hc hsym' hs hm ht using
    fun i => clue hK hU hk hsym (sm i) (supp i) (fun x => hermitian_vertHat p x i)
  have sf (n) : Function.support (fun x i => c i n x) ⊆ U := by
    intro x hx
    by_contra hn
    exact hx (funext fun i => of_not_not fun ne => hn (hs i n ne))
  have cmp (n) : HasCompactSupport (fun x i => c i n x) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_box _) ((sf n).trans box')
  let f (n : ℕ) : Tape := (cmp n).toSchwartzMap (contDiff_pi.mpr fun i => hm i n)
  have ht' : Tendsto f atTop (𝓝 (vertHat p)) := compact_tends (isCompact_box _)
    (fun n => (sf n).trans box') (subset_closure.trans (hk.trans box'))
    (fun x => TendsCAt.pi fun i => ht i x)
  have t := (vertSyn.continuous.tendsto _).comp ht'
  rw [vertSyn_vertHat] at t
  have tend := ((size_continuous k).tendsto _).comp (t.sub_const p)
  rw [sub_self, map_zero] at tend
  obtain ⟨n,hn⟩ := (tend.eventually (gt_mem_nhds he)).exists

  let q := vertSyn (f n)
  have eq : vertHat q = f n := vertHat_vertSyn (fun x i => hsym' i n x)
  have support : Function.support (vertHat q) ⊆ U := by rw [eq]; exact sf n
  refine ⟨q, in_of_hat (support.trans horiz), hn, ?_, B', hB.trans hb',
    band_of_support (support.trans vert)⟩
  change HasCompactSupport (vertHat q) ∧ _
  rw [eq]
  exact ⟨cmp n, fun i => hc i n⟩

public theorem simple_approx {p : Page} {θ : Turf} {R R' : ℝ} (hp : Built θ p) (h : In R p)
    (hR : 0 < R) (hr : R < R') {ε : ℝ} (he : 0 < ε) :
    ∃ q : Page, In R' q ∧ size θ.μ (q - p) < ε ∧ Simple q ∧ ∃ B > 0, Band B q := by
  obtain ⟨r,hi,he',B,hB,hb⟩ := band_approx hp h (half_pos he)
  obtain ⟨q,hi',he'',hq⟩ := encode (k := θ.μ) hi hb hR hr hB (half_pos he)
  exact ⟨q,hi', error he' he'', hq⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page
