module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.CV
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.Smoothing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Positive quantization by a frequency window

`positiveQuant` is the engine of the sharp estimates: elementary positivity
applies not to ordinary quantization of pointwise-accretive symbols but to
the positive ("Wick") quantization; we control the difference as a lower-order
operator. More precisely:

* Construct a symbol (`wick`), used in left convention. Its quantization
  corresponds to applying a window multiplier, multiplying by the symbol at
  fixed frequency, applying the multiplier again, and integrating in window
  center. We express this through kernel identities (`grid`, `grid_identity`).
* Estimate the correction: `wick_S`. Key midpoint choice of the window width:
  allows sampling errors and composition errors to both fall into a half-gain
  calculus; first-order terms there integrate exactly to zero.
* Finally get operator positivity, testing the kernel identities on finite
  restrictions.

All works matrix-valued.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl

set_option autoImplicit false

noncomputable section

open HasIntegral.Extensions

open Torus Gauge HScale Plan _root_.MeasureTheory RuleAux
open scoped Matrix.Norms.Elementwise ComplexConjugate Accelerate FastAdditive

variable {d : ℕ}

/-- Accretivity. -/
@[expose] public def acc {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :=
  ∀ v, 0 ≤ (dotProduct (star v) (A.mulVec v)).re

/-!
## Positivity under integral superposition

Quadratic form of the operator from positivity of finite kernel restrictions.
In particular Wick density kernels, where positivity is exhibited by a superposition
of windowed evaluation maps.
-/

section
variable {I : Type}

/-- Positivity on all finite tests. -/
def Pos (A : I → I → ℂ) : Prop :=
  ∀ ⦃J : Type⦄ (F : Finset J) (i : J → I) (a : J → ℂ),
    0 ≤ (∑ p ∈ F, ∑ q ∈ F, conj (a p) * A (i p) (i q) * a q).re

lemma Pos.pull {A : I → I → ℂ} (h : Pos A) {K : Type} (f : K → I) (w : K → ℂ) :
    Pos (fun k l => conj (w k) * A (f k) (f l) * w l) := by
  intro J F i a
  have g := h F (f ∘ i) (fun p => w (i p) * a p)
  simpa only [map_mul, Function.comp_apply, mul_assoc, mul_comm, mul_left_comm] using g

lemma acc_pos [Fintype I] {A : Matrix I I ℂ} (h : acc A) :
    Pos (fun i j => A i j) := by
  classical
  intro J F i a
  have g := h (∑ p ∈ F, Pi.single (i p) (a p))
  have e (j : I) (c : ℂ) : star (Pi.single j c : I → ℂ) = Pi.single j (conj c) := by
    funext l
    by_cases hl : l = j <;> simp [hl]
  rw [star_sum, sum_dotProduct, Matrix.mulVec_sum] at g
  simp only [dotProduct_sum, e, single_dotProduct, Matrix.mulVec,
    dotProduct_single, ← mul_assoc] at g
  exact g

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} {z : ℂ}

lemma integral_left (h : HasIntegral μ f z) (c : ℂ) :
    HasIntegral μ (fun x => c * f x) (c * z) :=
  h.clm (ContinuousLinearMap.lsmul ℝ ℂ c)

lemma integral_right (h : HasIntegral μ f z) (c : ℂ) :
    HasIntegral μ (fun x => f x * c) (z * c) := by
  simpa only [mul_comm c] using integral_left h c

lemma pos_integral {A : I → I → ℂ} {B : X → I → I → ℂ}
    (h : ∀ i j, HasIntegral μ (fun x => B x i j) (A i j)) (hb : ∀ x, Pos (B x)) : Pos A := by
  intro J F i a
  have g := HasIntegral.sum (s := F) (fun p _ => HasIntegral.sum (s := F)
    (fun q _ => integral_right (integral_left (h (i p) (i q)) (conj (a p))) (a q)))
  change 0 ≤ RCLike.re (_ : ℂ)
  rw [← g.eq, ← integral_re g.int]
  exact integral_nonneg fun x => hb x F i a

end
end

/-! ## Positive operator via finite restrictions -/

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] {H : HScale E} [H.Solid]
  {p C : ℝ} {f : E → E}

open Filter Topology

lemma op_nonneg (hop : H.Op p H (-p) f C) (hp : Pos (H.mat H f))
    {u : E} (hu : H.Has p u) :
    0 ≤ (H.pair u (f u)).re := by
  let L := (H.encode p).toContinuousLinearMap
  let R := ((H.encode (-p)).toContinuousLinearMap).comp hop.clm
  let x : H.Space p := ⟨u, hu⟩
  have eq (x y : H.Space p) : H.pair x.val (f y.val) = inner ℂ (L x) (R y) :=
    H.pair_inner x (hop.clm y)
  have bas (i j) : inner ℂ (L (H.basisSpace p i)) (R (H.basisSpace p j)) = H.mat H f i j := by
    rw [← eq]
    exact H.pair_basis i _
  change 0 ≤ (H.pair x.val (f x.val)).re
  rw [eq]
  have hc : Continuous (fun x => (inner ℂ (L x) (R x)).re) :=
    Complex.continuous_re.comp (L.continuous.inner R.continuous)
  refine ge_of_tendsto ((hc.tendsto x).comp x.expand) (Eventually.of_forall (fun F => ?_))
  simp only [Function.comp_apply, map_sum, map_smul]
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, bas]
  simpa only [mul_assoc, mul_comm, mul_left_comm, id] using hp F id (H.read x.val)

end

/-! ## Wick kernel -/

/-! A frequency-space window. As a function of the localization center `ζ`,
it sits in a rectangular patch around `ξ`, with widths `L(ξ)^mid` and unit L² norm. -/

section
variable (P : Plan d)

def mid (i : Fin d) : ℝ := (P.δ i + P.ρ i) / 2

/-- Order of the window amplitude. -/
def α : ℝ := -(∑ i, mid P i) / 2

variable [Cur]

def window (ζ ξ : X d) : ℝ :=
  P.L ξ ^ α P * packet (fun i => P.L ξ ^ (-mid P i) * (ζ i - ξ i))

def win (ζ : X d) : Symb d :=
  fun z => window P ζ z.2

def snap (a : Symb d) (ζ : X d) : Symb d :=
  fun z => a (z.1, ζ) * win P ζ z

def wickDensity (ζ : X d) (a : Symb d) : Symb d :=
  comp 0 (win P ζ) (snap P a ζ)

/-- Symbol in left convention. -/
def wick (a : Symb d) : Symb d :=
  fun z => ∫ ζ, wickDensity P ζ a z

def wickM {ι : Type} (a : MS d ι ι) : MS d ι ι :=
  fun z => Matrix.of fun i j => wick P (entry a i j) z

end

/-- Left kernel density from the window sandwich. -/
def grid (P : Plan d) [Cur] (ζ : X d) (a : Symb d) (k l : Z d) :=
  (window P ζ (lat k) : ℂ) * hat a ζ (k - l) *
    (window P ζ (lat l) : ℂ)

section
variable {P : Plan d} {ι : Type} [Fintype ι]

lemma pos_fourier {a : MS d ι ι} {ζ : X d}
    (ha : ∀ i j, Continuous fun x => entry a i j (x, ζ)) (h : ∀ x, acc (a (x, ζ))) :
    Pos (fun k l : ι × Z d => hat (entry a k.1 l.1) ζ (k.2 - l.2)) := by
  let B (x : X d) (k l : ι × Z d) :=
    wave (-lat (k.2 - l.2)) x * entry a k.1 l.1 (x, ζ)
  refine pos_integral (μ := μ d) (B := B) (fun k l => ?_) (fun x => ?_)
  · exact (integrable_μ ((continuous_wave continuous_const continuous_id).mul (ha _ _))).hasIntegral
  · convert (acc_pos (h x)).pull Prod.fst (fun k : ι × Z d => wave (lat k.2) x) using 1
    ext k l : 2
    simp only [B, entry, lat_add, lat_neg, sub_eq_add_neg, neg_add, neg_neg, wave_add_left,
      conj_wave]
    ring

lemma pos_grid [Cur] {a : MS d ι ι} {ζ : X d}
    (ha : ∀ i j, Continuous fun x => entry a i j (x, ζ)) (h : ∀ x, acc (a (x, ζ))) :
    Pos (fun k l : ι × Z d => grid P ζ (entry a k.1 l.1) k.2 l.2) := by
  simpa [grid] using (pos_fourier ha h).pull id
    (fun k => (window P ζ (lat k.2) : ℂ))

/-! ## Kernel integral criterion -/

lemma integral_switch {F : X d × X d → ℂ} (hF : Continuous F)
    {S : Set (X d)} (hs : IsCompact S) (h0 : ∀ x ζ, ζ ∉ S → F (x, ζ) = 0) :
    HasIntegral volume (fun ζ => ∫ x, F (x, ζ) ∂(μ d)) (∫ x, ∫ ζ, F (x, ζ) ∂volume ∂(μ d)) := by
  have hi : Integrable F ((μ d).prod volume) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    constructor
    · exact Filter.Eventually.of_forall fun x =>
        (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hs
            (fun ζ hζ => by by_contra hn; exact hζ (h0 x ζ hn)))
    · apply integrable_μ
      refine (continuous_parametric_integral_of_continuous
        (μ := volume) (f := fun x ζ => ‖F (x, ζ)‖) hF.norm hs).congr ?_
      intro x
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun ζ hζ => norm_eq_zero.mpr (h0 x ζ hζ))
  exact hi.hasIntegral.right.trans hi.hasIntegral.left.eq.symm

lemma wick_grid [Cur] {a : Symb d} (k l : Z d)
    (hc : Continuous (Function.uncurry (wickDensity P · a)))
    {S : Set (X d)} (hs : IsCompact S)
    (h : ∀ ζ ∉ S, ∀ x, wickDensity P ζ a (x, lat l) = 0)
    (he : ∀ ζ, kernel 0 (wickDensity P ζ a) k l = grid P ζ a k l) :
    HasIntegral volume (fun ζ => grid P ζ a k l)
      (kernel 0 (wick P a) k l) := by
  let F (y : X d × X d) := wave (-lat (k - l)) y.1 *
    wickDensity P y.2 a (y.1, lat l)
  have hF : Continuous F :=
    (continuous_wave continuous_const continuous_fst).mul
      (hc.comp (continuous_snd.prodMk (continuous_fst.prodMk
        (continuous_const (y := lat l)))) :)
  simp_rw [← he]
  simp only [kernel, zero_smul, add_zero]
  refine (integral_switch hF hs (fun x ζ hζ => by simp [F, h ζ hζ])).trans ?_
  simp only [F, integral_const_mul]
  rfl

lemma comp_joint {Q : Plan d} {m n : ℝ} {s t : ℋ ℝ}
    {a b : ℋ (X d → Symb d)} (τ : ℝ)
    (ha : ∀ y : ℋ (X d), Q.S m s (a y))
    (hb : ∀ y : ℋ (X d), Q.S n t (b y))
    (ca : Ev (Continuous (Function.uncurry a)))
    (cb : Ev (Continuous (Function.uncurry b))) :
    Ev (Continuous (Function.uncurry (fun y => comp τ (a y) (b y)))) := by
  simp_rw [← Shift.cross_mix]
  have g := (Shift.cross τ).continuous_family
    (E := X d × (X d × X d))
    (a := fun p => a p.1) (b := fun p => b p.1)
    (Ev.all isOpen_univ)
    (fun p _ => ha p.1) (fun p _ => hb p.1)
    (ca.mono fun h _ _ _ => (h.comp (continuous_fst.fst.prodMk continuous_snd)).continuousAt)
    (cb.mono fun h _ _ _ => (h.comp (continuous_fst.fst.prodMk continuous_snd)).continuousAt)
    (Ev.all Shift.one_mem) (Ev.all continuous_snd)
  exact g.mono fun h => continuous_iff_continuousAt.mpr (fun p => h p (Set.mem_univ _))

lemma density_support [Cur] (a : Symb d) (ζ : X d) (z : X d × X d)
    (h : win P ζ z = 0) : wickDensity P ζ a z = 0 := by
  simp only [win, Complex.ofReal_eq_zero] at h
  simp [wickDensity, snap, win, comp, hat, h, fc]

lemma density_kernel {Q : Plan d} {m n : ℝ} {s t : ℋ ℝ} {ζ : ℋ (X d)}
    {a : ℋ (Symb d)} (hw : Q.S m s (win P ζ)) (hs : Q.S n t (snap P a ζ)) :
    Ev (kernel 0 (wickDensity P ζ a) = grid P ζ a) := by
  evt [kernel_mm hw hs 0] with h
  refine h.trans ?_
  funext k l
  have he := kernel_freq 0 (fun ξ => (window P ζ ξ : ℂ))
  change kernel 0 (win P ζ) = _ at he
  rw [he, band_mm, grid, kernel, zero_smul, add_zero]
  simp only [snap, hat, win, fc, ← mul_assoc, integral_mul_const]

end

/-!
## Proof of the error estimate

Let W = window centered at ζ (normalized for integration in ζ). Let
`S = a(x,ζ) W` be the symbol sampled at the center. Use positive quantization
with density `D = W # S`. The Wick symbol = integral D in ζ.

We expand D one step beyond principal order in an intermediate calculus with
frequency widths matching the window. Two first-order correction terms
(Taylor sampling, one-pair composition term) will integrate to zero by
window moment identities.
-/

namespace Wick
open scoped Dominance Price

open Set Filter Topology
open scoped ContDiff

variable {P : Plan d} {m : ℝ} {s : ℋ ℝ} {a : ℋ (Symb d)}
  {ζ : ℋ (X d)} {z : ℋ (Phase d)}

def midRates (P : Plan d) : Rates d where
  δ := P.δ
  ρ := mid P
  gain := P.gain / 2
  delta_nn := P.delta_nn
  rho_le i := by unfold mid; price only [P.delta_lt i, P.rho_le i]
  gain_pos := by price only [P.gain_pos]
  gain_le i := by unfold mid; price only [P.gain_le i]

def Q (P : Plan d) := P.atRates (midRates P)

lemma gain (P : Plan d) : (Q P).gain = P.gain / 2 := rfl

lemma mid_le (P : Plan d) (i : Fin d) : mid P i ≤ P.ρ i - (Q P).gain := by
  rw [gain, mid]
  price only [P.gain_le i]

lemma cost (P : Plan d) (i : Letter d) : P.cost i ≤ (Q P).cost i := by
  cases i with
  | inl i => exact le_refl _
  | inr i =>
    change -P.ρ i ≤ -mid P i
    price only [mid_le P i, (Q P).gain_pos]

section
variable (P) [Cur]

def wt (ξ : X d) (i : Fin d) := P.L ξ ^ (-mid P i)
def arg (ζ ξ : X d) : X d := fun i => wt P ξ i * (ζ i - ξ i)
def patch (ξ : X d) := boxX ξ (wt P ξ)

variable {P} {u ξ : X d}

lemma Lpos (hR : 1 ≤ P.R) (ξ : X d) : 0 < P.L ξ :=
  brR_pos (zero_lt_one.trans_le hR) ξ

lemma wt_pos (hR : 1 ≤ P.R) (ξ : X d) (i) : 0 < wt P ξ i :=
  Real.rpow_pos_of_pos (Lpos hR ξ) _

lemma mem (hR : 1 ≤ P.R) :
    u ∈ patch P ξ ↔ ∀ i, |arg P u ξ i| ≤ 1 / 2 :=
  mem_boxX (wt_pos hR ξ)

lemma supp {v : Phase d} (h : win P u v ≠ 0) (i) :
    |arg P u v.2 i| ≤ 1 / 4 := by
  refine packet_supp (fun he => h ?_) i
  change (↑(P.L v.2 ^ α P * packet (arg P u v.2)) : ℂ) = 0
  simp [he]

lemma wt_diff (hR : 1 ≤ P.R) (i) : ContDiff ℝ ∞ (fun ξ => wt P ξ i) :=
  diff_weight (zero_lt_one.trans_le hR) _

lemma supp_near (hR : 1 ≤ P.R) (v : Phase d) :
    ∀ᶠ w in 𝓝 v, ∀ y ∉ patch P v.2, win P y w = 0 := by
  have hh := boxX_near (t := v) (p := Prod.snd) (c := fun w => wt P w.2)
    (fun i => by fun_prop)
    (fun i => ((wt_diff hR i).continuous.comp continuous_snd).continuousAt)
    (wt_pos hR _)
  filter_upwards [hh] with w hw y hy
  exact not_ne_iff.mp fun hn => hy (hw y (supp hn))

lemma win_diff (hR : 1 ≤ P.R) :
    ContDiff ℝ ∞ (Function.uncurry (win P)) := by
  change ContDiff ℝ ∞ (fun p : X d × Phase d =>
    Complex.ofRealCLM (P.L p.2.2 ^ α P * packet (arg P p.1 p.2.2)))
  refine Complex.ofRealCLM.contDiff.comp (ContDiff.mul ?_ (packet_diff.comp ?_))
  · exact (diff_weight (zero_lt_one.trans_le hR) (α P)).comp
      (contDiff_snd.comp contDiff_snd)
  · refine contDiff_pi.mpr fun i =>
      ((wt_diff hR i).comp (contDiff_snd.comp contDiff_snd)).mul ?_
    change ContDiff ℝ ∞ (fun p : X d × Phase d => p.1 i - p.2.2 i)
    fun_prop

lemma prod_wt (hR : 1 ≤ P.R) (u : X d) :
    (∏ i, wt P u i) = P.L u ^ (α P + α P) := by
  unfold wt α
  rw [← Real.rpow_sum_of_pos (Lpos hR u), Finset.sum_neg_distrib, add_halves]

end

lemma arg_bound (h : Ev (ζ ∈ patch P z.2)) :
    Ev (∀ i, |arg P ζ z.2 i| ≤ 1 / 2) := by
  evt [h, P.one_le_R] with hh hR
  exact (mem hR).mp hh

lemma win_S (P : Plan d) (ζ : ℋ (X d)) :
    (Q P).S (α P) 1 (win P ζ) := by
  refine ⟨Ev.all (fun _ _ _ => rfl), fun z => ?_⟩
  by_cases h : Ev (ζ ∈ patch P z.2)
  · have ha : P.g.Sym ⊤ (fun v => arg P ζ v.2) z ((Q P).cap z.2) 1 := by
      refine Sym.pi fun i => ?_
      exact jet_arg (cost P) (i := .inr i) (p := ζ i) ((arg_bound h).mono fun hh => hh i)
    have hp := jet_post ha ((arg_bound h).mono fun hh =>
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hh) packet_diff
    refine (((jet_weight P z (cost P) (α P)).mul hp).clm Complex.ofRealCLM).mono ?_
    exact Dom.refl.congr (Ev.all (mul_comm ..))
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr h, P.one_le_R] with hh hR
    exact (supp_near hR z).mono fun _ hv => hv ζ hh

section Moments

-- Avoid the sequence variables here; everything exact at a single index.

variable [Cur] (hR : 1 ≤ P.R)
include hR

lemma win_cont (v : Phase d) : Continuous (fun y => win P y v) :=
  ((win_diff hR).continuous.comp (continuous_id.prodMk (continuous_const (y := v))) :)

lemma win_reg (y : X d) : Differentiable ℝ (win P y) :=
  (((win_diff hR).differentiable (by simp)).comp
    (by fun_prop : Differentiable ℝ (fun v : Phase d => (y, v))) :)

lemma dv_cont (i : Fin d) (v : Phase d) : Continuous (fun y => dv i (win P y) v) := by
  let f := pd (Sum.inr (Sum.inr i)) (Function.uncurry (win P))
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun _ =>
    (CAt.pd (win_diff hR).contDiffAt _ (l := ⊤) le_top).continuousAt
  refine (hf.comp (continuous_id.prodMk (continuous_const (y := v)))).congr ?_
  exact fun y => (pds_right (x := v) (y := y) [Sum.inr i]
    (CAt.lower (win_diff hR).contDiffAt le_top)).symm

lemma win_integrable (v : Phase d) {f : X d → ℂ} (hc : Continuous f)
    (h : ∀ y, win P y v = 0 → f y = 0) : Integrable f := by
  apply hc.integrable_of_hasCompactSupport
  refine .of_support_subset_isCompact (boxX_compact v.2 (wt P v.2)) (fun y hy => ?_)
  by_contra hn
  exact hy (h y ((supp_near hR v).self_of_nhds y hn))

lemma win_mass (v : Phase d) :
    HasIntegral volume (fun y => win P y v ^ 2) 1 := by
  refine ⟨win_integrable hR v ((win_cont hR v).pow 2) (by simp), ?_⟩
  have he := dilation_int (f := fun x => packet x ^ 2) v.2 (dilX_det (wt P v.2))
    (Finset.prod_pos fun i _ => wt_pos hR _ i) (packet_diff.continuous.pow 2)
  rw [packet_norm, prod_wt hR, Real.rpow_add (Lpos hR _)] at he
  rw [← Complex.ofReal_one, ← he, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (↑(P.L v.2 ^ α P * packet (arg P y v.2)) : ℂ) ^ 2 =
    ↑(P.L v.2 ^ α P * P.L v.2 ^ α P * packet (arg P y v.2) ^ 2)
  push_cast
  ring

lemma win_odd (v : Phase d) (i : Fin d) :
    HasIntegral volume (fun y => win P y v ^ 2 * ↑(y i - v.2 i)) 0 := by
  let f (y : X d) := win P y v ^ 2 * ↑(y i - v.2 i)
  refine ⟨win_integrable hR v (((win_cont hR v).pow 2).mul (by fun_prop)) (by intros; simp [*]), ?_⟩
  have he (y : X d) : f (v.2 + v.2 - y) = -f y := by
    have h₁ : arg P (v.2 + v.2 - y) v.2 = -arg P y v.2 := by
      ext; simp [arg]; ring
    have h₂ : win P (v.2 + v.2 - y) v = win P y v := by
      change (↑(P.L v.2 ^ α P * packet (arg P _ v.2)) : ℂ) = _
      rw [h₁, packet_even]; rfl
    simp only [f, h₂, Pi.sub_apply, Pi.add_apply]
    push_cast
    ring
  have hh := integral_sub_left_eq_self f volume (v.2 + v.2)
  simp_rw [he, integral_neg] at hh
  exact neg_eq_self.mp hh

lemma win_dv (v : Phase d) (i : Fin d) :
    HasIntegral volume (fun y => dv i (win P y) v * win P y v) 0 := by
  have hj : IntJet 1 volume (fun v y => win P y v ^ 2) v := by
    refine intJet_compact_support (boxX_compact v.2 (wt P v.2)) (fun y _ => ?_) ?_
    · exact CAt.lower
        (((win_diff hR).comp (contDiff_snd.prodMk contDiff_fst)).pow 2).contDiffAt le_top
    · filter_upwards [supp_near hR v] with w hw y hy
      by_contra hn
      exact hy (by simp [hw y hn])
  refine ⟨win_integrable hR v ((dv_cont hR i v).mul (win_cont hR v)) (by intros; simp [*]), ?_⟩
  have hh := hj.pds [.inr i] (by simp)
  have he (y : X d) :
      pd (.inr i) (fun w => win P y w ^ 2) v = 2 * (dv i (win P y) v * win P y v) := by
    simp_rw [pow_two]
    rw [pd_mul _ (win_reg hR y v) (win_reg hR y v)]
    unfold dv
    ring
  simp_rw [pds_cons, pds_nil, fun w => (win_mass hR w).eq, he, integral_const_mul, pd_const] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by norm_num)

end Moments

/-! ### Expansion of the sampled factor (`snap`)

* The displacement is small in the original metric (`jet_step`):
  this is how we estimate Taylor remainders (`jet_taylor`).
* Estimates for sampled symbol, zeroth-, first-Taylor remainders respectively
  in `snap_S`, `snap_diff_S`, `snap_err_S`. Always multiplied by window so
  only need estimates locally on a patch at each frequency (`patch_S`).
-/

section Sampling

/-- Displacement for sampling at ζ. -/
def step (ζ : X d) (v : Phase d) : Phase d := (0, ζ - v.2)

lemma jet_step (h : Ev (ζ ∈ patch P z.2)) (i : Letter d) :
    P.g.Sym ⊤ (fun v => Axes.coord i (step ζ v)) z ((Q P).cap z.2)
      (P.L z.2 ^ (-P.cost i - (Q P).gain)) := by
  cases i with
  | inl _ => exact Sym.zero
  | inr i =>
    refine (jet_shift (P := P) (e := (Q P).cost) (i := .inr i) (p := ζ i)
      ((arg_bound h).mono fun hh => hh i)).mono ?_
    change P.g.Dom (P.L z.2 ^ (- -mid P i)) (P.L z.2 ^ (- -P.ρ i - (Q P).gain))
    dominance only [P.one_le_L z.2, mid_le P i]

/-- Uniform jet estimate along the sampling segment. -/
lemma jet_segment (ha : P.S m s a) (h : Ev (ζ ∈ patch P z.2)) {t : ℋ ℝ}
    (ht : Ev (t ∈ Icc 0 1)) :
    P.g.Sym ⊤ (fun v => a (v + t • step ζ v)) z ((Q P).cap z.2)
      (s * P.L z.2 ^ m) := by
  have hg := (Q P).gain_pos
  have hp := P.one_le_L z.2
  have ht' : P.g.Dom t 1 := .of_le (ht.mono fun hh => by price only [hh.1, hh.2])
  have hm (i) := (Sym.const ht').mul (jet_step h i)
  refine Sym.comp (f := fun v => v + t • step ζ v)
    (jet_near_freq ha (sub_lt_self 1 hg) ?_) (Fits.of_coord ?_)
  · intro i
    change P.g.Dom (z.2 i + _ - z.2 i) _
    simp only [add_sub_cancel_left]
    refine (hm (.inr i)).val.trans ?_
    dominance only [hp, P.cost_lb (.inr i)]
  · intro i
    refine ⟨P.L z.2 ^ (-P.cost i), ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      refine (Drift.coord_self i ?_).add ((hm i).drift.mono ?_)
      · change P.g.Dom (1 : ℋ ℝ) (_ * P.L z.2 ^ (Q P).cost i)
        dominance only [hp, cost P i]
      · dominance only [hp, hg]
    · unfold Plan.cap
      dominance only [hp]

lemma jet_step_prod (h : Ev (ζ ∈ patch P z.2)) {n : ℕ} (w : Fin n → Letter d) :
    P.g.Sym ⊤ (fun v => ∏ j, Axes.coord (w j) (step ζ v)) z ((Q P).cap z.2)
      (P.L z.2 ^ (-P.deg (List.ofFn w) - n * (Q P).gain)) := by
  induction n with
  | zero =>
    simpa using (Sym.const (Dom.refl (a := 1)))
  | succ n ih =>
    simp only [Fin.prod_univ_succ, List.ofFn_succ, Rates.deg_cons]
    refine ((jet_step h (w 0)).mul (ih (fun i => w i.succ))).mono ?_
    dominance only [P.L_pos z.2]

lemma jet_taylor (ha : P.S m s a) (h : Ev (ζ ∈ patch P z.2)) (n : ℕ) :
    P.g.Sym ⊤
      (fun v => a (v + step ζ v) - (tape n a v).evalAt v (v + step ζ v))
      z ((Q P).cap z.2) (s * P.L z.2 ^ (m - (n + 1) * (Q P).gain)) := by
  refine sym_taylor_terms (f := fun _ => a) (b := id) ?_
    (fun _ _ => Ev.all contDiffAt_id)
    (fun _ _ => Ev.all (contDiffAt_const.prodMk (contDiffAt_const.sub contDiffAt_snd))) ?_
  · intro t _
    simp only [top_add]
    exact UCAt.comp (f := Prod.snd) (ha.jet _).uc (fun _ _ => Ev.all contDiffAt_snd)
  · intro t ht w
    refine ((jet_step_prod h w).smul (jet_segment (ha.pds _) h ht)).mono ?_
    push_cast
    dominance! only [P.L_pos z.2]

def linearTerm (a : Symb d) (y : X d) : Symb d :=
  fun v => ∑ i, ↑(y i - v.2 i) * dv i a v

lemma eval_zero (a : Symb d) (v w : Phase d) :
    (tape 0 a v).evalAt v w = a v := by
  rw [Tape.evalAt, Tape.eval, Fin.sum_univ_one]
  exact HTape.eval_zero_degree ((tape 0 a v).part (Nat.le_refl _)) _ Fin.elim0

lemma eval_one (a : Symb d) (v : Phase d) (y : X d) :
    (tape 1 a v).evalAt v (v + step y v) = a v + linearTerm a y v := by
  rw [Tape.evalAt, Tape.eval, Fin.sum_univ_two, add_sub_cancel_left]
  congr 1
  · exact HTape.eval_zero_degree ((tape 1 a v).part (Nat.zero_le _)) _ Fin.elim0
  · change ((tape 1 a v).part (Nat.le_refl (0 + 1))).eval _ = _
    rw [HTape.eval_succ, Fintype.sum_sum_type]
    have he (i) : Axes.repr _ (step y v) (.inl i) = 0 := rfl
    simp only [he, zero_smul, Finset.sum_const_zero, zero_add, Nat.cast_zero, inv_one, one_smul,
      HTape.eval_zero_degree _ _ Fin.elim0]
    rfl

lemma step_add (y : X d) (v : Phase d) : v + step y v = (v.1, y) := by
  apply Prod.ext <;> simp [step]

lemma patch_S (hp : Ev (∀ ξ, Per fun x => a (x, ξ)))
    (h : ∀ z : ℋ (Phase d), Ev (ζ ∈ patch P z.2) →
      P.g.Sym ⊤ a z ((Q P).cap z.2) (s * P.L z.2 ^ m)) :
    (Q P).S (m + α P) s (a * win P ζ) := by
  refine ⟨?_, fun z => ?_⟩
  · evt [hp]
    exact fun ξ => (hp ξ).mul (fun _ _ => rfl)
  by_cases hb : Ev (ζ ∈ patch P z.2)
  · refine ((h z hb).mul ((win_S P ζ).jet z)).mono ?_
    change P.g.Dom (_ * (1 * P.L z.2 ^ _)) (s * P.L z.2 ^ _)
    dominance only [P.L_pos z.2]
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hb, P.one_le_R] with hh hR
    filter_upwards [supp_near hR z] with v hv
    simp [hv ζ hh]

lemma snap_S (ha : P.S m s a) (ζ : ℋ (X d)) :
    (Q P).S (m + α P) s (snap P a ζ) := by
  apply patch_S (a := fun v => a (v.1, ζ)) (ha.per.mono fun hp _ => hp ζ)
  intro z hz
  simpa only [one_smul, step_add] using jet_segment ha hz (t := 1) (Ev.all (by simp))

lemma snap_diff_S (ha : P.S m s a) (ζ : ℋ (X d)) :
    (Q P).S (m - (Q P).gain + α P) s (snap P a ζ - a * win P ζ) := by
  refine (patch_S (ζ := ζ) (a := fun v => a (v.1, ζ) - a v) ?_ ?_).congr (Ev.all ?_)
  · exact ha.per.mono fun hp ξ => (hp ζ).sub (hp ξ)
  · intro z hz
    simpa only [eval_zero, step_add, Nat.cast_zero, zero_add, one_mul] using jet_taylor ha hz 0
  · exact funext fun _ => sub_mul ..

lemma snap_err_S (ha : P.S m s a) (ζ : ℋ (X d)) :
    (Q P).S (m - P.gain + α P) s (snap P a ζ - (a + linearTerm a ζ) * win P ζ) := by
  refine (patch_S (ζ := ζ) (a := fun v => a (v.1, ζ) - (a v + linearTerm a ζ v)) ?_ ?_).congr
    (Ev.all (funext fun _ => sub_mul ..))
  · have hd : Ev (∀ i ξ, Per fun x => dv i a (x, ξ)) := ev_all.mpr fun i => (ha.dv i).per
    evt [ha.per, hd] with hp hd
    refine fun ξ => (hp ζ).sub ((hp ξ).add (fun _ _ => ?_))
    unfold Per at hd
    simp [linearTerm, hd]
  · intro z hz
    have hh := jet_taylor ha hz 1
    simp_rw [eval_one, step_add] at hh
    rwa [show (↑(1 : ℕ) + 1) * (Q P).gain = P.gain by rw [gain]; push_cast; ring] at hh

end Sampling

/-! ### Subtract off terms which will integrate to given symbol -/

section Density

variable [Cur]

/-- Terms through first order in the Wick density. -/
def leading (P : Plan d) (a : Symb d) (y : X d) : Symb d := fun v =>
  (win P y v) ^ 2 * (a v + linearTerm a y v) +
  -Complex.I * ∑ i, dv i (win P y) v * win P y v * dx i a v

def err (P : Plan d) (a : Symb d) (y : X d) : Symb d :=
  wickDensity P y a - leading P a y

variable (hR : 1 ≤ P.R) (b : Symb d)

lemma err_supp (v : Phase d) (y : X d) (h : win P y v = 0) : err P b y v = 0 := by
  simp [err, leading, h, density_support b y v h]

include hR

lemma leading_cont (v : Phase d) : Continuous (fun y => leading P b y v) := by
  refine (((win_cont hR v).pow 2).mul (continuous_const.add ?_)).add ?_
  · unfold linearTerm
    fun_prop
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((dv_cont hR i v).mul (win_cont hR v)).mul continuous_const)

lemma leading_int (v : Phase d) :
    HasIntegral volume (fun y => leading P b y v) (b v) := by
  have h₀ := integral_right (win_mass hR v) (b v)
  have h₁ := HasIntegral.sum (s := Finset.univ)
    (fun i _ => integral_right (win_odd hR v i) (dv i b v))
  have h₂ := integral_left (HasIntegral.sum (s := Finset.univ)
    (fun i _ => integral_right (win_dv hR v i) (dx i b v))) (-Complex.I)
  simpa [leading, linearTerm, mul_add, Finset.mul_sum, mul_assoc] using (h₀.add h₁).add h₂

lemma dx_win (v : Phase d) (y : X d) (i) : dx i (win P y) v = 0 := by
  have hr : CAt ⊤ (win P y) v := ((win_diff hR).comp
    (contDiff_const.prodMk contDiff_id)).contDiffAt
  exact (pds_left [i] (CAt.lower hr le_top)).symm.trans (pd_const i (x := v.1) (win P y v))

lemma term_diff (hb : Differentiable ℝ b) (y : X d)
    {c : Symb d} (hc : Differentiable ℝ c) (v : Phase d) :
    compTerm 0 1 (win P y) (c - b * win P y) v =
      compTerm 0 1 (win P y) c v -
        -Complex.I * ∑ i, dv i (win P y) v * win P y v * dx i b v := by
  have he (i : Fin d) :
      dx i (c - b * win P y) v = dx i c v - win P y v * dx i b v := by
    calc
      _ = dx i c v - dx i (b * win P y) v :=
        pd_sub _ (hc v) ((hb v).mul (win_reg hR y v))
      _ = dx i c v - (dx i b v * win P y v + b v * dx i (win P y) v) :=
        congrArg _ (pd_mul _ (hb v) (win_reg hR y v))
      _ = _ := by rw [dx_win hR]; ring
  simp [compTerm, he, mul_sub, Finset.sum_sub_distrib, mul_assoc]

/-- Combine Taylor sampling with composition: three ways to get at least
order-two error (two composition steps; one composition + one Taylor;
two Taylor). -/
lemma err_split (hb : Differentiable ℝ b) (y : X d) (hc : Differentiable ℝ (snap P b y)) :
    compRem 0 2 (win P y) (snap P b y) +
      compTerm 0 1 (win P y) (snap P b y - b * win P y) +
      win P y * (snap P b y - (b + linearTerm b y) * win P y) =
    err P b y := by
  have he : wickDensity P y b = comp 0 (win P y) (snap P b y) := rfl
  have h₀ : compTerm 0 0 (win P y) (snap P b y) = win P y * snap P b y := rfl
  funext v
  simp only [compRem, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, err, he, h₀,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, term_diff hR b hb y hc, leading]
  ring

end Density

/-- Hence the error estimate for the integrand by symbolic calculus. -/
lemma err_S (ha : P.S m s a) (ζ : ℋ (X d)) :
    (Q P).S (m - P.gain + (α P + α P)) s (err P a ζ) := by
  have hw := win_S P ζ
  have hs := snap_S ha ζ
  have hx := hw.compRem hs 0 2
  have hy := hw.compTerm (snap_diff_S ha ζ) 0 1
  have hz := hw.mul (snap_err_S ha ζ)
  have hm : (Q P).g.Dom (1 * s) s := by dominance only
  refine (((hx.mono ?_ hm).add (hy.mono ?_ hm)).add (hz.mono ?_ hm)).congr ?_
  · price only [gain P]
  · price only [gain P]
  · price only
  evt [ha.diff le_top, hs.diff le_top, P.one_le_R] with ha' hs' hR
  exact err_split hR _ ha' _ hs'

lemma density_cont (ha : P.S m s a) :
    Ev (Continuous (Function.uncurry fun y => wickDensity P y a)) := by
  refine comp_joint (a := win P) (b := snap P a) 0 (win_S P) (snap_S ha) ?_ ?_
  · exact P.one_le_R.mono fun h => (win_diff h).continuous
  · evt [ha.diff le_top, P.one_le_R] with hd hR
    exact (hd.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).mul
      (win_diff hR).continuous

/-- `wick` agrees to principal order: integrate the `err_S` estimate. -/
lemma wick_S (ha : P.S m s a) :
    (Q P).S (m - P.gain) s (wick P a - a) := by
  have hc := density_cont ha
  suffices hh : (Q P).S (m - P.gain) s (fun z => ∫ y, err P a y z) by
    refine hh.congr ?_
    evt [hc, P.one_le_R] with hc hR
    funext z
    exact ((win_integrable hR z (hc.comp (continuous_id.prodMk continuous_const))
      (fun y hy => density_support a y z hy)).hasIntegral.sub (leading_int hR a z)).eq
  constructor
  · have hp : Ev (∀ y ξ, Per fun x => err P a y (x, ξ)) :=
      Ev.forall_iff.mpr fun y => (err_S ha y).per
    evt [hp]
    intro ξ x k
    exact integral_congr_ae (Eventually.of_forall fun y => hp y ξ x k)
  intro z
  refine (jet_integral_L (Q P) _ (K := patch P z.2) (Ev.all fun [_] => boxX_compact ..)
    ?_ ?_ (fun v y _ => (err_S ha y).jet v)).mono ?_
  · evt [P.one_le_R] with hR
    filter_upwards [supp_near hR z] with v hv y hy
    exact err_supp _ _ _ (hv y hy)
  · evt [hc, P.one_le_R] with hc hR
    exact fun v => (hc.comp (continuous_id.prodMk continuous_const)).sub (leading_cont hR a v)
  · refine Dom.refl.congr_right ?_
    evt [P.one_le_R] with hR
    rw [patch, boxX_vol _ (wt_pos hR _), prod_wt hR]
    rw [show (Q P).L = P.L from rfl, Real.rpow_add (Lpos hR _) (m - _) _]
    have hne := (Real.rpow_pos_of_pos (Lpos hR z.2) (α P + α P)).ne'
    rw [← mul_assoc s, mul_left_comm, inv_mul_cancel₀ hne, mul_one]

lemma grid_identity (ha : P.S m s a) :
    Ev (∀ k l, HasIntegral volume (fun ζ => grid P ζ a k l)
      (kernel 0 (wick P a) k l)) := by
  have he : Ev (∀ ζ, kernel 0 (wickDensity P ζ a) = grid P ζ a) :=
    Ev.forall_iff.mpr fun ζ => density_kernel (win_S P ζ) (snap_S ha ζ)
  evt [density_cont ha, he, P.one_le_R] with hc he hR
  intro k l
  refine wick_grid k l hc (S := patch P (lat l)) (boxX_compact ..) ?_ (fun ζ => by rw [he])
  exact fun ζ hz x => density_support _ _ _ ((supp_near hR _).self_of_nhds ζ hz)

end Wick

set_option backward.isDefEq.respectTransparency.types false in
/-- A left symbol with nonnegative real part may be corrected at the one-pair
error order so that its quantization has nonnegative real part.
Error symbol estimates may use worse derivative rates. -/
public lemma positiveQuant {P : Plan d} {ι : Type} [Fintype ι]
    {a : ℋ (MS d ι ι)} {m : ℝ} {s : ℋ ℝ} (ha : P.S m s a) (h : Ev (∀ z, acc (a z))) :
    ∃ (b : ℋ (MS d ι ι)) (r : Rates d), (∀ i, P.cost i ≤ r.cost i) ∧
      (P.atRates r).S (m - P.gain) s (b - a) ∧
      Ev (∀ u, (Vec d P.R ι).Has (m / 2) u →
        0 ≤ ((Vec d P.R ι).pair u (opM 0 b u)).re) := by
  let r := Wick.midRates P
  have hr : ∀ i, P.cost i ≤ r.cost i := Wick.cost P
  let b : ℋ (MS d ι ι) := wickM P a
  have he : (P.atRates r).S (m - P.gain) s (b - a) :=
    S.of_entry (fun i j => Wick.wick_S (ha.entry i j))
  refine ⟨b, r, hr, he, ?_⟩
  have hb : (P.atRates r).S m s b :=
    ((he.order (sub_le_self _ P.gain_pos.le)).add (ha.atRates hr)).congr
      (Ev.all (sub_add_cancel ..))
  obtain ⟨_, _, hop⟩ := hb.opM_bound 0 (m / 2)
  evt [hop, h, ev_all.mpr fun i => ev_all.mpr fun j => Wick.grid_identity (ha.entry i j),
    ev_all.mpr fun i => ev_all.mpr fun j => (ha.entry i j).diff le_top] with hop h hgrid hd
  rw [show m / 2 - m = -(m / 2) by ring] at hop
  intro u hu
  refine op_nonneg hop ?_ hu
  rw [opM_mat]
  exact pos_integral (I := ι × Z d)
    (fun k l => hgrid k.1 l.1 k.2 l.2)
    (fun ζ => pos_grid (P := P)
      (fun i j => (hd i j).continuous.comp (continuous_id.prodMk continuous_const))
      (fun x => h (x, ζ)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl
