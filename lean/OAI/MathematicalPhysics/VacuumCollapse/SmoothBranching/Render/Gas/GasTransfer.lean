module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Covariance of gas transport and stress

We prove covariance of the Liouville operator between sliced charts for
conformal chart changes, including orientation reversal. The full covector
form of Hamilton's equations along a curve is useful also for nonsliced
charts (e.g. the product metrics in spherical symmetry).

We also compute the momentum change Jacobian and prove covariance of
stress, using radial integration in momentum for compatibility with
our cutoff conventions. This supports the brightness approach of V.C1.
See `TransferAt.transport_liouville` and `Transfer.tensor_cross`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar MeasureTheory

section
open SmoothBranching.Extensions
open scoped RealArith

/-! ## Full Hamilton equations -/

/-- Full covector Hamilton equations at a point of a curve, with scale `a`.
For null covectors this is a conformally invariant condition with the scale
transforming by the metric factor. We write the momentum RHS equivalently
using derivatives of the metric itself. -/
structure HamAt (g : Met) (X k : ℝ → V 4) (a t : ℝ) : Prop where
  dx : HasDerivAt X (a • ((g (X t))⁻¹ *ᵥ k t)) t
  dk (w : V 4) :
    HasDerivAt (fun s => k s ⬝ᵥ w)
      (a / 2 * bil (fderiv ℝ g (X t) w)
        ((g (X t))⁻¹ *ᵥ k t) ((g (X t))⁻¹ *ᵥ k t)) t

variable {g h : Met} {X k l : ℝ → V 4} {a t : ℝ}
variable {G A H : Mat 4 4} {r : ℝ}

theorem push_raise (hd : A.det ≠ 0) (hr : r ≠ 0) (he : pull G A = r • H) (k : V 4) :
    A *ᵥ H⁻¹ *ᵥ Aᵀ *ᵥ k = r • (G⁻¹ *ᵥ k) := by
  rw [← raise_pull G hd, he, mat_inv_real_smul, smul_mulVec, mulVec_smul, smul_inv_smul₀ hr]

namespace HamAt

theorem sign {σ : ℝ} (h : HamAt g X k a t) (hs : σ*σ = 1) :
    HamAt g X (fun s => σ • k s) (a*σ) t where
  dx := by rw [mulVec_smul, smul_smul, _root_.mul_assoc, hs, mul_one]; exact h.dx
  dk w := by
    simp only [smul_dotProduct, smul_eq_mul, mulVec_smul, bil_smul_smul]
    refine ((h.dk w).const_mul σ).congr_deriv ?_
    rw [show σ^2=1 by rwa [sq]]
    rarith

private theorem dFrame {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {X : ℝ → E} {u : E}
    (hf : ContDiffAt ℝ 2 f (X t)) (hx : HasDerivAt X u t) (w : E) :
    HasDerivAt (fun s => fderiv ℝ f (X s) w) (fderiv ℝ (fderiv ℝ f) (X t) u w) t := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) (X t) := hf.fderiv_right (by norm_num)
  exact ((pathDiff hd.differentiableAt_one hx).clm_apply (hasDerivAt_const t w)).congr_deriv
    (by rw [map_zero, add_zero])

section

variable {f : V 4 → V 4} {Ω : V 4 → ℝ} {x : V 4}

private theorem link
    (hf : ContDiffAt ℝ 2 f x)
    (ho : DifferentiableAt ℝ Ω x)
    (hr : Ω x ≠ 0)
    (hg : DifferentiableAt ℝ g (f x))
    (hh : DifferentiableAt ℝ h x)
    (hl : Lorentz (g (f x)))
    (hp : ∀ᶠ y in 𝓝 x, pull (g (f y)) (jacmat f y) = Ω y • h y)
    {u k : V 4} (hn : bil (h x) u u = 0)
    (he : fderiv ℝ f x u = Ω x • ((g (f x))⁻¹ *ᵥ k))
    (w : V 4) :
    bil (fderiv ℝ h x w) u u =
      Ω x * bil (fderiv ℝ g (f x) (fderiv ℝ f x w))
          ((g (f x))⁻¹ *ᵥ k) ((g (f x))⁻¹ *ᵥ k) +
        2 * (k ⬝ᵥ fderiv ℝ (fderiv ℝ f) x w u) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve x w
  have ds := (pathDiff ho hc).mul ((pathDiff hh hc).bil (hasDerivAt_const 0 u)
    (hasDerivAt_const 0 u))
  have df := pathDiff (hf.differentiableAt (by decide)) hc
  have dj := dFrame hf hc u
  have hc' := ((pathDiff hg df).bil dj dj)
  have eq := ds.unique (hc'.congr_of_eventuallyEq
    ((hc.continuousAt.eventually hp).mono fun s hs => by
      show Ω (c s) * bil (h (c s)) u u = _
      rw [← smul_bil, ← hs, bil_pull, jacmat_mulVec]))
  rw [hn, bil_zero_left, bil_zero_right, he, bil_smul_smul, bil_smul_right,
    bil_smul_left, bil_comm hl.isSymm _ ((g _)⁻¹ *ᵥ k), hl.bil_raise_left] at eq
  apply mul_left_cancel₀ hr
  rarith [eq]

/-- Null covector Hamilton equations transfer from a (not necessarily sliced)
chart to ambient coordinates, with the metric scaling. -/
theorem map
    (ht : HamAt h X l a t)
    (hn : bil (h (X t)) ((h (X t))⁻¹ *ᵥ l t) ((h (X t))⁻¹ *ᵥ l t) = 0)
    (hf : ContDiffAt ℝ 2 f (X t))
    (ho : DifferentiableAt ℝ Ω (X t))
    (hr : Ω (X t) ≠ 0)
    (hg : DifferentiableAt ℝ g (f (X t)))
    (hh : DifferentiableAt ℝ h (X t))
    (hl : Lorentz (g (f (X t))))
    (hd : (jacmat f (X t)).det ≠ 0)
    (hp : ∀ᶠ y in 𝓝 (X t), pull (g (f y)) (jacmat f y) = Ω y • h y)
    (hk : DifferentiableAt ℝ k t)
    (he : ∀ᶠ s in 𝓝 t, (jacmat f (X s))ᵀ *ᵥ k s = l s) :
    HamAt g (fun s => f (X s)) k (a * Ω (X t)) t := by
  have e := push_raise hd hr hp.self_of_nhds (k t)
  rw [he.self_of_nhds, jacmat_mulVec] at e
  constructor
  · have dy := pathDiff (hf.differentiableAt (by decide)) ht.dx
    rwa [map_smul, e, smul_smul] at dy
  intro v
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_det_ne.mpr hd v
  rw [jacmat_mulVec]
  -- Differentiate the pairing with the pushforward vector.
  have dj := hk.hasDerivAt.dotProduct (dFrame hf ht.dx w)
  have eq := (ht.dk w).unique (dj.congr_of_eventuallyEq
    (he.mono fun s hs => by
      beta_reduce
      rw [← hs, transpose_mulVec_dot, jacmat_mulVec]))
  rw [link hf ho hr hg hh hl hp hn e w, map_smul, _root_.smul_apply,
    dotProduct_smul, smul_eq_mul, (hf.isSymmSndFDerivAt (by simp)).eq w] at eq
  refine (hk.hasDerivAt.dotProduct (hasDerivAt_const _ _)).congr_deriv ?_
  rw [dotProduct_zero]
  rarith [eq]

end

end HamAt

/-! ## Sliced equations -/

variable {x : V 4} {p : V 3}

theorem push_dot (hg : DifferentiableAt ℝ g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hp : p ≠ 0) (v : V 4) :
    pushCov g x p ⬝ᵥ v = -hamVar (g x) p (fderiv ℝ g x v) := by
  rw [pushCov, neg_dotProduct, grad_dot, fderiv_ham_apply hg (differentiableAt_const p) hs hp,
    fderiv_const_apply, _root_.zero_apply, zero_dotProduct, add_zero]

theorem push_dot_eq (hg : DifferentiableAt ℝ g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hp : p ≠ 0) (v : V 4) (a : ℝ) :
    (a * aff (g x) p) * (pushCov g x p ⬝ᵥ v) =
      a/2 * bil (fderiv ℝ g x v) ((g x)⁻¹ *ᵥ wav (g x) p) ((g x)⁻¹ *ᵥ wav (g x) p) := by
  rw [push_dot hg hs hp, hamVar, raise_wav hs.self_of_nhds hp, bil_smul_smul]
  rarith

variable {P : ℝ → V 3}

theorem hasDeriv_wav (hg : DifferentiableAt ℝ g (X t))
    (hs : ∀ᶠ y in 𝓝 (X t), Sliced (g y)) (hp : P t ≠ 0)
    (hx : HasDerivAt X (tang (g (X t)) (P t)) t)
    (hd : HasDerivAt P (force g (X t) (P t)) t) :
    HasDerivAt (fun s => wav (g (X s)) (P s)) (pushCov g (X t) (P t)) t := by
  have dh := deriv_ham (pathDiff hg hx) hd (hx.continuousAt.eventually hs) hp
  refine (dh.neg.tx hd).congr_deriv ?_
  rw [← neg_eq_iff_eq_neg.mpr (push_dot hg hs hp _), tang, dot_tx,
    ← sp_pushCov, mul_one, neg_add, neg_neg, add_neg_cancel_right, tx_sp]

theorem ham_ray (hg : DifferentiableAt ℝ g (X t))
    (hs : ∀ᶠ y in 𝓝 (X t), Sliced (g y)) (hp : P t ≠ 0)
    (hx : HasDerivAt X (tang (g (X t)) (P t)) t)
    (hd : HasDerivAt P (force g (X t) (P t)) t) :
    HamAt g X (fun s => wav (g (X s)) (P s)) (aff (g (X t)) (P t))⁻¹ t := by
  have hn := (aff_neg hs.self_of_nhds hp).ne
  constructor
  · rwa [raise_wav hs.self_of_nhds hp, inv_smul_smul₀ hn]
  intro v
  refine ((hasDeriv_wav hg hs hp hx hd).dotProduct (hasDerivAt_const _ _)).congr_deriv ?_
  rw [dotProduct_zero, add_zero, ← push_dot_eq hg hs hp, inv_mul_cancel₀ hn, one_mul]

namespace HamAt

variable (ht : HamAt g X k a t)
    (hg : DifferentiableAt ℝ g (X t))
    (hs : ∀ᶠ y in 𝓝 (X t), Sliced (g y)) (hp : p ≠ 0)
    (he : k t = wav (g (X t)) p)
include ht hs hp he

theorem tangent :
    HasDerivAt X ((a * aff (g (X t)) p) • tang (g (X t)) p) t := by
  rw [mul_smul, ← raise_wav hs.self_of_nhds hp, ← he]
  exact ht.dx

include hg

theorem dk_ray :
    HasDerivAt k ((a * aff (g (X t)) p) • pushCov g (X t) p) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have h := ht.dk (Pi.single i 1)
  rw [he, ← push_dot_eq hg hs hp] at h
  simpa using h

theorem force_ray :
    HasDerivAt (fun s => sp (k s)) ((a * aff (g (X t)) p) • force g (X t) p) t := by
  rw [← sp_pushCov, ← sp_smul]
  exact (ht.dk_ray hg hs hp he).sp

end HamAt

variable {B : V 4 → V 3 → ℝ}

theorem path_liouville (hd : DifferentiableAt ℝ (Function.uncurry B) (X t, P t))
    (hx : HasDerivAt X (a • tang (g (X t)) (P t)) t)
    (hp : HasDerivAt P (a • force g (X t) (P t)) t) :
    HasDerivAt (fun s => B (X s) (P s)) (a * liouville g B (X t) (P t)) t := by
  rw [liouville, ← smul_eq_mul, ← map_smul]
  exact pathDiff₂ hd hx hp

/-! ## Linear chart change -/

variable {σ : ℝ}

namespace Transfer

variable (ht : Transfer G A σ H r)
include ht

theorem orient_pos {v : V 4} (hv : (Cone.ofSlice H).causal v) (hn : v ≠ 0) :
    0 < σ * (A *ᵥ v) 0 :=
  ht.ambient.causal_pos ((ht.causal_iff v).mpr hv)
    (smul_ne_zero ht.sign_ne (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr ht.det) hn))

theorem tangent_pos (hp : p ≠ 0) : 0 < σ * (A *ᵥ tang H p) 0 :=
  ht.orient_pos (tang_causal ht.chart hp) (fun he => one_ne_zero (congrFun he 0))

theorem speed_ne (hp : p ≠ 0) : (A *ᵥ tang H p) 0 ≠ 0 :=
  right_ne_zero_of_mul (ht.tangent_pos hp).ne'

private theorem toCov_back (p : V 3) :
    Aᵀ *ᵥ (σ • (A⁻¹ᵀ *ᵥ wav H p)) = σ • wav H p := by
  rw [mulVec_smul, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.det),
    transpose_one, one_mulVec]

private theorem toCov_wav (hp : p ≠ 0) :
    Wav G (σ • (A⁻¹ᵀ *ᵥ wav H p)) where
  null := by
    rw [← bil_inv_pull G ht.det, ht.toCov_back, ht.eqn, mat_inv_real_smul,
      smul_bil, bil_smul_smul, (wav_spec ht.chart hp).null, mul_zero, mul_zero]
  neg := by
    rw [← mul_lt_mul_iff_right₀ ht.pos, mul_zero, ← smul_eq_mul, ← Pi.smul_apply,
      ← push_raise ht.det ht.pos.ne' ht.eqn, ht.toCov_back,
      mulVec_smul, raise_wav ht.chart hp, mulVec_smul, mulVec_smul,
      smul_comm σ, Pi.smul_apply, Pi.smul_apply]
    exact mul_neg_of_neg_of_pos (aff_neg ht.chart hp) (ht.tangent_pos hp)

theorem cross_ne (hp : p ≠ 0) : cross H A σ p ≠ 0 :=
  (ht.toCov_wav hp).sp_ne ht.ambient

theorem wav_cross (p) :
    wav G (cross H A σ p) = σ • (A⁻¹ᵀ *ᵥ wav H p) := by
  by_cases hp : p = 0
  · simp [hp, cross_zero]
  exact ((ht.toCov_wav hp).eq ht.ambient).symm

theorem back_wav_cross (p) :
    Aᵀ *ᵥ wav G (cross H A σ p) = σ • wav H p := by
  rw [ht.wav_cross, ht.toCov_back]

theorem cross_left (p) : cross G A⁻¹ σ (cross H A σ p) = p := by
  rw [cross, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.det),
    ht.back_wav_cross, smul_smul, ht.sign, one_smul, sp_wav]

theorem cross_right (p) : cross H A σ (cross G A⁻¹ σ p) = p := by
  have he := ht.symm.cross_left p
  rwa [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.det)] at he

theorem cross_bijective : Function.Bijective (cross H A σ) :=
  ⟨Function.LeftInverse.injective ht.cross_left, Function.RightInverse.surjective ht.cross_right⟩

theorem cross_trans (D : Mat 4 4) (τ : ℝ) (p) :
    cross G D τ (cross H A σ p) = cross H (D * A) (τ*σ) p := by
  rw [cross, ht.wav_cross, mulVec_smul, mulVec_mulVec, smul_smul, cross,
    Matrix.mul_inv_rev, transpose_mul]

theorem raised_cross (hp : p ≠ 0) :
    (σ * aff H p) • (A *ᵥ tang H p) =
      (r * aff G (cross H A σ p)) • tang G (cross H A σ p) := by
  rw [mul_smul r, ← raise_wav ht.ambient (ht.cross_ne hp),
    ← push_raise ht.det ht.pos.ne' ht.eqn,
    ht.back_wav_cross, mulVec_smul, raise_wav ht.chart hp,
    mulVec_smul, mulVec_smul, smul_smul]

theorem aff_cross (hp : p ≠ 0) :
    r * aff G (cross H A σ p) = σ * aff H p * (A *ᵥ tang H p) 0 := by
  simpa only [Pi.smul_apply, tang_time, smul_eq_mul, mul_one]
    using congrFun (ht.raised_cross hp).symm 0

theorem tangent_cross (hp : p ≠ 0) :
    A *ᵥ tang H p = (A *ᵥ tang H p) 0 • tang G (cross H A σ p) := by
  apply smul_right_injective _ (mul_ne_zero ht.sign_ne (aff_neg ht.chart hp).ne)
  beta_reduce
  rw [smul_smul, ht.raised_cross hp, ht.aff_cross hp]

theorem speed_eq (hp : p ≠ 0) :
    (A *ᵥ tang H p) 0 = ((aff H p)⁻¹ * σ * r) * aff G (cross H A σ p) := by
  rw [_root_.mul_assoc, ht.aff_cross hp, ← _root_.mul_assoc, ← _root_.mul_assoc,
    _root_.mul_assoc _ σ σ, ht.sign, mul_one, inv_mul_cancel₀ (aff_neg ht.chart hp).ne, one_mul]

end Transfer

/-! ## Liouville covariance -/

structure TransferAt (g : Met) (f : V 4 → V 4) (σ : ℝ) (h : Met) (r : V 4 → ℝ)
    (x : V 4) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  factor : DifferentiableAt ℝ r x
  metric : ContDiffAt ℝ 1 g (f x)
  metric_chart : ContDiffAt ℝ 1 h x
  sliced : ∀ᶠ y in 𝓝 (f x), Sliced (g y)
  change : ∀ᶠ z in 𝓝 x, Transfer (g (f z)) (jacmat f z) σ (h z) (r z)

def carry (f : V 4 → V 4) (σ : ℝ) (h : Met) (x : V 4) :=
  cross (h x) (jacmat f x) σ

namespace TransferAt

variable {f : V 4 → V 4} {r : V 4 → ℝ}
variable (ht : TransferAt g f σ h r x)
include ht

theorem here : Transfer (g (f x)) (jacmat f x) σ (h x) (r x) :=
  ht.change.self_of_nhds

theorem carry_cd (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (carry f σ h)) (x, p) :=
  cd_cross (ht.metric_chart.comp (f := Prod.fst) (x, p) contDiffAt_fst)
    ((ht.smooth.jacmat le_rfl).comp (f := Prod.fst) (x, p) contDiffAt_fst)
    contDiffAt_const contDiffAt_snd ht.here.chart ht.here.det hp

theorem wav_cd (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (fun z => wav (g (f z.1)) (carry f σ h z.1 z.2)) (x, p) :=
  contDiffAt_wav ((ht.metric.comp x (ht.smooth.of_le (by norm_num))).comp
    (f := Prod.fst) (x, p) contDiffAt_fst) (ht.carry_cd hp)
    ht.here.ambient (ht.here.cross_ne hp)

theorem comp_diff (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry B) (f x, carry f σ h x p)) :
    DifferentiableAt ℝ (fun z => B (f z.1) (carry f σ h z.1 z.2)) (x, p) :=
  (hd.comp (x, p)
    ((((ht.smooth.of_le (by norm_num)).comp (f := Prod.fst) (x, p) contDiffAt_fst).prodMk
      (ht.carry_cd hp)).differentiableAt_one) :)

omit ht

theorem path (ht : TransferAt g f σ h r (X t)) (hp : P t ≠ 0)
    (hx : HasDerivAt X (tang (h (X t)) (P t)) t)
    (hd : HasDerivAt P (force h (X t) (P t)) t) :
    HasDerivAt (fun s => carry f σ h (X s) (P s))
      ((jacmat f (X t) *ᵥ tang (h (X t)) (P t)) 0 •
        force g (f (X t)) (carry f σ h (X t) (P t))) t := by
  have ham := (ham_ray ht.metric_chart.differentiableAt_one
    (ht.change.mono fun _ hv => hv.chart) hp hx hd).sign ht.here.sign
  let k (s) := wav (g (f (X s))) (carry f σ h (X s) (P s))
  have hk : DifferentiableAt ℝ k t :=
    (pathDiff₂ (ht.wav_cd hp).differentiableAt_one hx hd).differentiableAt
  have hn : bil (h (X t)) ((h (X t))⁻¹ *ᵥ σ • wav (h (X t)) (P t))
      ((h (X t))⁻¹ *ᵥ σ • wav (h (X t)) (P t)) = 0 := by
    rw [bil_raise ht.here.chart.isSymm ht.here.chart.det_ne, bil_smul_smul,
      (wav_spec ht.here.chart hp).null, mul_zero]
  have hy := ham.map hn ht.smooth ht.factor ht.here.pos.ne'
    ht.metric.differentiableAt_one ht.metric_chart.differentiableAt_one
    ht.here.ambient.toLorentz ht.here.det (ht.change.mono fun _ hv => hv.eqn)
    hk ((hx.continuousAt.eventually ht.change).mono fun _ hv => hv.back_wav_cross _)
  rw [ht.here.speed_eq hp]
  exact hy.force_ray ht.metric.differentiableAt_one ht.sliced (ht.here.cross_ne hp) rfl

include ht

theorem transport_liouville (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry B) (f x, carry f σ h x p)) :
    liouville h (fun z q => B (f z) (carry f σ h z q)) x p =
      (jacmat f x *ᵥ tang (h x) p) 0 * liouville g B (f x) (carry f σ h x p) := by
  obtain ⟨X, rfl, hx⟩ := exists_curve x (tang (h x) p)
  obtain ⟨P, rfl, hP⟩ := exists_curve p (force h (X 0) p)
  have ha := pathDiff₂ (ht.comp_diff hp hd) hx hP
  refine ha.unique (path_liouville (X := fun s => f (X s))
    (P := fun s => carry f σ h (X s) (P s)) hd ?_ (ht.path hp hx hP))
  have dy := pathDiff (ht.smooth.differentiableAt (by decide)) hx
  rw [← jacmat_mulVec, ht.here.tangent_cross hp] at dy
  exact dy

theorem iff_zero {U : V 4 → V 3 → ℝ}
    (hd : ∀ q, q ≠ 0 → DifferentiableAt ℝ (Function.uncurry B) (f x, q))
    (he : ∀ᶠ z in 𝓝 x, ∀ p, p ≠ 0 → U z p = B (f z) (carry f σ h z p)) :
    (∀ p, p ≠ 0 → liouville h U x p = 0) ↔
      (∀ q, q ≠ 0 → liouville g B (f x) q = 0) := by
  have hh (p : V 3) (hp : p ≠ 0) :
      liouville h U x p = 0 ↔ liouville g B (f x) (carry f σ h x p) = 0 := by
    have hc : Function.uncurry U =ᶠ[𝓝 (x, p)] Function.uncurry
        (fun z q => B (f z) (carry f σ h z q)) := by
      filter_upwards [continuousAt_fst.eventually he,
        continuousAt_snd.eventually (eventually_ne_nhds hp)] with z hz hq
      exact hz _ hq
    rw [liouville_congr hc, ht.transport_liouville hp (hd _ (ht.here.cross_ne hp)),
      mul_eq_zero, or_iff_right (ht.here.speed_ne hp)]
  constructor
  · intro hz q hq
    have hp := ht.here.symm.cross_ne hq
    have hz' := (hh _ hp).mp (hz _ hp)
    rwa [carry, ht.here.cross_right] at hz'
  exact fun hz p hp => (hh p hp).mpr (hz _ (ht.here.cross_ne hp))

end TransferAt

/-! ## Momentum Jacobians -/

theorem det_matCL {n : ℕ} (M : Mat n n) :
    (matCL n n M).det = M.det :=
  LinearMap.det_toLin' M

private theorem adj_eq {D : Mat 4 4} (hd : D.det ≠ 0) :
    D.adjugate = D.det • D⁻¹ := by
  calc
    _ = D⁻¹ * (D * D.adjugate) := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]
    _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

private theorem minor {D : Mat 4 4} (hd : D.det ≠ 0) :
    (D.submatrix Fin.succ Fin.succ).det = D.det * (D⁻¹ 0 0) := by
  simpa only [Fin.succAbove_zero, Fin.val_zero, add_zero, pow_zero, one_mul,
    adj_eq hd, Matrix.smul_apply, smul_eq_mul]
    using (adjugate_fin_succ_eq_det_submatrix D 0 0).symm

private def shear (w : V 3) : Mat 4 4 :=
  (1 : Mat 4 4).updateRow 0 (tx 1 (-w))

private theorem det_shear (w : V 3) : (shear w).det = 1 := by
  have he := det_updateRow_sum (1 : Mat 4 4) 0 (tx 1 (-w))
  have h : (∑ i, tx 1 (-w) i • (1 : Mat 4 4) i) = tx 1 (-w) := by
    ext j; simp [Matrix.one_apply]
  rw [h, tx_zero, det_one, one_smul] at he
  exact he

private theorem shear_mulVec (w : V 3) (a : ℝ) (v : V 3) :
    shear w *ᵥ tx a v = tx (a - w ⬝ᵥ v) v := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [mulVec, shear, updateRow_self, dot_tx, tx_zero, sp_tx, tx_zero,
      one_mul, neg_dotProduct, sub_eq_add_neg]
  | succ j =>
    rw [mulVec, shear, updateRow_ne (Fin.succ_ne_zero j)]
    change ((1:Mat 4 4) *ᵥ tx a v) _ = _
    rw [one_mulVec, tx_succ, tx_succ]

private theorem inv_shear (w : V 3) : (shear w)⁻¹ = shear (-w) := by
  refine Matrix.inv_eq_left_inv (ext_of_mulVec_single fun i => ?_)
  rw [one_mulVec, ← mulVec_mulVec, ← tx_sp (Pi.single i 1),
    shear_mulVec, shear_mulVec, neg_dotProduct, sub_neg_eq_add, sub_add_cancel]

private theorem inv_mul_shear (C : Mat 4 4) (w : V 3) :
    (C * shear w)⁻¹ 0 0 = (C⁻¹ᵀ *ᵥ tx 1 w) 0 := by
  rw [Matrix.mul_inv_rev, inv_shear, mul_apply, shear, updateRow_self, neg_neg,
    mulVec, dotProduct_comm]
  rfl

private theorem sp_mulVec (D : Mat 4 4) (v : V 3) :
    sp (D *ᵥ tx 0 v) = D.submatrix Fin.succ Fin.succ *ᵥ v := by
  ext i
  rw [sp_apply, mulVec, dot_tx_zero]
  rfl

private theorem graph_det {C : Mat 4 4} (hc : C.det ≠ 0)
    (w : V 3) (L : Mat 3 3) {J : V 3 →L[ℝ] V 3}
    (he : ∀ v, J v = sp (C *ᵥ tx (-(w ⬝ᵥ (L *ᵥ v))) (L *ᵥ v))) :
    J.det = C.det * (C⁻¹ᵀ *ᵥ tx 1 w) 0 * L.det := by
  have he' : J = matCL 3 3 ((C * shear w).submatrix Fin.succ Fin.succ * L) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change _ = (_ * L) *ᵥ v
    rw [he, ← mulVec_mulVec, ← sp_mulVec, ← mulVec_mulVec, shear_mulVec, zero_sub]
  rw [he', det_matCL, det_mul, minor, det_mul, det_shear, mul_one, inv_mul_shear]
  rwa [det_mul, det_shear, mul_one]

/-- Momentum Jacobian formula for a change by a signed inverse transpose.
The source parametrizes a hypersurface with normal `tx 1 w`; `L` is the derivative
of its spatial part. `J` is derivative of the resulting spatial momentum. -/
theorem momentum_det (hd : A.det ≠ 0) (hs : σ*σ = 1)
    (w : V 3) (L : Mat 3 3) {J : V 3 →L[ℝ] V 3}
    (he : ∀ v, J v = sp (σ • (A⁻¹ᵀ *ᵥ tx (-(w ⬝ᵥ (L *ᵥ v))) (L *ᵥ v)))) :
    J.det = A.det⁻¹ * (σ * (A *ᵥ tx 1 w) 0) * L.det := by
  have h₁ : (σ • A⁻¹ᵀ).det = A.det⁻¹ := by
    rw [det_smul, det_transpose, det_nonsing_inv, Fintype.card_fin,
      show σ ^ 4 = 1 by rarith [hs, hs * (σ*σ)], one_mul, Ring.inverse_eq_inv]
  have h₂ : (σ • A⁻¹ᵀ)⁻¹ᵀ = σ • A := by
    rw [mat_inv_real_smul, transpose_smul, transpose_nonsing_inv, transpose_transpose,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), inv_eq_of_mul_eq_one_right hs]
  rw [graph_det (C := σ • A⁻¹ᵀ) (by rw [h₁]; exact inv_ne_zero hd) w L
        (fun v => by rw [he, smul_mulVec]), h₁, h₂, smul_mulVec]
  rfl

theorem contDiffAt_cross (hs : Sliced H) (hp : p ≠ 0) (A σ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (cross H A σ) p :=
  ((contDiffAt_const (c := σ)).smul ((contDiffAt_const (c := A⁻¹ᵀ)).matrix_mulVec
    (contDiffAt_wav (n := n) contDiffAt_const contDiffAt_id hs hp))).sp

theorem fderiv_cross (hs : Sliced H) (hp : p ≠ 0) (A σ) (v) :
    fderiv ℝ (cross H A σ) p v =
      sp (σ • (A⁻¹ᵀ *ᵥ tx (-(Bichar.vel H p ⬝ᵥ v)) v)) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve p v
  have dh := deriv_ham (hasDerivAt_const 0 H) hc (Eventually.of_forall fun _ => hs) hp
  rw [hamVar_zero, zero_add, dotProduct_comm] at dh
  have dw := dh.neg.tx hc
  let M := matCL _ _ A⁻¹ᵀ
  exact (pathDiff (contDiffAt_cross hs hp A σ).differentiableAt_one hc).unique
    (((M.hasFDerivAt.comp_hasDerivAt 0 dw).const_smul σ).sp)

theorem det_cross (hs : Sliced H) (hp : p ≠ 0) (hd : A.det ≠ 0) (hσ : σ*σ = 1) :
    (fderiv ℝ (cross H A σ) p).det = A.det⁻¹ * (σ * (A *ᵥ tang H p) 0) := by
  rw [momentum_det hd hσ (Bichar.vel H p) 1 (fun v => by rw [fderiv_cross hs hp, one_mulVec]),
    det_one, mul_one, tang]

namespace Transfer

variable (ht : Transfer G A σ H r)
include ht

theorem abs_det_cross (hp : p ≠ 0) :
    |(fderiv ℝ (cross H A σ) p).det| = |A.det|⁻¹ * (σ * (A *ᵥ tang H p) 0) := by
  rw [det_cross ht.chart hp ht.det ht.sign, abs_mul, abs_inv, abs_of_pos (ht.tangent_pos hp)]

theorem volume_eq :
    √(-G.det) * |A.det| = √(-H.det) * r^2 := by
  have he := congrArg Matrix.det ht.eqn
  rw [det_pull, det_smul, Fintype.card_fin] at he
  have ha := volume_pos ht.ambient
  have hb := volume_pos ht.chart
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, sq_abs,
    Real.sq_sqrt (Real.sqrt_pos.mp ha).le, Real.sq_sqrt (Real.sqrt_pos.mp hb).le]
  rarith [he]

/-- Transformation of the momentum volume weight. -/
theorem weight (hp : p ≠ 0) :
    |(fderiv ℝ (cross H A σ) p).det| * (r * √(-H.det) * aff H p) =
      √(-G.det) * aff G (cross H A σ p) := by
  apply mul_left_cancel₀ (abs_ne_zero.mpr ht.det)
  rw [ht.abs_det_cross hp, ← _root_.mul_assoc, ← _root_.mul_assoc |A.det|,
    mul_inv_cancel₀ (abs_ne_zero.mpr ht.det), one_mul,
    ← _root_.mul_assoc |A.det|, _root_.mul_comm |A.det|, ht.volume_eq]
  rarith [ht.aff_cross hp * (r * √(-H.det))]

theorem homo {B : V 3 → ℝ} {k : ℤ} (h : Homo k B) :
    Homo k (fun p => B (cross H A σ p)) := by
  intro c p hc hp
  beta_reduce
  rw [cross_smul _ _ _ _ hc.le, h hc (ht.cross_ne hp)]

end Transfer

end

/-! ## Change of variables -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Following the density conversion in Mathlib's `integral_fun_norm_addHaar`,
-- here for dimension three.

private theorem density_convert (h : ℝ → F) :
    ∫ x : Ioi (0 : ℝ), h x ∂Measure.volumeIoiPow 2 =
      ∫ r in Ioi (0 : ℝ), r^2 • h r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun a => Real.toNNReal (a^2) • h a)]
  · exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg x)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem polar_integral {f : V 3 → F} (hf : Integrable f) :
    ∫ p, f p = ∫ p, (∫ r in Ioi (0 : ℝ), r^2 • f (r • p.val)) ∂volume.toSphere := by
  have hd : Module.finrank ℝ (V 3) - 1 = 2 := by simp [V]
  let e := (homeomorphUnitSphereProd (V 3)).toMeasurableEquiv
  have hp := MeasurePreserving.symm e
    volume.measurePreserving_homeomorphUnitSphereProd
  rw [hd] at hp
  have hm := e.symm.measurableEmbedding
  let S : Set (V 3) := {0}ᶜ
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have hi := (integrableOn_iff_comap_subtypeVal hs).mp hf.integrableOn
  calc
    _ = ∫ p : S, f p ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap hs f]; dsimp [S]; rw [restrict_compl_singleton]
    _ = _ := by
      rw [← hp.integral_comp hm (fun p => f p)]
      refine (integral_prod _ ((hp.integrable_comp_emb hm).mpr hi)).trans ?_
      exact integral_congr_ae (.of_forall fun p =>
        density_convert (fun r => f (r • p.val)))

/-- To compare two momentum integrals it suffices to compare radial integrals. -/
theorem integral_of_radial_eq {f g : V 3 → F} (hf : Integrable f) (hg : Integrable g)
    (he : ∀ p, p ≠ 0 →
      ∫ t in Ioi (0:ℝ), t^2 • f (t • p) = ∫ t in Ioi (0:ℝ), t^2 • g (t • p)) :
    ∫ p, f p = ∫ p, g p := by
  rw [polar_integral hf, polar_integral hg]
  refine integral_congr_ae (.of_forall fun p => he _ ?_)
  exact ne_of_apply_ne Norm.norm (by simp)

theorem integral_mass_mul {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0:ℝ), chi (t*b)^2 / t = mass := by
  have h := integral_comp_mul_right_Ioi (fun u => chi u^2 / u) 0 hb
  rw [zero_mul, integral_mass] at h
  rw [← smul_inv_smul₀ hb.ne' mass, ← h, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, ← div_div, mul_div_cancel₀ _ hb.ne']

theorem integral_mass_smul {b : ℝ} (hb : 0 < b) [CompleteSpace F] (u : F) :
    ∫ t in Ioi (0:ℝ), (chi (t*b)^2 / (mass*t)) • u = u := by
  simp_rw [show ∀ v t : ℝ, v / (mass*t) = (v/t)/mass from fun _ _ => by
    rw [div_div, _root_.mul_comm]]
  rw [integral_smul_const, integral_div, integral_mass_mul hb,
    div_self mass_pos.ne', one_smul]

/-- Convenient form for momentum changes with a domain restriction
whose image is full measure. -/
theorem integrate_change {s : Set (V 3)} (hs : MeasurableSet s)
    {π : V 3 → V 3} (hd : ∀ p ∈ s, DifferentiableAt ℝ π p)
    (hi : InjOn π s) (hm : ∀ᵐ p, p ∈ π '' s)
    {f : V 3 → F} (hf : Integrable f) :
    IntegrableOn (fun p => |(fderiv ℝ π p).det| • f (π p)) s ∧
    ∫ p, f p = ∫ p in s, |(fderiv ℝ π p).det| • f (π p) := by
  have h (p) (hp : p ∈ s) := (hd p hp).hasFDerivAt.hasFDerivWithinAt (s := s)
  refine ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs h hi f).mp
    hf.integrableOn, ?_⟩
  have he : π '' s =ᵐ[volume] univ :=
    hm.mono fun _ hp => propext ⟨fun _ => trivial, fun _ => hp⟩
  rw [← integral_image_eq_integral_abs_det_fderiv_smul volume hs h hi f,
    Measure.restrict_congr_set he, Measure.restrict_univ]

theorem integrable_pull {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : Mat 4 4) {f : α → Mat 4 4} (hf : Integrable f μ) :
    Integrable (fun p => pull (f p) A) μ := by
  let L : Mat 4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun M => pull M A
      map_add' := fun _ _ => add_pull ..
      map_smul' := fun _ _ => smul_pull .. }
  exact L.toContinuousLinearMap.integrable_comp hf

/-! ## Radial integral -/

variable {G A H : Mat 4 4} {r σ : ℝ} {p : V 3} {B : V 3 → ℝ}

/-- Unmasked tensor kernel, the radial integral with brightness value factored out. -/
def tensorBare (G : Mat 4 4) (p : V 3) : Mat 4 4 :=
  (√(-G.det) * (-aff G p))⁻¹ • vecMulVec (wav G p) (wav G p)

theorem tensorKernel_eq (G p) :
    tensorKernel G p = (chi (rad p)^2 / mass) • tensorBare G p := by
  rw [tensorKernel, tensorBare, smul_smul, ← div_eq_mul_inv, div_div, _root_.mul_assoc]

theorem tensorBare_smul (G p) {t : ℝ} (ht : 0 < t) :
    tensorBare G (t • p) = t • tensorBare G p := by
  rw [tensorBare, tensorBare, wav_smul _ _ ht.le, aff_smul _ _ ht.le,
    smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [mul_inv, inv_neg]
  field_simp

theorem radial_tensor (G : Mat 4 4) (hh : Homo (-4) B) (hp : p ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t^2 • B (t • p) • tensorKernel G (t • p) =
      B p • tensorBare G p := by
  rw [← integral_mass_smul (rad_pos_iff.mpr hp) (B p • tensorBare G p)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [hh ht hp, tensorKernel_eq, tensorBare_smul _ _ ht, rad_smul, abs_of_pos ht]
  simp only [smul_smul]
  congr 1
  norm_num
  field_simp

/-- Pulled variant with a constant factor, convenient for Jacobians. -/
theorem radial_pull_tensor (G : Mat 4 4) (hh : Homo (-4) B) (hp : p ≠ 0)
    (hd : A.det ≠ 0) (c : ℝ) :
    ∫ t in Ioi (0 : ℝ), t^2 • c •
        pull (B (t • p) • tensorKernel G (t • p)) A =
      B p • c • pull (tensorBare G p) A := by
  rw [smul_comm (B p), ← smul_pull, ← radial_tensor G hh hp, pull_integral hd,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_comm (t^2), ← smul_pull]

/-! ## Covariance of stress -/

namespace Transfer

variable (ht : Transfer G A σ H r)
include ht

theorem tensorBare_cross (hp : p ≠ 0) :
    |(fderiv ℝ (cross H A σ) p).det| •
        pull (tensorBare G (cross H A σ p)) A =
      r⁻¹ • tensorBare H p := by
  rw [tensorBare, tensorBare, smul_pull, pull_vecMulVec, ht.back_wav_cross,
    smul_vecMulVec, vecMulVec_smul, smul_smul σ, ht.sign, one_smul, smul_smul, smul_smul]
  congr 1
  have ha : |(fderiv ℝ (cross H A σ) p).det| ≠ 0 := by
    rw [ht.abs_det_cross hp]
    exact mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr ht.det)) (ht.tangent_pos hp).ne'
  rw [mul_neg, ← ht.weight hp, inv_neg, mul_neg, mul_inv, ← _root_.mul_assoc,
    mul_inv_cancel₀ ha, one_mul, _root_.mul_assoc, mul_inv, mul_neg, inv_neg, mul_neg]

theorem integrate_cross {f : V 3 → F} (hf : Integrable f) :
    Integrable (fun p => |(fderiv ℝ (cross H A σ) p).det| • f (cross H A σ p)) ∧
    ∫ p, f p = ∫ p, |(fderiv ℝ (cross H A σ) p).det| • f (cross H A σ p) := by
  have hm : ∀ᵐ p, p ∈ cross H A σ '' {0}ᶜ :=
    (show ∀ᵐ p : V 3, p ≠ 0 by simp [ae_iff]).mono fun p hp =>
      ⟨_, ht.symm.cross_ne hp, ht.cross_right p⟩
  simpa only [IntegrableOn, restrict_compl_singleton] using
    integrate_change (measurableSet_singleton _).compl
      (fun _ hp => (contDiffAt_cross ht.chart hp A σ).differentiableAt_one)
      ht.cross_bijective.injective.injOn hm hf

theorem continuousAt_cross (hp : p ≠ 0) :
    ContinuousAt (cross H A σ) p :=
  (contDiffAt_cross (n := 0) ht.chart hp A σ).continuousAt

theorem det_cross_smul (hp : p ≠ 0) {t : ℝ} (h : 0 < t) :
    (fderiv ℝ (cross H A σ) (t • p)).det = (fderiv ℝ (cross H A σ) p).det := by
  rw [det_cross ht.chart (smul_ne_zero h.ne' hp) ht.det ht.sign, tang_smul _ _ h,
    det_cross ht.chart hp ht.det ht.sign]

/-- Covariance of the brightness stress tensor, including conformal weight
and allowing orientation reversal. -/
theorem tensor_cross (hc : ∀ p, p ≠ 0 → ContinuousAt B p) (hh : Homo (-4) B) :
    pull (tensor G B) A = r⁻¹ • tensor H (fun p => B (cross H A σ p)) := by
  obtain ⟨hi, he⟩ := ht.integrate_cross (integrable_pull A
    (integrable_tensorKernel ht.ambient hc))
  rw [tensor, pull_integral ht.det, he, tensor, ← integral_smul]
  refine integral_of_radial_eq hi
    ((integrable_tensorKernel (B := fun p => B (cross H A σ p)) ht.chart ?_).smul r⁻¹) ?_
  · exact fun p hp => (hc _ (ht.cross_ne hp)).comp (ht.continuousAt_cross hp)
  intro p hp
  calc
    _ = B (cross H A σ p) • |(fderiv ℝ (cross H A σ) p).det| •
        pull (tensorBare G (cross H A σ p)) A := by
      rw [← radial_pull_tensor G hh (ht.cross_ne hp) ht.det]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (h : 0 < t) => ?_
      rw [ht.det_cross_smul hp h, cross_smul _ _ _ _ h.le]
    _ = _ := by
      rw [ht.tensorBare_cross hp, smul_comm _ r⁻¹]
      have he' := radial_tensor H (ht.homo hh) hp
      beta_reduce at he'
      rw [← he', ← integral_smul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => smul_comm _ _ _

end Transfer

/-! ## Conformal scaling -/

theorem volume_scale (r : ℝ) (G : Mat 4 4) :
    √(-(r • G).det) = r^2 * √(-G.det) := by
  rw [det_smul, Fintype.card_fin, show r^4=(r^2)^2 by ring, ← mul_neg,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

section
variable (hr : 0 < r)
include hr

theorem tensorBare_scale (G p) :
    tensorBare (r • G) p = r⁻¹ • tensorBare G p := by
  rw [tensorBare, volume_scale, aff_scale hr, wav_scale hr, tensorBare, smul_smul]
  congr 1
  rw [← mul_inv]
  congr 1
  field_simp

theorem tensorKernel_scale (G p) :
    tensorKernel (r • G) p = r⁻¹ • tensorKernel G p := by
  rw [tensorKernel_eq, tensorKernel_eq, tensorBare_scale hr, smul_comm _ r⁻¹]

theorem tensor_scale (G B) : tensor (r • G) B = r⁻¹ • tensor G B := by
  rw [tensor, tensor, ← integral_smul]
  simp_rw [tensorKernel_scale hr]
  exact integral_congr_ae (.of_forall fun p => smul_comm _ _ _)

theorem bare_scale (G p) : bare (r • G) p = r⁻¹ • bare G p := by
  rw [bare, bare, aff_scale hr, tang_scale hr, ← mul_neg, smul_smul]

theorem densityKernel_scale (G p) :
    densityKernel (r • G) p = r⁻¹ • densityKernel G p := by
  rw [densityKernel, densityKernel, bare_scale hr, smul_comm _ r⁻¹]

theorem kernel_scale (G p) : kernel (r • G) p = r⁻¹ • kernel G p := by
  rw [kernel, kernel, bare_scale hr, smul_comm _ r⁻¹]

theorem density_scale (G B) : density (r • G) B = r⁻¹ • density G B := by
  rw [density, density, ← integral_smul]
  simp_rw [densityKernel_scale hr]
  exact integral_congr_ae (.of_forall fun p => smul_comm _ _ _)

theorem stress_scale (G B) : stress (r • G) B = r⁻¹ • stress G B := by
  rw [stress, stress, ← integral_smul]
  simp_rw [kernel_scale hr]
  exact integral_congr_ae (.of_forall fun p => smul_comm _ _ _)

theorem cross_scale (H A σ) :
    cross (r • H) A σ = cross H A σ := by
  funext p
  rw [cross, wav_scale hr, cross]

end

theorem liouville_conformal {g h : Met} {x : V 4}
    (he : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, 0 < r ∧ g y = r • h y) (B p) :
    liouville g B x p = liouville h B x p := by
  have hc : (fun y => ham (g y) p) =ᶠ[𝓝 x] fun y => ham (h y) p := by
    filter_upwards [he] with y ⟨_, hr, hv⟩
    rw [hv, ham_scale hr]
  obtain ⟨_, hr, hv⟩ := he.self_of_nhds
  rw [liouville, liouville, hv, tang_scale hr, force, grad_congr hc, force]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
