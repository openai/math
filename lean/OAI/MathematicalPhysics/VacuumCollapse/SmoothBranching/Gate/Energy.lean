module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.EnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.GrowOps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.ScopedNS

/-!
# Gate energy estimates (Aj2.1)

We localize a current with a monotone cutoff in the region defining function.
A positive lower bound for the defining function (chosen arbitrarily) is used
to read off estimates; beyond the inflow, the cutoff errors have the good sign.
There is also an auxiliary decreasing time weight. The damping is assumed
only in the deep past; the derivative on this weight fills in the rest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Real (exp)
open scoped ContDiff

noncomputable section

/-! ## Slice integration of coordinate divergences and scalar damped ODE comparison -/

@[expose] public section

theorem intCompact {K : Set (V 3)} (hK : IsCompact K) {g : V 3 → ℝ}
    (hg : ∀ z, ContinuousAt g z) (hs : ∀ z, z ∉ K → g z = 0) :
    Integrable g :=
  (continuous_iff_continuousAt.mpr hg).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hK (fun z hz => by_contra fun h => hz (hs z h)))

/-- Computing the derivative in any direction after integrating in space.
The spatial translation by `(s - t) • sp v` doesn't change the integral. -/
theorem integralDirectional {f : V 4 → ℝ} {t : ℝ} {K : Set (V 3)}
    (hf : ∀ z, ContDiffAt ℝ 1 f (tx t z))
    (hK : IsCompact K) (hsupp : ∀ᶠ s in 𝓝 t, ∀ z, z ∉ K → f (tx s z) = 0)
    (v : V 4) :
    Integrable (fun z : V 3 => f (tx t z)) ∧
    Integrable (fun z : V 3 => fderiv ℝ f (tx t z) v) ∧
    HasDerivAt (fun s => ∫ z : V 3, f (tx (t + (s - t) * v 0) z))
      (∫ z : V 3, fderiv ℝ f (tx t z) v) t := by
  have ht : Continuous (tx (n := 3) t) := (txCLE 3).continuous.comp
    (continuous_const.prodMk continuous_id)
  refine ⟨intCompact hK (fun z => (hf z).continuousAt.comp ht.continuousAt)
    hsupp.self_of_nhds, ?_⟩

  let p (s : ℝ) (z : V 3) := tx t z + (s - t) • v
  have hpt z : p t z = tx t z := by simp [p]
  let T (s : ℝ) := t + (s - t) * v 0
  let w (s : ℝ) := (s - t) • sp v
  have hp s z : p s z = tx (T s) (z + w s) := by
    ext i
    cases i using Fin.cases <;> simp [p, T, w, sp]
  have hT : Tendsto T (𝓝 t) (𝓝 t) := by
    have : Continuous T := by unfold T; fun_prop
    simpa [T] using this.tendsto t

  -- On a neighborhood of t, the translated integrand is supported in
  -- a common compact set B.
  let I := Icc (t - 1) (t + 1)
  let B := (fun q : ℝ × V 3 => q.2 - w q.1) '' (I ×ˢ K)
  have hw : Continuous w := by unfold w; fun_prop
  have hB : IsCompact B := (isCompact_Icc.prod hK).image
    (continuous_snd.sub (hw.comp continuous_fst))
  have hs : ∀ᶠ s in 𝓝 t, ∀ z, z ∉ B → f (p s z) = 0 := by
    have hI : I ∈ 𝓝 t := Icc_mem_nhds (by simp) (by simp)
    filter_upwards [hI, hT.eventually hsupp] with s hs hz z hzB
    rw [hp]
    exact hz _ (fun h => hzB ⟨(s, z + w s), ⟨hs, h⟩, add_sub_cancel_right _ _⟩)

  have hder z : deriv (fun s => f (p s z)) t = fderiv ℝ f (tx t z) v := by
    have hp' : HasDerivAt (p · z) v t := by
      simpa [p] using
        ((((hasDerivAt_id' t).sub_const t).smul_const v).const_add (tx t z))
    have h : DifferentiableAt ℝ f (p t z) := by
      rw [hpt]; exact (hf z).differentiableAt one_ne_zero
    exact (h.hasFDerivAt.comp_hasDerivAt t hp').deriv.trans (by rw [hpt])
  have hd z (hz : z ∉ B) : fderiv ℝ f (tx t z) v = 0 := by
    rw [← hder, (show (fun s => f (p s z)) =ᶠ[𝓝 t] fun _ => 0 from
      hs.mono fun _ h => h _ hz).deriv_eq, deriv_const]
  refine ⟨intCompact hB (fun z =>
    (((hf z).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp
      ht.continuousAt) hd, ?_⟩

  have hc : ContDiff ℝ 1 (fun q : ℝ × V 3 => p q.1 q.2) :=
    ((txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_snd)).add
      ((contDiff_fst.sub contDiff_const).smul contDiff_const)
  have H := hasDerivAt_setIntegral_compact (f := fun s z => f (p s z)) (x := t)
    (μ := volume) hB fun z _ =>
      (show ContDiffAt ℝ 1 f (p t z) by rw [hpt]; exact hf z).comp (t, z) hc.contDiffAt
  simp only [hder] at H
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hd] at H
  refine H.congr_of_eventuallyEq (hs.mono fun s h => ?_)
  beta_reduce
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h]
  simp only [hp]
  exact (integral_add_right_eq_self (fun z => f (tx (T s) z)) (w s)).symm

/-- Slice flux on `ℝ³`. -/
def flux (J : V 4 → V 4) (t : ℝ) : ℝ := ∫ z : V 3, J (tx t z) 0

/-- Differentiating a flux via the coordinate divergence. -/
theorem flux_deriv {J : V 4 → V 4} {t : ℝ} {K : Set (V 3)}
    (hJ : ∀ z, ContDiffAt ℝ 1 J (tx t z))
    (hK : IsCompact K) (hsupp : ∀ᶠ s in 𝓝 t, ∀ z, z ∉ K → J (tx s z) = 0) :
    Integrable (fun z : V 3 => J (tx t z) 0) ∧
    Integrable (fun z : V 3 => currentDiv J (tx t z)) ∧
    HasDerivAt (flux J) (∫ z : V 3, currentDiv J (tx t z)) t := by
  have H (i : Fin 4) := integralDirectional (fun z => contDiffAt_pi.mp (hJ z) i) hK
    (hsupp.mono fun _ h z hz => congrFun (h z hz) i) (Pi.single i 1)
  refine ⟨(H 0).1, integrable_finsetSum _ fun i _ => (H i).2.1, ?_⟩
  unfold currentDiv
  rw [integral_finsetSum _ (fun i _ => (H i).2.1), Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · unfold flux
    simpa using (H 0).2.2
  · intro i _ hi
    have hd := (H i).2.2
    simp only [Pi.single_eq_of_ne hi.symm, mul_zero, add_zero] at hd
    exact hd.unique (hasDerivAt_const _ _)

/-- The scalar inequality `F' + δ F ≤ src` at one time. -/
def DampedAt (δ : ℝ) (F : ℝ → ℝ) (t src : ℝ) : Prop :=
  ∃ d, HasDerivAt F d t ∧ d + δ * F t ≤ src

open Real (exp)

namespace DampedAt

variable {F : ℝ → ℝ} {δ a b : ℝ}

theorem mono {t src src' : ℝ} (h : DampedAt δ F t src) (hs : src ≤ src') :
    DampedAt δ F t src' :=
  h.imp fun _ hx => ⟨hx.1, hx.2.trans hs⟩

theorem damp (hab : a ≤ b) (h : ∀ t ∈ Icc a b, DampedAt δ F t 0) :
    exp (δ * b) * F b ≤ exp (δ * a) * F a := by
  let G t := exp (δ * t) * F t
  have hG (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ G t ∧ deriv G t ≤ 0 := by
    obtain ⟨d, hd, hle⟩ := h t ht
    have hg : HasDerivAt G _ t := (((hasDerivAt_id' t).const_mul δ).exp).mul hd
    refine ⟨hg.differentiableAt, ?_⟩
    rw [hg.deriv]
    linear_combination (exp (δ * t)) * hle
  have ha : AntitoneOn G (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht => (hG t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hG t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hG t (interior_subset ht)).2)
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem homogeneous (hab : a ≤ b) (h : ∀ t ∈ Icc a b, DampedAt δ F t 0) (ha : F a ≤ 0) :
    F b ≤ 0 :=
  nonpos_of_mul_nonpos_right
    ((damp hab h).trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ha))
    (Real.exp_pos _)

theorem ancient {M : ℝ} (hδ : 0 < δ)
    (h : ∀ t ≤ b, DampedAt δ F t 0) (hb : ∀ t ≤ b, F t ≤ M) : F b ≤ 0 := by
  have ht : Tendsto (fun t => exp (δ * t) * M) atBot (𝓝 0) := by
    have : Tendsto (fun t => exp (δ * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hδ).mpr tendsto_id)
    simpa using this.mul_const M
  have hle := ge_of_tendsto ht ((eventually_le_atBot b).mono fun t ht' =>
    (damp ht' (fun s hs => h s hs.2)).trans
      (mul_le_mul_of_nonneg_left (hb _ ht') (Real.exp_pos _).le))
  exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)

theorem compare (hab : a ≤ b) {src G : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, DampedAt δ F t (src t))
    (hg : ∀ t ∈ Icc a b, ∃ d, HasDerivAt G d t ∧ src t ≤ d + δ * G t)
    (ha : F a ≤ G a) : F b ≤ G b := by
  refine sub_nonpos.mp (homogeneous (δ := δ) (F := fun t => F t - G t)
    hab (fun t ht => ?_) (sub_nonpos.mpr ha))
  obtain ⟨_, hf, hf'⟩ := h t ht
  obtain ⟨_, hg, hg'⟩ := hg t ht
  refine ⟨_, hf.sub hg, ?_⟩
  linear_combination hf' + hg'

/-- Damping transfers weak exponential bounds to the solution, uniformly in
the length of the time interval. -/
theorem growth (hab : a ≤ b) {η M N : ℝ} (hη : 0 ≤ η) (hδ : η < δ)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (h : ∀ t ∈ Icc a b, DampedAt δ F t (N * exp (η * |t|)))
    (ha : F a ≤ M * exp (η * |a|)) :
    F b ≤ (M + N / (δ - η)) * exp (η * |b|) := by
  let B := M + N / (δ - η)
  have hB : M ≤ B := le_add_of_nonneg_right (div_nonneg hN (sub_nonneg.mpr hδ.le))
  have hN' : N ≤ B * (δ - η) :=
    (div_le_iff₀ (sub_pos.mpr hδ)).mp (le_add_of_nonneg_left hM)
  -- Compare with an exponential barrier adapted to the target time b.
  let P t := exp (η * (|b| + (b - t)))
  have hP (t) (ht : t ≤ b) : exp (η * |t|) ≤ P t := by
    have : |t| ≤ |b| + (b - t) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr ht)] using abs_sub b (b - t)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this hη)
  suffices F b ≤ B * P b by simpa [P] using this
  refine compare (G := fun t => B * P t) (src := fun t => N * exp (η * |t|)) hab h ?_ ?_
  · intro t ht
    refine ⟨_, (((((hasDerivAt_id' t).const_sub b).const_add |b|).const_mul η).exp.const_mul B), ?_⟩
    calc
      _ ≤ (B * (δ - η)) * P t :=
        mul_le_mul hN' (hP _ ht.2) (Real.exp_pos _).le (hN.trans hN')
      _ = _ := by dsimp [P]; ring
  · exact ha.trans (mul_le_mul hB (hP _ hab) (Real.exp_pos _).le (hM.trans hB))

end DampedAt

/-- Bundle regularity, compact spatial support, positivity on a slice. -/
structure FluxSlice (J : V 4 → V 4) (t : ℝ) (S : Set (V 3)) : Prop where
  smooth (z) : ContDiffAt ℝ 1 J (tx t z)
  bounded : ∃ K : Set (V 3), IsCompact K ∧
    ∀ᶠ s in 𝓝 t, ∀ z, z ∉ K → J (tx s z) = 0
  compact : IsCompact S
  outside (z) : z ∉ S → J =ᶠ[𝓝 (tx t z)] (fun _ => 0)
  nonneg (z) : 0 ≤ J (tx t z) 0

namespace FluxSlice

variable {J : V 4 → V 4} {t : ℝ} {S : Set (V 3)}

theorem continuous (h : FluxSlice J t S) :
    Continuous (fun z : V 3 => J (tx t z) 0) :=
  continuous_iff_continuousAt.mpr fun z =>
    (contDiffAt_pi.mp (h.smooth z) 0).continuousAt.comp
      (((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)

theorem outside_zero (h : FluxSlice J t S) {z} (hz : z ∉ S) : J (tx t z) 0 = 0 :=
  congrFun (h.outside z hz).self_of_nhds _

theorem outside_div (h : FluxSlice J t S) {z} (hz : z ∉ S) : currentDiv J (tx t z) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : (fun x => J x i) =ᶠ[𝓝 (tx t z)] (fun _ => 0) :=
    (h.outside z hz).mono fun _ he => congrFun he i
  rw [he.fderiv_eq]; simp

theorem integrable (h : FluxSlice J t S) :
    Integrable (fun z : V 3 => J (tx t z) 0) :=
  intCompact h.compact (fun _ => h.continuous.continuousAt) (fun _ => h.outside_zero)

theorem damped (h : FluxSlice J t S) {e : V 3 → ℝ} {δ : ℝ} (he : IntegrableOn e S)
    (hle : ∀ z ∈ S, currentDiv J (tx t z) + δ * J (tx t z) 0 ≤ e z) :
    DampedAt δ (flux J) t (∫ z in S, e z) := by
  obtain ⟨K, hK, hsupp⟩ := h.bounded
  obtain ⟨hJ, hd, df⟩ := flux_deriv h.smooth hK hsupp
  refine ⟨_, df, ?_⟩
  have ho z (hz : z ∉ S) : currentDiv J (tx t z) + δ * J (tx t z) 0 = 0 := by
    simp [h.outside_zero hz, h.outside_div hz]
  unfold flux
  rw [← integral_const_mul, ← integral_add hd (hJ.const_mul δ),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
  exact setIntegral_mono_on (hd.add (hJ.const_mul δ)).integrableOn he h.compact.measurableSet hle

theorem cap (h : FluxSlice J t S) {C : ℝ} (hC : ∀ z ∈ S, J (tx t z) 0 ≤ C) :
    flux J t ≤ volume.real S * C := by
  unfold flux
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => h.outside_zero),
    ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on h.integrable.integrableOn
    (continuousOn_const.integrableOn_compact h.compact) h.compact.measurableSet hC

theorem eq_zero (h : FluxSlice J t S) (hf : flux J t ≤ 0) (z) : J (tx t z) 0 = 0 :=
  by_contra fun hz => hf.not_gt
    (integral_pos_of_integrable_nonneg_nonzero h.continuous h.integrable h.nonneg hz)

theorem lower (h : FluxSlice J t S) {Q : Set (V 3)} (hQ : MeasurableSet Q)
    {C : ℝ} (hC : 0 ≤ C) {g : V 3 → ℝ} (hg : IntegrableOn g Q)
    (hle : ∀ z ∈ Q, g z ≤ C * J (tx t z) 0) :
    (∫ z in Q, g z) ≤ C * flux J t := by
  unfold flux
  rw [← integral_const_mul]
  have hJ := h.integrable.const_mul C
  exact (setIntegral_mono_on hg hJ.integrableOn hQ hle).trans
    (setIntegral_le_integral hJ (.of_forall fun z => mul_nonneg hC (h.nonneg z)))

end FluxSlice

end

/-! ## Gate estimates -/

section
namespace Energy

/-- Fixed choices shared across slices and across the approximating sequence. -/
structure Setup (R : Region) (K δ T r : ℝ) where
  Kpos : 0 < K
  dpos : 0 < δ
  rpos : 0 < r
  /-- The cutoff. -/
  χ : V 4 → ℝ
  smooth : ContDiff ℝ 1 χ
  range (x) : χ x ∈ Icc 0 1
  zero (x) : R.rho x < r / 2 → χ x = 0
  one (x) : r ≤ R.rho x → χ x = 1
  sign (x v) : fderiv ℝ R.rho x v ≤ 0 → fderiv ℝ χ x v ≤ 0
  G : ℝ
  Gpos : 0 < G
  grad : ∀ x ∈ R.K, ‖fderiv ℝ χ x‖ ≤ G
  B : ℝ
  Bpos : 0 < B
  volume_bound (t) : volume.real (R.slice (r / 2) t) ≤ B

variable {R : Region} {K δ T r : ℝ}

theorem setup (R : Region) (hK : 0 < K) (hd : 0 < δ) (T : ℝ) (hr : 0 < r) :
    Nonempty (Setup R K δ T r) := by
  obtain ⟨φ, cs, cm, cz, cu, cb⟩ := exists_transition (half_lt_self hr)
  let χ := φ ∘ R.rho
  have smooth : ContDiff ℝ 1 χ := (cs.comp R.smooth).of_le (by simp)
  have per : (fun x => χ (x + R.step)) = χ :=
    funext fun x => congrArg φ (R.periodic x)
  have dp : Function.Periodic (fderiv ℝ χ) R.step := by
    intro x
    rw [← fderiv_comp_add_right, per]
  obtain ⟨G, hG⟩ := R.cell_compact.exists_bound_of_continuousOn
    (smooth.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨B, hB, hb⟩ := R.slice_vol_le
  refine ⟨⟨hK, hd, hr, χ, smooth, fun _ => cb _, fun _ h => cz _ h.le, fun _ => cu _,
    ?_, max 1 G, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    ?_, B, hB, hb _ (half_pos hr).le⟩⟩
  · intro x v hv
    have dφ := (cs.differentiable (by simp) (R.rho x)).hasDerivAt
    unfold χ
    rw [(dφ.comp_hasFDerivAt x (R.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
    exact mul_nonpos_of_nonneg_of_nonpos cm.deriv_nonneg hv
  · apply R.periodic_all
    · intro x
      beta_reduce
      rw [dp x]
    · exact fun x hx => (hG x hx).trans (le_max_right ..)

namespace Setup

variable (A : Setup R K δ T r)

def loss (_ : Setup R K δ T r) (t : ℝ) := (K + δ) * exp (t - T)
def w (t : ℝ) := exp (-A.loss t)
def W (x : V 4) := A.w (x 0) * A.χ x
def localize (J : V 4 → V 4) (x) := A.W x • J x

theorem w_antitone : Antitone A.w := by
  intro t t' h
  have hpos := add_pos A.Kpos A.dpos
  unfold w loss
  gcongr

theorem w_pos (t) : 0 < A.w t := Real.exp_pos _

theorem loss_pos (t) : 0 < A.loss t :=
  mul_pos (add_pos A.Kpos A.dpos) (Real.exp_pos _)

theorem w_le (t) : A.w t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (A.loss_pos t).le)

theorem W_nonneg (x) : 0 ≤ A.W x := mul_nonneg (A.w_pos _).le (A.range x).1

theorem W_le (x) : A.W x ≤ 1 :=
  (mul_le_of_le_one_left (A.range x).1 (A.w_le _)).trans (A.range x).2

theorem smooth_w : ContDiff ℝ 1 (fun x : V 4 => A.w (x 0)) := by
  unfold w loss
  fun_prop

theorem smooth_W : ContDiff ℝ 1 A.W := A.smooth_w.mul A.smooth

theorem dW (x v) :
    fderiv ℝ A.W x v =
      A.w (x 0) * fderiv ℝ A.χ x v - A.loss (x 0) * A.W x * v 0 := by
  let p : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd (t) : HasDerivAt A.loss (A.loss t) t := by
    unfold loss
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const T).exp.const_mul (K + δ))
  have hw (t) : HasDerivAt A.w (A.w t * -A.loss t) t := (hd t).neg.exp
  have hwp : HasFDerivAt (fun x : V 4 => A.w (x 0))
      ((A.w (x 0) * -A.loss (x 0)) • p) x :=
    (hw (p x)).comp_hasFDerivAt x p.hasFDerivAt
  unfold W
  rw [fderiv_fun_mul hwp.differentiableAt (A.smooth.differentiable one_ne_zero x), hwp.fderiv]
  simp only [p, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

variable {J : V 4 → V 4} {x : V 4} {s e S : ℝ}

/-- The pre-localization damping inequality, allowing the loss. -/
theorem damp (h : CurrentBounds K δ (x 0 ≤ T) s e J x) :
    currentDiv J x + (δ - A.loss (x 0)) * J x 0 ≤ K * e ^ 2 := by
  by_cases deep : x 0 ≤ T
  · linear_combination h.decay deep +
      (mul_nonneg (A.loss_pos (x 0)).le (h.nonneg A.Kpos))
  · have hl : K + δ ≤ A.loss (x 0) := le_mul_of_one_le_right (add_pos A.Kpos A.dpos).le
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr (not_le.mp deep).le))
    linear_combination h.coarse + (mul_le_mul_of_nonneg_right hl (h.nonneg A.Kpos))

/-- Pointwise damping after localization, given a bound `S` for `s ^ 2` on the inflow. -/
theorem damp_local (hx : x ∈ R.K) (h : CurrentBounds K δ (x 0 ≤ T) s e J x)
    (ho : x ∉ R.inflow → fderiv ℝ R.rho x (J x) ≤ 0)
    (hS : 0 ≤ S) (hi : x ∈ R.inflow → s ^ 2 ≤ S) :
    currentDiv (A.localize J) x + δ * A.localize J x 0 ≤ K * e ^ 2 + A.G * (K * S) := by
  have hs' := mul_nonneg A.Gpos.le (mul_nonneg A.Kpos.le hS)
  have hg : fderiv ℝ A.χ x (J x) ≤ A.G * (K * S) := by
    by_cases hin : x ∈ R.inflow
    · calc
        _ ≤ ‖fderiv ℝ A.χ x (J x)‖ := le_abs_self _
        _ ≤ _ := ((fderiv ℝ A.χ x).le_opNorm _).trans (mul_le_mul (A.grad x hx)
              (h.upper.trans (mul_le_mul_of_nonneg_left (hi hin) A.Kpos.le))
              (norm_nonneg _) A.Gpos.le)
    · exact (A.sign _ _ (ho hin)).trans hs'
  unfold localize
  rw [currentDiv_smul (A.smooth_W.differentiable one_ne_zero x)
    (h.smooth.differentiableAt one_ne_zero), A.dW, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (mul_le_mul_of_nonneg_left (A.damp h) (A.W_nonneg x)) +
    (mul_le_mul_of_nonneg_right (A.W_le x) (mul_nonneg A.Kpos.le (sq_nonneg e))) +
    (mul_le_mul_of_nonneg_left hg (A.w_pos (x 0)).le) +
    (mul_le_mul_of_nonneg_right (A.w_le (x 0)) hs')

theorem upper (h : CurrentBounds K δ (x 0 ≤ T) s e J x) :
    A.localize J x 0 ≤ K * s ^ 2 :=
  calc A.W x * J x 0
    _ ≤ J x 0 := mul_le_of_le_one_left (h.nonneg A.Kpos) (A.W_le x)
    _ ≤ ‖J x‖ := (le_abs_self _).trans (norm_le_pi_norm (J x) 0)
    _ ≤ _ := h.upper

theorem lower (h : CurrentBounds K δ (x 0 ≤ T) s e J x) {hi : ℝ} (ht : x 0 ≤ hi)
    (hr : r ≤ R.rho x) :
    s ^ 2 ≤ (K / A.w hi) * A.localize J x 0 := by
  change s ^ 2 ≤ (K / A.w hi) * (A.W x * J x 0)
  unfold W
  rw [A.one x hr, mul_one, ← mul_assoc]
  refine h.lower.trans (mul_le_mul_of_nonneg_right ?_ (h.nonneg A.Kpos))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (A.w_pos hi)).mpr
    (mul_le_mul_of_nonneg_left (A.w_antitone ht) A.Kpos.le)

theorem outside (hx : R.rho x < r / 2) : A.localize J =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [R.smooth.continuous.continuousAt.eventually_lt_const hx] with y hy
  simp [localize, W, A.zero _ hy]

end Setup

/-- Hypotheses on a single slice. -/
structure OnSlice (R : Region) (K δ T : ℝ)
    (s e : V 4 → ℝ) (J : V 4 → V 4) (t : ℝ) : Prop where
  current (x : V 4) : x ∈ R.K → x 0 = t →
    CurrentBounds K δ (x 0 ≤ T) (s x) (e x) J x
  out (x : V 4) : x ∈ R.K → x 0 = t → x ∉ R.inflow → fderiv ℝ R.rho x (J x) ≤ 0

namespace OnSlice

variable {s e : V 4 → ℝ} {J : V 4 → V 4} {t : ℝ}
variable (h : OnSlice R K δ T s e J t) (A : Setup R K δ T r)
include h

theorem clipped : FluxSlice (A.localize J) t (R.slice (r / 2) t) where
  smooth z := by
    by_cases hz : tx t z ∈ R.K
    · exact A.smooth_W.contDiffAt.smul (h.current _ hz rfl).smooth
    · have ho := A.outside (J := J) ((not_le.mp hz).trans (half_pos A.rpos))
      exact contDiffAt_const.congr_of_eventuallyEq ho
  bounded := by
    obtain ⟨C, hC⟩ := R.bounded
    refine ⟨Metric.closedBall 0 C, isCompact_closedBall _ _, .of_forall fun u z hz => ?_⟩
    have ho : ¬ 0 ≤ R.rho (tx u z) := fun h0 => hz (mem_closedBall_zero_iff.mpr
      (by simpa using hC _ h0))
    exact (A.outside ((not_le.mp ho).trans (half_pos A.rpos))).self_of_nhds
  compact := R.slice_compact (half_pos A.rpos).le _
  outside _ hz := A.outside (not_le.mp hz)
  nonneg z := by
    by_cases hz : tx t z ∈ R.K
    · exact mul_nonneg (A.W_nonneg _) ((h.current _ hz rfl).nonneg A.Kpos)
    · rw [(A.outside ((not_le.mp hz).trans (half_pos A.rpos))).self_of_nhds]
      exact le_rfl

theorem cap {S : ℝ} (hS : 0 ≤ S) (hs : ∀ x ∈ R.K, x 0 = t → s x ^ 2 ≤ S) :
    flux (A.localize J) t ≤ A.B * (K * S) := by
  refine le_trans ((h.clipped A).cap (C := K * S) fun z hz => ?_)
    (mul_le_mul_of_nonneg_right (A.volume_bound t) (mul_nonneg A.Kpos.le hS))
  have hx : tx t z ∈ R.K := (half_pos A.rpos).le.trans hz
  exact (A.upper (h.current _ hx rfl)).trans
    (mul_le_mul_of_nonneg_left (hs _ hx rfl) A.Kpos.le)

theorem damped {S : ℝ} (hS : 0 ≤ S)
    (hs : ∀ x ∈ R.K, x 0 = t → x ∈ R.inflow → s x ^ 2 ≤ S)
    (he : IntegrableOn (fun z => e (tx t z) ^ 2) (R.slice (r / 2) t)) :
    DampedAt δ (flux (A.localize J)) t
      (K * (∫ z in R.slice (r / 2) t, e (tx t z) ^ 2) + A.B * (A.G * (K * S))) := by
  have hi : IntegrableOn (fun _ => A.G * (K * S)) (R.slice (r / 2) t) :=
    continuousOn_const.integrableOn_compact (h.clipped A).compact
  refine ((h.clipped A).damped ((he.const_mul K).add hi) (fun z hz => ?_)).mono ?_
  · have hx : tx t z ∈ R.K := (half_pos A.rpos).le.trans hz
    exact A.damp_local hx (h.current _ hx rfl) (h.out _ hx rfl) hS (hs _ hx rfl)
  · simp only [Pi.add_apply]
    rw [integral_add (he.const_mul K) hi, integral_const_mul, setIntegral_const]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (A.volume_bound t)
      (mul_nonneg A.Gpos.le (mul_nonneg A.Kpos.le hS)))

theorem lower {hi : ℝ} (ht : t ≤ hi)
    (hs : IntegrableOn (fun z => s (tx t z) ^ 2) (R.slice r t)) :
    (∫ z in R.slice r t, s (tx t z) ^ 2) ≤ (K / A.w hi) * flux (A.localize J) t := by
  refine (h.clipped A).lower (R.slice_compact A.rpos.le t).measurableSet
    (div_nonneg A.Kpos.le (A.w_pos hi).le) hs fun z hz => ?_
  exact A.lower (h.current _ (A.rpos.le.trans hz) rfl) ht hz

end OnSlice

theorem vanish {s : V 4 → ℝ} {J : V 4 → V 4} {hi : ℝ}
    (hK : 0 < K) (hd : 0 < δ)
    (h : ∀ t < hi, OnSlice R K δ T s (fun _ => 0) J t)
    (hb : ∃ M, ∀ x ∈ R.K, x 0 < hi → |s x| ≤ M)
    (hin : ∀ x ∈ R.K, x 0 < hi → x ∈ R.inflow → s x = 0)
    (x : V 4) (hx : x ∈ R.K) (ht : x 0 < hi) (hr : 0 < R.rho x) : s x = 0 := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨A⟩ := setup R hK hd T hr
  have hz : flux (A.localize J) (x 0) ≤ 0 := by
    refine DampedAt.ancient (M := A.B * (K * M ^ 2)) hd (fun t ht' => ?_) (fun t ht' => ?_)
    · simpa using (h t (ht'.trans_lt ht)).damped A (show 0 ≤ (0:ℝ) from le_rfl)
        (fun y hy ht'' hin' => by rw [hin y hy (ht'' ▸ ht'.trans_lt ht) hin']; simp) (by simp)
    · exact (h t (ht'.trans_lt ht)).cap A (sq_nonneg M) (fun y hy ht'' =>
        sq_le_sq.mpr ((hM y hy (ht'' ▸ ht'.trans_lt ht)).trans (le_abs_self _)))
  have hz' := ((h _ ht).clipped A).eq_zero hz (sp x)
  rw [tx_sp] at hz'
  have hle := A.lower ((h _ ht).current x hx rfl) ht.le le_rfl
  rw [hz', mul_zero] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

variable {b : Band} {s e : ℕ → V 4 → ℝ} {J : ℕ → V 4 → V 4}

theorem finite_slab (hK : 0 < K) (hd : 0 < δ)
    (h : ∀ n, ∀ t ∈ b.times n, OnSlice R K δ T (s n) (e n) (J n) t)
    (he : SlowSq b R e) (hs : SlowOn (b.feed R) s)
    (hc : ∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (s n) x) :
    SlowSq b R s := by
  rw [slowSq_iff hc]
  intro r hr ε hε
  obtain ⟨A⟩ := setup R hK hd T hr
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min hd hε)
  obtain ⟨hηδ, hηε⟩ := lt_min_iff.mp hη'
  let p (t : ℝ) := exp (η * |t|)
  obtain ⟨S, hS, hfeed⟩ := slowOn_iff.mp (hs.pow 2) η hη
  obtain ⟨E, hE, herr⟩ := (slowSq_iff he.cont).mp he _ (half_pos hr) η hη

  let M := A.B * (K * S)
  let N := K * E + A.B * (A.G * (K * S))
  have hM : 0 < M := mul_pos A.Bpos (mul_pos hK hS)
  have hN : 0 < N := add_pos (mul_pos hK hE) (mul_pos A.Bpos (mul_pos A.Gpos (mul_pos hK hS)))
  let C := M + N / (δ - η)
  have hC : 0 < C := add_pos hM (div_pos hN (sub_pos.mpr hηδ))
  have hw := div_pos hK (A.w_pos b.hi)
  refine ⟨K / A.w b.hi * C, mul_pos hw hC, ?_⟩
  intro n t ht
  have hb (x) (hx : x ∈ b.feed R n) : s n x ^ 2 ≤ S * p (x 0) :=
    (le_abs_self _).trans (hfeed n x hx)
  have hp u : 0 ≤ S * p u := (mul_pos hS (Real.exp_pos _)).le
  have hflux : flux (A.localize (J n)) t ≤ C * p t := by
    refine DampedAt.growth ht.1 hη.le hηδ hM.le hN.le ?_ ?_
    · intro u hu
      have hu' : u ∈ b.times n := ⟨hu.1, hu.2.trans_lt ht.2⟩
      refine ((h n u hu').damped A (hp u) ?_ (he.integrable (half_pos hr).le hu')).mono ?_
      · intro x hx hx0 hin
        rw [← hx0]
        exact hb x ⟨⟨hx0.symm ▸ hu', hx⟩, Or.inl hin⟩
      · unfold N p
        linear_combination mul_le_mul_of_nonneg_left (herr n u hu') hK.le
    · have ha : b.lo n ∈ b.times n := ⟨le_rfl, ht.1.trans_lt ht.2⟩
      unfold M
      rw [mul_assoc, mul_assoc]
      refine (h n _ ha).cap A (hp _) ?_
      intro x hx hx0
      simpa [hx0, p] using hb x ⟨⟨hx0.symm ▸ ha, hx⟩, Or.inr hx0⟩
  rw [mul_assoc]
  refine ((h n t ht).lower A ht.2.le
    (((slice_cont (hc n) hr.le ht).pow 2).integrableOn_compact (R.slice_compact hr.le t))).trans
    (mul_le_mul_of_nonneg_left (hflux.trans (mul_le_mul_of_nonneg_left ?_ hC.le)) hw.le)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hηε.le (abs_nonneg _))

end Energy

public theorem makeEnergyAPI : EnergyAPI where
  finite hK hd hj ho :=
    Energy.finite_slab hK hd (fun n _ ht => {
      current := fun x hx hx0 => hj n x ⟨hx0.symm ▸ ht, hx⟩
      out := fun x hx hx0 => ho n x ⟨hx0.symm ▸ ht, hx⟩
    })
  vanish := by
    intro R s J K δ T hi D hK hd hj ho hb hin x hx
    refine Energy.vanish (R := R) (J := J) (T := T) hK hd (fun t ht => ?_)
      (hb.imp fun _ h _ hx ht => h _ ⟨hx, ht⟩)
      (fun _ hx ht => hin _ ⟨hx, ht⟩) x hx.1 hx.2
    exact ⟨fun y hy hy0 => hj y ⟨hy, hy0.symm ▸ ht⟩, fun y hy hy0 => ho y ⟨hy, hy0.symm ▸ ht⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.makeEnergyAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
