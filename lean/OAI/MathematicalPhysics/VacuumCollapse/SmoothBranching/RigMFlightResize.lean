module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Flight tools

Differentials for rays passed back and forth between physical time
and the inner shrinking chamber (exact conjugacy extending `Cal.Temporal`).
A uniform quantitative lens bound, including at short durations, for
rays under weak convergence.

Used both in flight estimates (Mj) and in setting up legs and varying
them (Nd, Nh).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter Bichar
open scoped Topology ContDiff FastInstances

namespace Cyl

open Real

variable {g : Fabric} {s t : ℝ} {e : Phase} {U : Set (V 4)}

theorem qTime_cd {k : ℕ∞ω} : ContDiff ℝ k qTime := contDiff_id.neg.exp.neg

theorem qTime_neg (t : ℝ) : qTime t < 0 := neg_lt_zero.mpr (exp_pos _)

theorem qTime_neg_log {u : ℝ} (hu : u < 0) : qTime (-log (-u)) = u := by
  rw [qTime, neg_neg, exp_log (neg_pos.mpr hu), neg_neg]

theorem qTime_covers : uIcc (qTime s) (qTime t) ⊆ qTime '' uIcc s t :=
  intermediate_value_uIcc (qTime_cd (k := 0)).continuous.continuousOn

open ContinuousLinearMap in
def resizeL (s : ℝ) : Phase →L[ℝ] Phase :=
  prodMap (exp (-s) • .id ℝ _) (exp s • .id ℝ _)

/-- The analogous rescaling of projectivized state. -/
def pResize (s : ℝ) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.prodMap (exp (-s) • .id ℝ _) (.id ℝ _)

theorem resizeL_apply (s : ℝ) (e : Phase) : resizeL s e = resize s e := rfl

theorem pResize_apply (s : ℝ) (e : Phase) :
    pResize s e = (exp (-s) • e.1, e.2) := rfl

theorem normed_resize (s : ℝ) (e : Phase) :
    normed (resize s e) = pResize s (normed e) := by
  rw [resize, normed, rad_smul, abs_of_pos (exp_pos _), rescale]
  simp only [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', mul_one]
  rfl

theorem resize_neg_cancel (s : ℝ) (e : Phase) : resize (-s) (resize s e) = e := by
  simp only [resize, smul_smul, ← exp_add, neg_neg, neg_add_cancel, add_neg_cancel,
    exp_zero, one_smul, Prod.mk.eta]

theorem resize_cancel_neg (s : ℝ) (e : Phase) : resize s (resize (-s) e) = e := by
  simpa only [neg_neg] using resize_neg_cancel (-s) e

theorem pResize_neg_cancel (s : ℝ) (e : Phase) : pResize (-s) (pResize s e) = e := by
  simp only [pResize_apply, smul_smul, ← exp_add, neg_neg, add_neg_cancel, exp_zero,
    one_smul, Prod.mk.eta]

private theorem through_near (hU : U ⊆ inside) (ht : Through (gi g) U s e t) :
    ∀ᶠ x in 𝓝 e, Through (gi g) inside s x t :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    ((ht.mono hU).eventually inside_open)

variable [ChangeAPI]

theorem phaseD_ray_resize (h : Live g) (hU : U ⊆ inside)
    (ht : Through (gi g) U s e t) (v : Phase) :
    phaseD (ray (met g)) (qTime s) (resize s e) (qTime t) (resize s v) =
      resize t (phaseD (ray (gi g)) s e t v) := by
  have hp := ((through_resize h hU).mpr ht).lives
  have := square (resizeL s).hasFDerivAt (phaseD_deriv hp.cd1)
    (phaseD_deriv ht.lives.cd1) (resizeL t).hasFDerivAt
    ((through_near hU ht).mono fun _ hx => ray_resize h (Subset.refl _) hx) v
  exact this

theorem phaseD_pRay_resize (h : Live g) (hU : U ⊆ inside)
    (ht : Through (gi g) U s e t) (v : Phase) :
    phaseD (pRay (met g)) (qTime s) (resize s e) (qTime t) (resize s v) =
      pResize t (phaseD (pRay (gi g)) s e t v) := by
  have hp := ((through_resize h hU).mpr ht).lives
  have := square (resizeL s).hasFDerivAt (phaseD_deriv hp.p_cd1)
    (phaseD_deriv ht.lives.p_cd1) (pResize t).hasFDerivAt
    ((through_near hU ht).mono fun _ hx => pRay_resize h (Subset.refl _) hx) v
  exact this

end Cyl

namespace Bichar

open Geometry (Lens)
open scoped Matrix

/-! ## Short segments -/

/-- Derivative with respect to initial covector, of secant velocity.
This is the regular scaling of the position derivative, through the
diagonal. -/
def secD (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : V 3 →L[ℝ] V 3 :=
  fderiv ℝ (fun p => secVel g s (e.1, p) t) e.2

variable {g : Met} {s t : ℝ} {e : Phase}

theorem secD_self (g : Met) (s : ℝ) (e : Phase) :
    secD g s e s = fderiv ℝ (vel (g (tx s e.1))) e.2 := by
  simp [secD, secVel]

theorem Lives.secD_mul (h : Lives g s e t) (v : V 3) :
    (t - s) • secD g s e t v = (phaseD (ray g) s e t (0,v)).1 := by
  rcases eq_or_ne s t with rfl | hn
  · simp [phaseD_self]
  simp only [secD, secVel, ite_eq_right hn]
  have hd := (phaseD_deriv h.cd1).comp e.2 (f := fun p => (e.1,p))
    ((hasFDerivAt_const e.1 e.2).prodMk (hasFDerivAt_id _))
  erw [((hd.fst.sub_const e.1).const_smul ((t-s)⁻¹)).fderiv]
  rw [smul_apply, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hn.symm), one_smul]
  rfl

theorem Lives.secD_injective (h : Lives g s e t)
    (hl : Lens g s e t ∨ s = t) :
    Function.Injective ((secD g s e t).prod (dotProductB e.2)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hz : secD g s e t v = 0 := congrArg Prod.fst hv
  have hd : e.2 ⬝ᵥ v = 0 := congrArg Prod.snd hv
  rcases hl with hl | rfl
  · exact hl v hd (by rw [← h.secD_mul, hz, smul_zero])
  rw [secD_self] at hz
  by_contra hne
  have ht := vert_twist h.start.1.sliced h.start.2 (u := v) (by
    intro c hc
    apply hne
    apply dotProduct_self_eq_zero.mp
    nth_rw 1 [hc]
    rw [smul_dotProduct, hd, smul_zero])
  rw [hz, dotProduct_zero] at ht
  exact lt_irrefl _ ht

variable [LensAPI] {ι : Type} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr}
    {U : Set (V 4)} {si ti : ι → ℝ} {ei : ι → Phase}

theorem Weak.secD_limit (hw : Weak l gi ci g U)
    (ht : Through g U s e t) (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e))
    (ht' : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => secD (gi i) (si i) (ei i) (ti i)) l (𝓝 (secD g s e t)) :=
  ((hw.secant ht hs ht' he.fst_nhds).fderiv_right (m := 0) le_rfl).tendsto.comp
    (tendsto_id.prodMk he.snd_nhds)

omit [LensAPI] in
theorem stable_lower {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} (h : Function.Injective L) :
    ∃ C > (0 : ℝ), ∀ᶠ M in 𝓝 L, ∀ x, ‖x‖ ≤ C * ‖M x‖ := by
  obtain ⟨K, -, hK⟩ := L.toLinearMap.injective_iff_antilipschitz.mp h
  obtain ⟨d, hd, hl⟩ := antilipschitzWith_iff_exists_mul_le_norm (f := L) |>.mp ⟨K,hK⟩
  have hpos : 0 < d / 2 := half_pos hd
  refine ⟨_, inv_pos.mpr hpos, ?_⟩
  filter_upwards [Metric.ball_mem_nhds L hpos] with M hM x
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hM
  rw [le_inv_mul_iff₀ hpos]
  have he : ‖L x‖ ≤ d / 2 * ‖x‖ + ‖M x‖ :=
    (norm_le_norm_sub_add (L x) (M x)).trans
      (add_le_add_left ((L-M).le_of_opNorm_le hM.le x) _)
  linarith only [hl x, he]

/-- Uniform quantitative nonfocusing. -/
theorem Weak.lens_bound (hw : Weak l gi ci g U) (ht : Through g U s e t)
    (hl : Lens g s e t ∨ s = t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht' : Tendsto ti l (𝓝 t)) :
    ∃ C > 0, ∀ᶠ i in l, ∀ v, (ei i).2 ⬝ᵥ v = 0 →
      |ti i - si i| * ‖v‖ ≤ C * ‖(phaseD (ray (gi i)) (si i) (ei i) (ti i) (0,v)).1‖ := by
  obtain ⟨C, hC, h⟩ := stable_lower (ht.lives.secD_injective hl)
  have hp := (hw.secD_limit ht hs he ht').prodMk_nhds
    ((dotProductB.continuous.tendsto _).comp he.snd_nhds)
  have hd := ((ContinuousLinearMap.prodL ℝ).continuous.tendsto _).comp hp
  have hm : ∀ᶠ i in l, Through (gi i) U (si i) (ei i) (ti i) :=
    (tendsto_id.prodMk (hs.prodMk_nhds (he.prodMk_nhds ht'))).eventually
      (hw.toLite.eventually_through ht)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd.eventually h, hm] with i hi hm v hv
  rw [← hm.lives.secD_mul, norm_smul, Real.norm_eq_abs, mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hvi : ‖v‖ ≤ C * ‖(secD (gi i) (si i) (ei i) (ti i) v, (ei i).2 ⬝ᵥ v)‖ := hi v
  simpa [hv] using hvi

end Bichar

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
