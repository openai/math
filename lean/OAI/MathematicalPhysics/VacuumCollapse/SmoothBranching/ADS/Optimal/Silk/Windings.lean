module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyPeterCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Grades
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APISilk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Estimates behind Silk: path transport and one-sided smoothing

Used to normalize normal derivatives at the wall without spending a derivative in the
top-order estimate.

* `Sail.lpNorm_bounds`: pullback under a small change is bounded on L² (and conversely,
  locally). We don't need to construct the inverse. The rate of change of the
  integral of a suitably time-cut-off nonnegative quantity along the path is controlled
  in relative size by a divergence, by parts — no boundary data because the path fixes the wall.
* `Joint.dNorm_witness`: compact parameter integrals are estimated in the slab prices.
* `Weight.weave_gain`: family of smoothing operators, averaging along motions of size z
  (so the wall trace can be preserved); differentiation exchanges one z factor for a
  change of kernel.
* `slip`: smooth integrated displacement.

Second half: Slab estimates for changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Silk

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Set CEFE Action Action.Adapter MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma test_flat {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P → E} (h : ∀ {n : ℕ} (g : V n → P), Cm (flat n) ∞ g → Cm (flat n) ∞ (f ∘ g)) :
    ContDiff ℝ ∞ f := by
  let e : P ≃L[ℝ] V (Module.finrank ℝ P) :=
    (Module.finBasis ℝ P).equivFun.toContinuousLinearEquiv
  rw [show f = (f ∘ e.symm) ∘ e from funext fun x => (congrArg f (e.symm_apply_apply x)).symm]
  exact ((cm_flat_iff.mp (h e.symm (cm_flat_iff.mpr e.symm.contDiff))).comp
    e.contDiff)

section
variable [Kinematics] [ChangeAPI]

lemma cd_via {m : ℕ} {M : Mfd m} {s : M → TAlg} (hs : Cm M ∞ s)
    {p : M → ESU} (hp : Cd M ESU ∞ p) : Cd M ESU ∞ (fun x => via (s x) (p x)) :=
  Cd.prodMk (((hs.postcomp smooth_step_time).cd line).add hp.fst)
    ((sph.cd_iff_cm_incl.mpr (hs.postcomp smooth_step_space)).mulS3 hp.snd)

lemma timePath {f : ESU → E} (hf : Cm ESU ∞ f) (q : S3) :
    ContDiff ℝ ∞ (fun x : ℝ × TAlg => f (via x.2 (x.1, q))) :=
  test_flat fun _g hg =>
    hf.comp (cd_via hg.snd ((hg.fst.cd line).prodMk cd_const))

variable {f : ESU → E} {σ : ESU → TAlg}

lemma cm_pull (hf : Cm ESU ∞ f) (hs : Cm ESU ∞ σ) : Cm ESU ∞ (f ∘ moved σ) :=
  hf.comp (fun p => cdAt_moved le_rfl (hs p))

lemma Ederiv_pull (hf : Cm ESU ∞ f) (hs : Cm ESU ∞ σ)
    {p : ESU} (hr : ‖σ p‖ < radius) (i : Fin 4) :
    Ederiv i (f ∘ moved σ) p =
      ∑ j, jacWarp (σ p) (connDiff₀ σ p) j i • Ederiv j f (moved σ p) := by
  rw [← jac_moved (hs.one p) hr]
  exact ESU.isDFrame.frD_comp (hf.one _) (cdAt_moved (by decide) (hs.one p)) i

/-- Differential in the point-fiber parameter. -/
def speed (s b : TAlg) : V 4 :=
  (multiplier s)⁻¹ *ᵥ (tilt s b).e

omit [ChangeAPI] in
lemma col (s : TAlg) (u v : Frm TAlg) (i j : Fin 4) :
    jacWarp s u j i - jacWarp s v j i = speed s (u i - v i) j := by
  simp only [jacWarp, Matrix.mul_apply, speed, Matrix.mulVec, dotProduct, map_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, Matrix.add_apply, Matrix.add_apply, add_sub_add_left_eq_sub]
  rfl

private lemma spacetime_test (hf : Cm ESU ∞ f) (q : S3)
    {t : ℝ} {s : TAlg} (hr : ‖s‖ < radius) (b : TAlg) :
    ∃ u : Frm TAlg, u 0 = b + (ESU.A₀ 0).br s ∧
      fderiv ℝ (fun x => f (via x.2 (x.1, q))) (t, s) (1, b) =
      ∑ j, jacWarp s u j 0 • Ederiv j f (via s (t, q)) := by
  let σ (p : ESU) := s + (p.1 - t) • b
  have hs : Cm ESU ∞ σ := cm_const.add (((cd_fst reg_line).cm.sub cm_const).smul cm_const)
  have e : σ (t, q) = s := by simp [σ]
  have d : HasDerivAt (fun t => σ (t, q)) b t := by
    simpa only [one_smul] using ((((hasDerivAt_id' t).sub_const t).smul_const b).const_add s)
  refine ⟨connDiff₀ σ (t, q), ?_, ?_⟩
  · change Ederiv 0 σ _ + (ESU.A₀ 0).br (σ (t, q)) = _
    rw [(hasDerivAt_Ederiv (hs.one _)).unique d, e]
  have dp := hasDerivAt_Ederiv ((cm_pull hf hs).one (t, q))
  rw [Ederiv_pull hf hs (e.symm ▸ hr), e, moved, e] at dp
  apply HasDerivAt.unique _ dp
  exact HasFDerivAt.comp_hasDerivAt_of_eq t
    ((timePath hf q).differentiable (by decide) (t, s)).hasFDerivAt
    ((hasDerivAt_id' t).prodMk d) (by rw [e])

/-- Vertical derivative, obtained by testing time-dependent changes, with
and without vertical slope: subtract to isolate derivative w.r.t. parameter. -/
lemma speed_fderiv (hf : Cm ESU ∞ f) (p : ESU) {s : TAlg} (hr : ‖s‖ < radius)
    (b : TAlg) :
    fderiv ℝ (fun c => f (via c p)) s b =
      ∑ j, speed s b j • Ederiv j f (via s p) := by
  rcases p with ⟨t, q⟩
  let L := fderiv ℝ (fun x => f (via x.2 (x.1, q))) (t, s)
  obtain ⟨u, eu, hu⟩ := spacetime_test hf q (t := t) hr b
  obtain ⟨v, ev, hv⟩ := spacetime_test hf q (t := t) hr 0
  calc
    _ = L (0, b) := by
      have d := ((timePath hf q).differentiable (by decide) (t, s)).hasFDerivAt.comp s
        ((hasFDerivAt_const t s).prodMk (hasFDerivAt_id s))
      exact DFunLike.congr_fun d.fderiv b
    _ = L (1, b) - L (1, 0) := by rw [← map_sub]; simp
    _ = _ := by
      unfold L
      rw [hu, hv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, col, eu, ev, add_sub_add_right_eq_sub, sub_zero]

lemma smooth_fiber (hf : Cm ESU ∞ f) (p : ESU) :
    ContDiff ℝ ∞ (fun c => f (via c p)) :=
  (timePath hf p.2).comp (contDiff_const.prodMk contDiff_id)

/-- Lift one spacetime variation into parameter space: the parameter derivative
will produce just the required Jacobian column. -/
def rider (s : TAlg) (u : Frm TAlg) (i : Fin 4) : TAlg :=
  (tilt s).symm (0, ESU.leg i, 0, 0) + u i

omit [ChangeAPI] in
set_option backward.isDefEq.respectTransparency.types false in
lemma speed_rider (s : TAlg) (u : Frm TAlg) (i j : Fin 4) :
    speed s (rider s u i) j = jacWarp s u j i := by
  simp only [speed, rider, map_add, LinearEquiv.apply_symm_apply, jacWarp, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.add_apply, Matrix.one_apply]
  rw [← Pi.single_apply]
  rfl

lemma rider_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg => rider x.1 x.2 i) :=
  (smooth_tilt_symm.comp (contDiff_fst.prodMk contDiff_const)).add
    ((contDiff_apply ℝ TAlg i).comp contDiff_snd)

lemma speed_smooth : ContDiff ℝ ∞ (fun x : TAlg × TAlg => speed x.1 x.2) := by
  apply contDiff_pi.mpr
  intro j
  have : (fun x : TAlg × TAlg => speed x.1 x.2 j) =
      fun x => jacWarp x.1 (fun _ => x.2) j 0 - jacWarp x.1 (fun _ => 0) j 0 := by
    funext x; rw [col]; simp
  rw [this]
  suffices hs : ∀ (f : TAlg × Frm TAlg → Matrix (Fin 4) (Fin 4) ℝ),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun x : TAlg × TAlg =>
        f (x.1, fun _ => x.2) j 0 - f (x.1, fun _ => 0) j 0) by
    exact hs _ smooth_jacWarp
  intro f hf
  have h := contDiff_matrix.mp hf j 0
  have c : ContDiff ℝ ∞ (fun x : TAlg × TAlg => (x.1, fun _ : Fin 4 => x.2)) :=
    contDiff_fst.prodMk (contDiff_pi.mpr fun _ => contDiff_snd)
  have d : ContDiff ℝ ∞ (fun x : TAlg × TAlg => (x.1, fun _ : Fin 4 => (0 : TAlg))) :=
    contDiff_fst.prodMk contDiff_const
  exact (h.fun_comp c).sub (h.fun_comp d)

end

/-! ## Transport through a path -/

private lemma compactDomain {a b : ℝ} : IsCompact (iSlab (Icc a b)) :=
  isCompact_Icc.prod S3.compact_hemi

private lemma through_integral {F : ℝ → ESU → E} {a b t : ℝ} {g : ESU → E}
    (hF : Cm (line ×ᵐ ESU) ∞ (Function.uncurry F))
    (hg : ∀ p ∈ iSlab (Icc a b), HasDerivAt (fun t => F t p) (g p) t) :
    HasDerivAt (fun t => ∫ p, F t p ∂iSlabVol (Icc a b)) (∫ p, g p ∂iSlabVol (Icc a b)) t := by
  have h p (_ : p ∈ iSlab (Icc a b)) := hF.one (t, p)
  have d := (((cmAt_iff_contDiffAt line).mp
    (cmAt_setIntegral_compact (μ := volESU) (by decide) compactDomain h)).differentiableAt
      (by decide)).hasDerivAt
  rw [← frD_line 0, frD, mderiv_setIntegral_compact_apply compactDomain h] at d
  refine d.congr_deriv (setIntegral_congr_fun compactDomain.measurableSet ?_)
  intro p hp
  change frD line lineFrame 0 (fun t => F t p) t = g p
  rw [frD_line, (hg p hp).deriv]

private lemma slow {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc 0 1, HasDerivAt f (f' t) t)
    (hs : ∀ t ∈ Icc 0 1, |f' t| ≤ f t / 2) :
    f 0 ≤ 2 * f 1 ∧ f 1 ≤ 2 * f 0 := by
  have hc : ContinuousOn f (Icc 0 1) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have h₀ : (0:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h₁ : (1:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, h₀⟩ hc
  have hb y (hy : y ∈ Icc 0 1) : f x ≤ 2 * f y := by
    have hp : f x - f y ≤ f x / 2 := calc
      _ ≤ ‖f x - f y‖ := le_abs_self _
      _ ≤ f x / 2 * ‖x - y‖ :=
        (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht => (hf t ht).hasDerivWithinAt)
          (fun t ht => (hs t ht).trans (by gcongr; exact hm ht)) hy hx
      _ ≤ f x / 2 := mul_le_of_le_one_right ((abs_nonneg _).trans (hs x hx))
        (abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩)
    linarith only [hp]
  exact ⟨(hm h₀).trans (hb _ h₁), (hm h₁).trans (hb _ h₀)⟩

private def drift (v : Fin 4 → ESU → ℝ) (h : ESU → ℝ) (p : ESU) : ℝ :=
  ∑ i, v i p * Ederiv i h p

def leak (v : Fin 4 → ESU → ℝ) (p : ESU) : ℝ :=
  ∑ i, Ederiv i (v i) p

private lemma ibp {a b : ℝ} (hab : a ≤ b) {v : Fin 4 → ESU → ℝ} {h : ESU → ℝ}
    (hv : ∀ i, Cm ESU ∞ (v i)) (hh : Cm ESU ∞ h)
    (wall : ∀ i p, ESU.z p = 0 → v i p = 0)
    (ha : ∀ q, 0 ≤ S3.z q → h (a, q) = 0)
    (hb : ∀ q, 0 ≤ S3.z q → h (b, q) = 0) :
    (∫ p, drift v h p ∂iSlabVol (Icc a b)) =
      -(∫ p, leak v p * h p ∂iSlabVol (Icc a b)) := by
  have wave := integral_Ediv_iSlab hab (fun i p _ => ((hv i).mul hh).one p)
  have ca : Continuous (drift v h) := continuous_finsetSum _ fun i _ =>
    (hv i).continuous.mul (hh.Ederiv _).continuous
  have cb : Continuous (leak v) :=
    continuous_finsetSum _ fun i _ => ((hv i).Ederiv _).continuous
  have eq (p : ESU) : ∑ i, Ederiv i (fun x => v i x * h x) p = leak v p * h p + drift v h p := by
    rw [leak, Finset.sum_mul, drift, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => frD_mul _ ((hv i).one p) (hh.one p) i
  simp_rw [eq] at wave
  rw [eq_neg_iff_add_eq_zero, add_comm, ← integral_add, wave]
  · have ew i t u : v i (t, S3.equator u) = 0 := wall _ _ (S3.z_equator u)
    have et t (ht : ∀ q, 0 ≤ S3.z q → h (t, q) = 0) :
        (∫ q in {q | 0 ≤ S3.z q}, v 0 (t, q) * h (t, q) ∂area3) = 0 := by
      refine Eq.trans ?_ (integral_zero (G := ℝ) (μ := area3.restrict {q | 0 ≤ S3.z q}))
      exact setIntegral_congr_fun S3.compact_hemi.measurableSet
        (fun q hq => by rw [ht q hq, mul_zero])
    rw [et a ha, et b hb]
    simp [ew]
  · exact (cb.mul hh.continuous).continuousOn.integrableOn_compact compactDomain
  · exact ca.continuousOn.integrableOn_compact compactDomain

private lemma small_derivative {a b : ℝ} (hab : a ≤ b) {v : Fin 4 → ESU → ℝ} {h : ESU → ℝ}
    (hv : ∀ i, Cm ESU ∞ (v i)) (hh : Cm ESU ∞ h)
    (wall : ∀ i p, ESU.z p = 0 → v i p = 0)
    (ha : ∀ q, 0 ≤ S3.z q → h (a, q) = 0)
    (hb : ∀ q, 0 ≤ S3.z q → h (b, q) = 0)
    (hn : ∀ p, 0 ≤ h p)
    (hleak : ∀ p ∈ iSlab (Icc a b), |leak v p| ≤ 1 / 2) :
    |∫ p, drift v h p ∂iSlabVol (Icc a b)| ≤ (∫ p, h p ∂iSlabVol (Icc a b)) / 2 := by
  rw [ibp hab hv hh wall ha hb, abs_neg, ← integral_div]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((hh.continuous.div_const _).continuousOn.integrableOn_compact compactDomain) ?_
  refine (ae_restrict_mem compactDomain.measurableSet).mono fun p hp => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn _), div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (hleak p hp) (hn p)

def scale (x : ℝ) := Real.smoothTransition (4*x-1) / x

/-- Regularized inverse. -/
def back (A : Mat 4 4) := scale A.det • A.adjugate

open scoped Topology

lemma back_smooth : ContDiff ℝ ∞ back := by
  have h : ContDiff ℝ ∞ scale := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show x < 1/4 by rw [hx]; norm_num)] with y hy
      rw [scale, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div contDiffAt_id hx
  exact (h.comp contDiff_det).smul contDiff_adjugate

lemma back_mul {A : Mat 4 4} (h : 1 / 2 ≤ A.det) : back A * A = 1 := by
  rw [back, scale, Real.smoothTransition.one_of_one_le (by linarith only [h]), one_div,
    smul_mul_assoc, Matrix.adjugate_mul, inv_smul_smul₀ (by linarith only [h])]

lemma mul_back {A : Mat 4 4} (h : 1 / 2 ≤ A.det) : A * back A = 1 :=
  mul_eq_one_comm.mp (back_mul h)

def adjoint (a : TAlg) : TAlg →L[ℝ] TAlg :=
  LinearMap.toContinuousLinearMap
    { toFun := a.br
      map_add' := by
        intro x y
        apply TAlg.mat_injective
        simp only [TAlg.mat_add, TAlg.mat_br, mul_add, add_mul]
        abel
      map_smul' := by
        intro r x
        apply TAlg.mat_injective
        simp only [RingHom.id_apply, TAlg.mat_smul, TAlg.mat_br, mul_smul_comm,
          smul_mul_assoc, smul_sub] }

lemma connDiff_eq (σ : ESU → TAlg) (p : ESU) (i : Fin 4) :
    connDiff₀ σ p i = Ederiv i σ p + adjoint (ESU.A₀ i) (σ p) := rfl

lemma smooth_diff {σ : ESU → TAlg} (h : Cm ESU ∞ σ) :
    Cm ESU ∞ (connDiff₀ σ) :=
  cm_pi.mpr fun i => (h.Ederiv i).add (h.postcomp (adjoint _).contDiff)

section
variable [Kinematics]

def jac (σ : ESU → TAlg) (p : ESU) := jacWarp (σ p) (connDiff₀ σ p)

/-- Transport field on pullback side along the path. -/
def stream (σ : ESU → TAlg) (t : ℝ) (i : Fin 4) (p : ESU) :=
  (back (jac (t • σ) p) *ᵥ speed (t • σ p) (σ p)) i

/-- Pointwise conditions for transport; parameter needn't be stabilizing. -/
structure Sail (a b : ℝ) (σ : ESU → TAlg) : Prop where
  smooth : Cm ESU ∞ σ
  wall : ∀ p : ESU, ESU.z p = 0 → σ p = 0
  still : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ iSlab (Icc a b),
    ‖t • σ p‖ < radius ∧ 1/2 ≤ (jac (t • σ) p).det ∧
    |(step (t • σ p)).1| ≤ 1/4 ∧ |leak (stream σ t) p| ≤ 1/2

variable [ChangeAPI]

lemma smooth_jac {σ : ESU → TAlg} (h : Cm ESU ∞ σ) :
    Cm ESU ∞ (jac σ) :=
  (h.prodMk (smooth_diff h)).postcomp smooth_jacWarp

lemma smooth_stream {σ : ESU → TAlg} (h : Cm ESU ∞ σ) (t : ℝ) (i : Fin 4) :
    Cm ESU ∞ (stream σ t i) := by
  have h' : Cm ESU ∞ (t • σ) := (cm_const (y := t)).smul h
  exact (((smooth_jac h').postcomp back_smooth).matrix_mulVec
    ((h'.prodMk h).postcomp speed_smooth)).apply i

namespace Sail

variable {a b : ℝ} {σ : ESU → TAlg} {p : ESU}

omit [ChangeAPI] in
lemma path_smooth (h : Sail a b σ) (t : ℝ) : Cm ESU ∞ (t • σ) :=
  (cm_const (y := t)).smul h.smooth

omit [ChangeAPI] in
lemma stream_wall (h : Sail a b σ) (t : ℝ) (i : Fin 4) (p : ESU) (hp : ESU.z p = 0) :
    stream σ t i p = 0 := by
  rw [stream, h.wall _ hp, speed, map_zero, show (0 : TAlg).e = 0 from rfl, Matrix.mulVec_zero,
    Matrix.mulVec_zero]
  rfl

lemma path_rate {f : ESU → E} (hf : Cm ESU ∞ f)
    (σ : ESU → TAlg) {t : ℝ} (hr : ‖t • σ p‖ < radius) :
    HasDerivAt (fun z => f (moved (z • σ) p))
      (∑ j, speed (t • σ p) (σ p) j • Ederiv j f (moved (t • σ) p)) t := by
  have d : HasDerivAt (fun z : ℝ => z • σ p) (σ p) t := by
    simpa using (hasDerivAt_id' t).smul_const (σ p)
  exact (((smooth_fiber hf p).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
    t d).congr_deriv (speed_fderiv hf p hr _)

private lemma drift_rate (h : Sail a b σ) {f : ESU → ℝ} (hf : Cm ESU ∞ f)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hp : p ∈ iSlab (Icc a b)) :
    HasDerivAt (fun z => f (moved (z • σ) p))
      (drift (stream σ t) (f ∘ moved (t • σ)) p) t := by
  obtain ⟨hr, hd, _⟩ := h.still t ht p hp
  refine (path_rate hf σ hr).congr_deriv ?_
  let u := jac (t • σ) p
  let v (i) := stream σ t i p
  have e : u *ᵥ v = speed (t • σ p) (σ p) := by
    unfold v stream
    rw [Matrix.mulVec_mulVec, mul_back hd, Matrix.one_mulVec]
  rw [← e, drift]
  simp_rw [Ederiv_pull hf (h.path_smooth t) hr, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (u j i), mul_assoc]; rfl

lemma cm_path (h : Sail a b σ) {f : ESU → E} (hf : Cm ESU ∞ f) :
    Cm (line ×ᵐ ESU) ∞ (fun x => f (moved (x.1 • σ) x.2)) := by
  have fst : Cm (line ×ᵐ ESU) ∞ (fun x => (x.1 : ℝ)) := (cd_fst reg_line).cm
  have snd : Cd (line ×ᵐ ESU) ESU ∞ Prod.snd := cd_snd ESU.reg
  exact hf.comp (cd_via (fst.smul (h.smooth.comp snd)) snd)

omit [ChangeAPI] in
lemma time (h : Sail a b σ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hp : p ∈ iSlab (Icc a b)) : |(moved (t • σ) p).1 - (p.1 : ℝ)| ≤ (1:ℝ) / 4 := by
  change |(step (t • σ p)).1 + p.1 - p.1| ≤ _
  rw [add_sub_cancel_right]
  exact (h.still t ht p hp).2.2.1

/-- Two-sided integral comparison for integrand already cut off in time. -/
private lemma compare (h : Sail a b σ) (hab : a ≤ b) {f : ESU → ℝ}
    (hf : Cm ESU ∞ f) (hn : ∀ p, 0 ≤ f p)
    (hs : ∀ p : ESU, p.1 ≤ a+1/4 ∨ b-1/4 ≤ p.1 → f p = 0) :
    let μ := iSlabVol (Icc a b)
    (∫ p, f p ∂μ) ≤ 2 * (∫ p, f (moved σ p) ∂μ) ∧
    (∫ p, f (moved σ p) ∂μ) ≤ 2 * (∫ p, f p ∂μ) := by
  intro μ
  let F (t : ℝ) := f ∘ moved (t • σ)
  have e₀ : F 0 = f := by
    funext p
    unfold F
    rw [zero_smul, Function.comp_apply, moved, Pi.zero_apply, via_zero]
  have e₁ : F 1 = f ∘ moved σ := by unfold F; rw [one_smul]
  change (∫ p, f p ∂μ) ≤ 2 * (∫ p, (f ∘ moved σ) p ∂μ) ∧
    (∫ p, (f ∘ moved σ) p ∂μ) ≤ 2 * (∫ p, f p ∂μ)
  rw [← e₁, ← e₀]
  apply slow (f := fun t => ∫ p, F t p ∂μ)
    (f' := fun t => ∫ p, drift (stream σ t) (F t) p ∂μ)
    (fun t ht => through_integral (F := F) (h.cm_path hf) (fun _ hp => h.drift_rate hf ht hp))
  intro t ht
  refine small_derivative hab (smooth_stream h.smooth t) (cm_pull hf (h.path_smooth t))
    (h.stream_wall t) (fun q hq => hs _ (Or.inl ?_)) (fun q hq => hs _ (Or.inr ?_))
    (fun _ => hn _) (fun _ hp => (h.still t ht _ hp).2.2.2)
  · exact (sub_le_iff_le_add'.mp
      (abs_le.mp (h.time (p := (a, q)) ht ⟨left_mem_Icc.mpr hab, hq⟩)).2)
  · have h₀ := (abs_le.mp (h.time (p := (b, q)) ht ⟨right_mem_Icc.mpr hab, hq⟩)).1
    change -(1/4:ℝ) ≤ _ - b at h₀
    linarith only [h₀]

omit [Kinematics] [ChangeAPI] in
private lemma window (a b : ℝ) :
    ∃ k : ESU → ℝ, Cm ESU ∞ k ∧ (∀ p, k p ∈ Icc 0 1) ∧
      (∀ p : ESU, p.1 ≤ a+1/4 ∨ b-1/4 ≤ p.1 → k p = 0) ∧
      ∀ p : ESU, p.1 ∈ Icc (a+1/2) (b-1/2) → k p = 1 := by
  let k (x : ℝ) := Real.smoothTransition (4*(x-a)-1) * Real.smoothTransition (4*(b-x)-1)
  have sm : ContDiff ℝ ∞ k :=
    (Real.smoothTransition.contDiff.fun_comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.fun_comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))
  refine ⟨_, (cd_fst reg_line).cm.postcomp sm, fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)⟩
  · rcases hp with h|h
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith))
  · change k p.1 = 1
    unfold k
    rw [Real.smoothTransition.one_of_one_le (by linarith [hp.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hp.2]), one_mul]

lemma integral_bounds (h : Sail a b σ) (hab : a ≤ b) {c d : ℝ}
    (hc : a+1 ≤ c) (hd : d ≤ b-1)
    {f : ESU → ℝ} (hf : Cm ESU ∞ f) (hn : ∀ p, 0 ≤ f p) :
    (∫ p, f p ∂iSlabVol (Icc c d)) ≤
      2 * (∫ p, f (moved σ p) ∂iSlabVol (Icc a b)) ∧
    (∫ p, f (moved σ p) ∂iSlabVol (Icc c d)) ≤
      2 * (∫ p, f p ∂iSlabVol (Icc a b)) := by
  obtain ⟨k, hk, kb, k0, k1⟩ := window a b
  have nn p : 0 ≤ k p * f p := mul_nonneg (kb p).1 (hn p)
  have sub : iSlab (Icc c d) ⊆ iSlab (Icc a b) :=
    fun _ hp => ⟨Icc_subset_Icc (by linarith) (by linarith) hp.1, hp.2⟩
  have sand (m : ESU → ESU) (hm : Continuous m)
      (hs : ∀ p ∈ iSlab (Icc a b), |(m p).1 - (p.1 : ℝ)| ≤ (1:ℝ)/4) :
      (∫ p, f (m p) ∂iSlabVol (Icc c d)) ≤
        (∫ p, k (m p) * f (m p) ∂iSlabVol (Icc a b)) ∧
      (∫ p, k (m p) * f (m p) ∂iSlabVol (Icc a b)) ≤
        (∫ p, f (m p) ∂iSlabVol (Icc a b)) := by
    have hi : IntegrableOn (fun p => k (m p) * f (m p)) (iSlab (Icc a b)) volESU :=
      ((hk.mul hf).continuous.comp hm).continuousOn.integrableOn_compact compactDomain
    constructor
    · refine le_of_eq_of_le ?_
        (setIntegral_mono_set hi (.of_forall (fun p => nn _)) (.of_forall sub))
      refine setIntegral_congr_fun compactDomain.measurableSet fun p hp => ?_
      rw [k1, one_mul]
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hs p (sub hp))
      exact ⟨by linarith only [h₁, hc, hp.1.1], by linarith only [h₂, hd, hp.1.2]⟩
    · exact integral_mono hi
        ((hf.continuous.comp hm).continuousOn.integrableOn_compact compactDomain)
        (fun p => mul_le_of_le_one_left (hn _) (kb _).2)
  obtain ⟨l, r⟩ := h.compare hab (hk.mul hf) nn
    (fun p hp => mul_eq_zero_of_left (k0 p hp) _)
  obtain ⟨l₀, r₀⟩ := sand id continuous_id (by intro p hp; norm_num)
  obtain ⟨l₁, r₁⟩ := sand (moved σ)
    (continuous_iff_continuousAt.mpr fun p =>
      (cdAt_moved le_rfl (h.smooth p)).continuousAt)
    (fun p hp => by simpa using h.time (right_mem_Icc.mpr zero_le_one) hp)
  exact ⟨l₀.trans (l.trans (mul_le_mul_of_nonneg_left r₁ (by norm_num))),
    l₁.trans (r.trans (mul_le_mul_of_nonneg_left r₀ (by norm_num)))⟩

omit [Kinematics] [ChangeAPI] in
private lemma measuring (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (q : E → ℝ) (c d : ℝ), ContDiff ℝ ∞ q ∧ (∀ x, 0 ≤ q x) ∧
      0 ≤ c ∧ 0 ≤ d ∧ ∀ x, ‖x‖ ^ 2 ≤ c * q x ∧ q x ≤ d * ‖x‖ ^ 2 := by
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  refine ⟨fun x => ‖e x‖ ^ 2, ‖e.symm.toContinuousLinearMap‖ ^ 2,
    ‖e.toContinuousLinearMap‖ ^ 2, ?_, fun x => sq_nonneg _, sq_nonneg _, sq_nonneg _, fun x => ?_⟩
  · simp_rw [← real_inner_self_eq_norm_sq]
    exact ((innerSL ℝ).contDiff.comp e.contDiff).clm_apply e.contDiff
  · rw [← mul_pow, ← mul_pow]
    exact ⟨pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using e.symm.toContinuousLinearMap.le_opNorm (e x)) _,
      pow_le_pow_left₀ (norm_nonneg _) (e.toContinuousLinearMap.le_opNorm x) _⟩

omit [Kinematics] [ChangeAPI] [NormedSpace ℝ E] in
private lemma lp_bound {q : E → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (hq : Continuous q)
    (h : ∀ x, ‖x‖ ^ 2 ≤ C * q x ∧ q x ≤ D * ‖x‖ ^ 2)
    {c d : ℝ} {f g : ESU → E} (hf : Continuous f) (hg : Continuous g)
    (hfg : (∫ p, q (f p) ∂iSlabVol (Icc a b)) ≤ 2 * ∫ p, q (g p) ∂iSlabVol (Icc c d)) :
    lpNorm f 2 (iSlabVol (Icc a b)) ≤ √(C * (2 * D)) * lpNorm g 2 (iSlabVol (Icc c d)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_mul' _ (integral_nonneg fun _ => sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [mul_assoc, mul_assoc]
  calc
    _ ≤ C * (∫ p, q (f p) ∂iSlabVol (Icc a b)) := by
      rw [← integral_const_mul]
      exact integral_mono ((hf.norm.pow _).continuousOn.integrableOn_compact compactDomain)
        ((continuous_const.mul (hq.comp hf)).continuousOn.integrableOn_compact compactDomain)
        (fun p => (h _).1)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      refine hfg.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← integral_const_mul]
      exact integral_mono ((hq.comp hg).continuousOn.integrableOn_compact compactDomain)
        ((continuous_const.mul (hg.norm.pow _)).continuousOn.integrableOn_compact compactDomain)
        (fun p => (h _).2)

theorem lpNorm_bounds [FiniteDimensional ℝ E] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {a b c d σ}, Sail a b σ → a ≤ b → a+1 ≤ c → d ≤ b-1 →
      ∀ {f : ESU → E}, Cm ESU ∞ f →
        lpNorm (f ∘ moved σ) 2 (iSlabVol (Icc c d)) ≤ M * lpNorm f 2 (iSlabVol (Icc a b)) ∧
        lpNorm f 2 (iSlabVol (Icc c d)) ≤ M * lpNorm (f ∘ moved σ) 2 (iSlabVol (Icc a b)) := by
  obtain ⟨q, C, D, hq, hn, hC, -, hq'⟩ := measuring E
  refine ⟨_, Real.sqrt_nonneg (C * (2*D)), fun {a b c d σ} h hab hc hd {f} hf => ?_⟩
  obtain ⟨l, r⟩ := h.integral_bounds hab hc hd (hf.postcomp hq) (fun _ => hn _)
  have hh := (cm_pull hf h.smooth).continuous
  exact ⟨lp_bound hC hq.continuous hq' hh hf.continuous r,
    lp_bound hC hq.continuous hq' hf.continuous hh l⟩

end Sail

end

/-! ## Estimates for compact parameter integrals -/

/-- Jointly smooth family indexed by a parameter manifold. -/
def Joint {n : ℕ} (N : Mfd n) (f : N → ESU → E) : Prop :=
  Cm (ESU ×ᵐ N) ∞ (fun p => f p.2 p.1)

namespace Joint

variable {n j : ℕ} {N : Mfd n} {f : N → ESU → E}
  {fr : N → Mat n j} {co : N → Mat j n}

lemma atPt (h : Joint N f) (x) : Cm ESU ∞ (f x) :=
  fun p => (h (p, x)).slice_left ESU.reg

lemma edge (h : Joint N f) (cf : IsDFrame N fr co) (i : Fin 4) :
    Joint N (fun x => Ederiv i (f x)) := by
  have eq (p : ESU × N) := frD_prod_left ESU.frame fr ESU.reg ((h p).one) i
  unfold Joint
  simp_rw [Ederiv]
  convert Cm.frD h (ESU.isDFrame.prod cf) (i.castAdd j) (by simp : (∞:ℕ∞ω)+1 ≤ ∞) using 1
  exact funext fun p => (eq p).symm

lemma edges (h : Joint N f) (cf : IsDFrame N fr co) (w) :
    Joint N (fun x => Ederivs w (f x)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.edge cf i

variable [T2Space N] [MeasurableSpace N] [OpensMeasurableSpace N]
  {μ : Measure N} [IsFiniteMeasureOnCompacts μ]
  {s : Set N}

lemma cm_mean (h : Joint N f) (hs : IsCompact s) : Cm ESU ∞ (fun p => ∫ x in s, f x p ∂μ) :=
  fun p => cmAt_setIntegral_compact le_rfl hs (fun x _ => h (p, x))

lemma edge_mean (h : Joint N f) (hs : IsCompact s) (i : Fin 4) :
    Ederiv i (fun p => ∫ x in s, f x p ∂μ) =
      fun p => ∫ x in s, Ederiv i (f x) p ∂μ :=
  funext fun p => mderiv_setIntegral_compact_apply hs (fun x _ => (h (p, x)).one) _

lemma edges_mean (h : Joint N f) (hs : IsCompact s) (cf : IsDFrame N fr co) (w) :
    Ederivs w (fun p => ∫ x in s, f x p ∂μ) =
      fun p => ∫ x in s, Ederivs w (f x) p ∂μ := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [Ederivs_cons, ih, (h.edges cf w).edge_mean hs i]; rfl

private lemma pointwise (hs : IsCompact s) {g : N → E} (hg : Continuous g) :
    ‖∫ x in s, g x ∂μ‖ ^ 2 ≤ (μ.real s + 1) * ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
  let z := ‖∫ x in s, g x ∂μ‖
  let b := μ.real s + 1
  have pz : 0 ≤ z := norm_nonneg _
  have pb : 0 ≤ b := add_nonneg measureReal_nonneg zero_le_one
  have h : 2 * b * z * z ≤ μ.real s * z ^ 2 + b ^ 2 * ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
    refine (mul_le_mul_of_nonneg_left (show z ≤ _ from norm_integral_le_integral_norm _)
      (by positivity)).trans ?_
    rw [← smul_eq_mul (μ.real s) (z ^ 2), ← setIntegral_const,
      ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · exact integral_mono
        ((continuous_const.mul hg.norm).continuousOn.integrableOn_compact hs)
        ((continuous_const.add
          (continuous_const.mul (hg.norm.pow _))).continuousOn.integrableOn_compact hs)
        (fun x => by linarith only [sq_nonneg (z - b * ‖g x‖)])
    · exact continuousOn_const.integrableOn_compact hs
    · exact (continuous_const.mul (hg.norm.pow _)).continuousOn.integrableOn_compact hs
  have p : z ^ 2 ≤ b * ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
    apply le_of_mul_le_mul_left _ (show 0 < b from by unfold b; positivity)
    unfold b at *
    linarith only [h, sq_nonneg z]
  exact p

omit [NormedSpace ℝ E] in
private lemma lp_sq {t : Set ESU} {g : ESU → E} (h : Continuous g) :
    lpNorm g 2 (volESU.restrict t) ^ 2 = ∫ p in t, ‖g p‖ ^ 2 ∂volESU := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma lp_le [SFinite μ] [LocallyCompactSpace N]
    (h : Joint N f) (hs : IsCompact s) {t : Set ESU} (ht : IsCompact t)
    {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ x ∈ s, lpNorm (f x) 2 (volESU.restrict t) ≤ C) :
    lpNorm (fun p => ∫ x in s, f x p ∂μ) 2 (volESU.restrict t) ≤ (μ.real s + 1) * C := by
  have hc := Cm.continuous h
  have hi : Integrable (Function.uncurry fun p x => ‖f x p‖ ^ 2)
      ((volESU.restrict t).prod (μ.restrict s)) := by
    rw [Measure.prod_restrict]
    exact (hc.norm.pow _).continuousOn.integrableOn_compact (ht.prod hs)
  have hf := (h.cm_mean (μ := μ) hs).continuous
  apply le_of_sq_le_sq _ (by positivity)
  rw [lp_sq hf]
  calc
    _ ≤ ∫ p in t, (μ.real s + 1) * ∫ x in s, ‖f x p‖ ^ 2 ∂μ ∂volESU :=
      integral_mono ((hf.norm.pow _).continuousOn.integrableOn_compact ht)
        (hi.integral_prod_left.const_mul _) (fun p =>
          pointwise hs (hc.comp (continuous_const.prodMk continuous_id)))
    _ ≤ (μ.real s + 1) * (μ.real s • C^2) := by
      rw [integral_const_mul, integral_integral_swap hi, ← setIntegral_const]
      refine mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hi.integral_prod_right
          (continuousOn_const.integrableOn_compact hs) hs.measurableSet ?_) (by positivity)
      intro x hx
      rw [← lp_sq (h.atPt x).continuous]
      exact pow_le_pow_left₀ lpNorm_nonneg (bound _ hx) _
    _ ≤ _ := by
      rw [smul_eq_mul, mul_pow, sq (μ.real s + 1), mul_assoc]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

/-- Compact averages: estimate by a single parameter. -/
lemma dNorm_witness [SFinite μ] [LocallyCompactSpace N]
    (h : Joint N f) (cf : IsDFrame N fr co) (hs : IsCompact s) (hne : s.Nonempty)
    (k : ℕ) (a b : ℝ) :
    ∃ x ∈ s, dNorm k (iSlabVol (Icc a b)) (fun p => ∫ x in s, f x p ∂μ) ≤
      ((frameWords k).card + 1 : ℝ) * (μ.real s + 1) *
        dNorm k (iSlabVol (Icc a b)) (f x) := by
  let M := ((frameWords k).card + 1 : ℝ) * (μ.real s + 1)
  have pos : 0 < M := by unfold M; positivity
  let ν := iSlabVol (Icc a b)
  let g p := ∫ x in s, f x p ∂μ
  by_contra! fail
  let D := dNorm k ν g / M
  have bd x (hx : x ∈ s) : dNorm k ν (f x) < D :=
    (lt_div_iff₀' pos).mpr (fail x hx)
  obtain ⟨x, hx⟩ := hne
  have posD : 0 < D := dNorm_nonneg.trans_lt (bd x hx)
  have ub : dNorm k ν g ≤ (frameWords k).card * ((μ.real s + 1) * D) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [mem_frameWords] at hw
    change lpNorm (Ederivs w g) 2 ν ≤ _
    unfold g
    rw [h.edges_mean hs cf]
    exact (h.edges cf w).lp_le hs compactDomain posD.le
      (fun y hy => (dNorm_bound hw).trans (bd y hy).le)
  have lt : (frameWords k).card * ((μ.real s + 1) * D) < M * D := by
    rw [← mul_assoc]
    unfold M
    gcongr
    exact lt_add_of_pos_right _ zero_lt_one
  exact (ub.trans_lt lt).ne (mul_div_cancel₀ _ pos.ne').symm

end Joint

section
variable {n : ℕ} {f : V n → ESU → E}

lemma Joint.radial (h : Joint (flat n) f) (p) : ContDiff ℝ ∞ (fun v => f v p) :=
  cm_flat_iff.mp fun v => (h (p, v)).slice_right reg_flat

lemma Joint.rad (h : Joint (flat n) f) (j : Fin n) :
    Joint (flat n) (fun v p => pd j (fun w => f w p) v) := by
  have eq (p : ESU × V n) :=
    frD_prod_right ESU.frame (flatFr n) reg_flat ((h p).one) j
  unfold Joint
  convert Cm.frD h (ESU.isDFrame.prod (isDFrame_flat n)) (j.natAdd 4)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞) using 1
  exact funext fun p => by simpa only [frD_flat] using (eq p).symm

end

/-! ## Averaging step -/

open Metric

abbrev Width := Module.finrank ℝ TAlg
abbrev Disk := V Width

def emb : Disk ≃L[ℝ] TAlg :=
  (Module.finBasis ℝ TAlg).equivFun.toContinuousLinearEquiv.symm

def tap (v : Disk) (p : ESU) := ESU.z p • emb v

lemma tap_joint : Joint (flat _) tap :=
  (ESU.cm_z.comp (cd_fst ESU.reg)).smul
    ((cd_snd reg_flat).cm.postcomp emb.contDiff)

abbrev cut (r : ℝ) := closedBall (0 : Disk) r

lemma cut_compact (r : ℝ) : IsCompact (cut r) := isCompact_closedBall _ _

structure Light (r : ℝ) (f : Disk → ESU → E) : Prop where
  smooth : Joint (flat _) f
  off : ∀ v ∉ cut r, ∀ p, f v p = 0

/-- Kernels can depend smoothly on the base point as well as the averaging
parameter; they're stationary and supported in our fixed closed ball in the parameter. -/
structure Weight (r : ℝ) (χ : Disk → ESU → ℝ) : Prop extends Light r χ where
  rest : ∀ v s p, χ v (ESU.shift s p) = χ v p

lemma weight_exists {r : ℝ} (hr : 0 < r) :
    ∃ χ, Weight r χ ∧ ∀ p, (∫ v in cut r, χ v p) = 1 := by
  let k : ContDiffBump (0 : Disk) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have ho v (hv : v ∉ cut r) : k.normed volume v = 0 := by
    by_contra h
    have h' : v ∈ Function.support (k.normed volume) := h
    rw [k.support_normed_eq] at h'
    exact hv (ball_subset_closedBall h')
  refine ⟨fun v _ => k.normed volume v, ⟨⟨?_, fun v hv _ => ho v hv⟩, fun _ _ _ => rfl⟩, ?_⟩
  · exact (cd_snd reg_flat).cm.postcomp k.contDiff_normed
  · intro _; rw [setIntegral_eq_integral_of_forall_compl_eq_zero ho, k.integral_normed]

variable {r : ℝ} {χ : Disk → ESU → ℝ}

namespace Light

variable {f : Disk → ESU → E}

lemma rad (h : Light r f) (j : Fin Width) :
    Light r (fun v p => pd j (fun w => f w p) v) := by
  refine ⟨h.smooth.rad j, fun v hv p => ?_⟩
  have eq : (fun w => f w p) =ᶠ[nhds v] fun _ => 0 :=
    ((cut_compact r).isClosed.isOpen_compl.eventually_mem hv).mono fun w hw => h.off w hw p
  rw [pd, eq.fderiv_eq]
  simp

lemma integrable (h : Light r f) (p) : Integrable (fun v => f v p) :=
  (integrableOn_iff_integrable_of_support_subset (s := cut r)
    (fun v hv => by_contra fun hn => hv (h.off v hn p))).mp
    ((h.smooth.radial p).continuous.continuousOn.integrableOn_compact (cut_compact r))

lemma integral_rad (h : Light r f) (j : Fin Width) (p) :
    (∫ v in cut r, pd j (fun w => f w p) v) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => (h.rad j).off v hv p)]
  have t := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ => (1:ℝ)) (g := fun w => f w p) (v := Pi.single j 1)
    (by simp) (by simp only [one_smul]; exact (h.rad j).integrable p)
    (by simpa using h.integrable p) (fun _ _ => differentiableAt_const _)
    (fun x _ => (h.smooth.radial p).differentiable (by decide) x)
  simpa [pd] using t

end Light

lemma rest_edge {g : ESU → E} (h : ∀ s p, g (ESU.shift s p) = g p)
    (i : Fin 4) (s p) : Ederiv i g (ESU.shift s p) = Ederiv i g p := by
  rw [← Ederiv_shift, funext (h s)]

lemma rest_tap (v : Disk) (s p) : tap v (ESU.shift s p) = tap v p := by
  rw [tap, tap, ESU.z_shift]

section
variable [Kinematics]

/-- Scaling-field coefficients. -/
def sailLine (i : Fin 4) (v : Disk) (p : ESU) : Disk :=
  emb.symm (rider (tap v p) (connDiff₀ (tap v) p) i)

lemma rest_line (i : Fin 4) (v : Disk) (s p) :
    sailLine i v (ESU.shift s p) = sailLine i v p := by
  have : connDiff₀ (tap v) (ESU.shift s p) = connDiff₀ (tap v) p := by
    funext j; rw [connDiff_eq, connDiff_eq, rest_tap, rest_edge (rest_tap v)]
  rw [sailLine, this, rest_tap]; rfl

variable [ChangeAPI]

lemma joint_line (i : Fin 4) : Joint (flat _) (sailLine i) := by
  have h : Joint (flat _) (fun v => connDiff₀ (tap v)) := cm_pi.mpr fun j =>
    Cm.add (tap_joint.edge (isDFrame_flat _) j)
      (Cm.postcomp tap_joint (adjoint _).contDiff)
  exact ((Cm.prodMk tap_joint h).postcomp (rider_smooth i)).postcomp emb.symm.contDiff

variable {f : ESU → E}

lemma joint_tap_pull (hf : Cm ESU ∞ f) :
    Joint (flat _) (fun v => f ∘ moved (tap v)) :=
  hf.comp (cd_via tap_joint (cd_fst ESU.reg))

/-- Trade a z times derivative for parameter derivatives. -/
lemma slide (hf : Cm ESU ∞ f) (i : Fin 4) {v : Disk} {p : ESU}
    (hr : ‖tap v p‖ < radius) :
    ESU.z p • Ederiv i (f ∘ moved (tap v)) p =
      ∑ j, sailLine i v p j • pd j (fun w => f (moved (tap w) p)) v := by
  let L := (ESU.z p) • emb.toContinuousLinearMap
  have d := ((smooth_fiber hf p).differentiable (by decide) (L v)).hasFDerivAt.comp v
    L.hasFDerivAt
  rw [← fderiv_apply_eq_sum_pd, Ederiv_pull hf (tap_joint.atPt v) hr]
  change _ = fderiv ℝ ((fun c => f (via c p)) ∘ L) v (sailLine i v p)
  have e : L (sailLine i v p) = ESU.z p • rider (tap v p) (connDiff₀ (tap v) p) i := by
    change ESU.z p • emb _ = _
    rw [sailLine, emb.apply_symm_apply]
  rw [d.fderiv, ContinuousLinearMap.comp_apply, e, map_smul,
    show L v = tap v p from rfl, speed_fderiv hf p hr]
  simp_rw [ speed_rider]
  rfl

def cord (χ : Disk → ESU → ℝ) (i : Fin 4) (j : Fin Width)
    (v : Disk) (p : ESU) :=
  χ v p * sailLine i v p j

/-- New weight when differentiating a weighted average times z^(k+1). -/
def follow (χ : Disk → ESU → ℝ) (k : ℕ) (i : Fin 4) (v : Disk) (p : ESU) :=
  ((k : ℝ)+1) * Ederiv i ESU.z p * χ v p + ESU.z p * Ederiv i (χ v) p -
    ∑ j, pd j (fun w => cord χ i j w p) v

lemma Weight.w_cord (h : Weight r χ) (i j) : Weight r (cord χ i j) where
  smooth := Cm.mul h.smooth (Cm.apply (joint_line i) j)
  off v hv p := mul_eq_zero_of_left (h.off _ hv p) _
  rest v s p := by rw [cord, h.rest, rest_line]; rfl

lemma Weight.w_follow (h : Weight r χ) (k i) : Weight r (follow χ k i) where
  smooth := by
    have fst := cd_fst (N := flat Width) (k := ∞) ESU.reg
    exact (((cm_const.mul ((ESU.cm_z.Ederiv i).comp fst)).mul h.smooth).add
      ((ESU.cm_z.comp fst).mul (h.smooth.edge (isDFrame_flat _) i))).sub
      (Cm.sum (fun j _ => (h.w_cord i j).smooth.rad j))
  off v hv p := by
    have e d := ((h.w_cord i d).rad d).off v hv p
    rw [follow, show χ v = 0 from funext (h.off v hv)]
    simp [Ederiv, frD_zero, e]
  rest v s p := by
    rw [follow, follow, h.rest, rest_edge ESU.z_shift, ESU.z_shift, rest_edge (h.rest v)]
    simp_rw [show ∀ j w, cord χ i j w (ESU.shift s p) = cord χ i j w p from
      fun j w => (h.w_cord i j).rest w s p]

def ribbon (χ : Disk → ESU → ℝ) (f : ESU → E) (v : Disk) (p : ESU) :=
  χ v p • f (moved (tap v) p)

lemma Weight.ribbon_light (h : Weight r χ) (hf : Cm ESU ∞ f) :
    Light r (ribbon χ f) where
  smooth := Cm.smul h.smooth (joint_tap_pull hf)
  off v hv p := by rw [ribbon, h.off v hv, zero_smul]

/-- Change of weight at integrand level, with a total parameter divergence. -/
private lemma shredding (h : Weight r χ) (hf : Cm ESU ∞ f) (k : ℕ) (i : Fin 4)
    {v : Disk} {p : ESU} (hr : ‖tap v p‖ < radius) :
    (((k:ℝ)+1) * Ederiv i ESU.z p) • ribbon χ f v p + ESU.z p • Ederiv i (ribbon χ f v) p =
      ribbon (follow χ k i) f v p +
        ∑ j, pd j (fun w => ribbon (cord χ i j) f w p) v := by
  have e j : pd j (fun w => ribbon (cord χ i j) f w p) v =
      pd j (fun w => cord χ i j w p) v • f (moved (tap v) p) +
        χ v p • sailLine i v p j • pd j (fun w => f (moved (tap w) p)) v := by
    rw [smul_smul]
    exact pd_fun_smul
      (((h.w_cord i j).smooth.radial p).differentiable (by decide) v)
      (((joint_tap_pull hf).radial p).differentiable (by decide) v)
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, ← slide hf i hr]
  have e' : Ederiv i (ribbon χ f v) p = Ederiv i (χ v) p • f (moved (tap v) p) +
      χ v p • Ederiv i (f ∘ moved (tap v)) p :=
    frD_smul _ ((h.smooth.atPt v).one p) (((joint_tap_pull hf).atPt v).one p) i
  rw [e', ribbon, ribbon, follow, sub_smul, ← add_assoc, sub_add_cancel, add_smul,
    mul_smul (_ * _) (χ v p), mul_smul (ESU.z p), add_assoc, smul_add, smul_comm (χ v p) (ESU.z p)]

def weave (r : ℝ) (χ : Disk → ESU → ℝ) (f : ESU → E) (p : ESU) :=
  ∫ v in cut r, ribbon χ f v p

lemma Weight.weave_smooth (h : Weight r χ) (hf : Cm ESU ∞ f) : Cm ESU ∞ (weave r χ f) :=
  (h.ribbon_light hf).smooth.cm_mean (cut_compact _)

private lemma loom (h : Weight r χ) (hf : Cm ESU ∞ f) (k : ℕ) (i : Fin 4) (p : ESU)
    (hr : ∀ v ∈ cut r, ‖tap v p‖ < radius) :
    (((k:ℝ)+1) * Ederiv i ESU.z p) • weave r χ f p + ESU.z p • Ederiv i (weave r χ f) p =
      weave r (follow χ k i) f p := by
  have hF := (h.ribbon_light hf).smooth
  unfold weave
  rw [hF.edge_mean (cut_compact _), ← integral_smul, ← integral_smul, ← integral_add]
  · have hG j := (h.w_cord i j).ribbon_light hf
    have hg j := (((hG j).rad j).integrable p).integrableOn (s := cut r)
    rw [setIntegral_congr_fun (cut_compact r).measurableSet
      (fun v hv => shredding h hf k i (hr v hv)), integral_add, integral_finsetSum]
    · rw [Finset.sum_eq_zero (fun j _ => (hG j).integral_rad j p), add_zero]
    · exact fun j _ => hg j
    · exact (((h.w_follow k i).ribbon_light hf).integrable p).integrableOn
    · exact integrable_finsetSum _ fun j _ => hg j
  · exact ((h.ribbon_light hf).integrable p).integrableOn.smul _
  · exact ((((hF.edge (isDFrame_flat _) i).radial p).continuous.continuousOn.integrableOn_compact
      (cut_compact r)).smul _)

omit [Kinematics] [ChangeAPI] in
lemma edge_power (k : ℕ) (i : Fin 4) (p : ESU) :
    Ederiv i (fun p => ESU.z p ^ (k+1)) p =
      ESU.z p ^ k * (((k:ℝ)+1) * Ederiv i ESU.z p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    unfold Ederiv at *
    simp_rw [pow_succ _ (k+1)]
    rw [frD_mul _ (((ESU.cm_z (k := ∞)).pow _).one p) (ESU.cm_z p), ih,
      pow_succ, Nat.cast_succ]
    ring

lemma Weight.weave_gain (h : Weight r χ) (hf : Cm ESU ∞ f) (k : ℕ) (i : Fin 4) (p : ESU)
    (hr : ∀ v ∈ cut r, ‖tap v p‖ < radius) :
    Ederiv i (fun p => ESU.z p ^ (k+1) • weave r χ f p) p =
      ESU.z p ^ k • weave r (follow χ k i) f p := by
  rw [← loom h hf k i p hr, Ederiv, frD_smul _ (((ESU.cm_z (k := ∞)).pow _).one p)
    ((h.weave_smooth hf).one p)]
  change Ederiv i _ _ • _ + _ = _
  rw [edge_power, pow_succ, mul_smul, mul_smul _ (ESU.z p), smul_add]

lemma Weight.weave_add (h : Weight r χ) {g : ESU → E} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    weave r χ (f+g) = weave r χ f + weave r χ g := by
  funext p
  rw [Pi.add_apply, weave, weave, weave, ← integral_add]
  · simp only [ribbon, Pi.add_apply, smul_add]
  · exact ((h.ribbon_light hf).integrable p).integrableOn
  · exact ((h.ribbon_light hg).integrable p).integrableOn

omit [ChangeAPI] in
lemma Weight.weave_shift (h : Weight r χ) (s : ℝ) :
    weave r χ (f ∘ ESU.shift s) = weave r χ f ∘ ESU.shift s := by
  funext p
  refine setIntegral_congr_fun (cut_compact _).measurableSet fun v _ => ?_
  rw [ribbon, ribbon, moved, moved, rest_tap, h.rest]
  simp only [Function.comp_apply, ESU.shift, via, add_assoc]

lemma weave_wall [CompleteSpace E] (p : ESU) (hp : ESU.z p = 0)
    (hm : (∫ v in cut r, χ v p) = 1) : weave r χ f p = f p := by
  simp only [weave, ribbon, moved, tap, hp, zero_smul, via_zero]
  rw [integral_smul_const, hm, one_smul]

end

/-! ## Displacement -/

section
variable [Kinematics]

def run (σ η : ESU → TAlg) (f : ESU → E) (t : ℝ) (p : ESU) :=
  ∑ j, speed (t • σ p) (η p) j • Ederiv j f (moved (t • σ) p)

/-- Integrated displacement along σ (or polarized version to factor off
scalar components). -/
def slip (σ η : ESU → TAlg) (f : ESU → E) (p : ESU) :=
  ∫ t in Icc 0 1, run σ η f t p

lemma speed_smul (a : ℝ) (s b : TAlg) : speed s (a • b) = a • speed s b := by
  rw [speed, map_smul, show (a • tilt s b).e = a • (tilt s b).e from rfl, Matrix.mulVec_smul]
  rfl

variable {σ η : ESU → TAlg} {f : ESU → E} [ChangeAPI]

lemma run_joint (hs : Cm ESU ∞ σ) (hη : Cm ESU ∞ η) (hf : Cm ESU ∞ f) :
    Joint line (run σ η f) := by
  have fst : Cd (ESU ×ᵐ line) ESU ∞ Prod.fst := cd_fst ESU.reg
  have h : Cm (ESU ×ᵐ line) ∞ (fun x => x.2 • σ x.1) :=
    (cd_snd reg_line).cm.smul (hs.comp fst)
  exact Cm.sum fun j _ =>
    (((h.prodMk (hη.comp fst)).postcomp speed_smooth).apply j).smul
      ((hf.Ederiv j).comp (cd_via h fst))

lemma slip_smooth (hs : Cm ESU ∞ σ) (hη : Cm ESU ∞ η) (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (slip σ η f) :=
  (run_joint hs hη hf).cm_mean isCompact_Icc

omit [Kinematics] [ChangeAPI] in
lemma Joint.cross {n} {N : Mfd n} {g : N → ESU → E} (h : Joint N g) (p) :
    Continuous (fun t => g t p) :=
  (Cm.continuous h).comp (continuous_const.prodMk continuous_id)

lemma slip_eq [CompleteSpace E] (hs : Cm ESU ∞ σ) (hf : Cm ESU ∞ f)
    {p} (hr : ‖σ p‖ < radius) : f (moved σ p) - f p = slip σ σ f p := by
  have d t (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun z : ℝ => f (moved (z • σ) p)) (run σ σ f t p) t := by
    refine Sail.path_rate hf σ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hr
  have c : Continuous (fun t => run σ σ f t p) :=
    (run_joint hs hs hf).cross p
  rw [slip, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _),
    one_smul, zero_smul, show moved 0 p = via 0 p from rfl, via_zero]

lemma slip_path [CompleteSpace E] (hs : Cm ESU ∞ σ) (hf : Cm ESU ∞ f)
    {p} (hr : ‖σ p‖ < radius) {a : ℝ} (he : σ p = a • η p) :
    f (moved σ p) - f p = a • slip σ η f p := by
  rw [slip_eq hs hf hr, slip, slip, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [run, run, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [he, speed_smul, Pi.smul_apply, smul_assoc]

end

end

/-!
# Slab estimates for changes

The prices needed to keep the bounds in a normalization procedure involving three
successive changes of points and frames. Each is near identity. Because we lose
bounded time margins and not regularity, we can control the new reel in the same norms.

* `Course.forward`/`backward`: composition both ways in frame Sobolev norms.
* `motion_error`: displacement bound, one order down.
* `weave_gain`: the averaging operator gains regularity when multiplied by z.
* `Invoice`: package the consequences for a raw change (including liveness).
* `Flight`/`voyage`: price accounting through the procedure; to get `Trim`
  now mainly need the wall calculations themselves and preservation of the
  local parity estimate through a change.
-/

open scoped RealLinear Ultra.Grow

open Set CEFE Action Action.Adapter MeasureTheory Ultra Action.Energy
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

structure Fair (w : Box) : Prop where
  wide : w.Wide
  short : w.Short

structure Pairing (w v : Box) : Prop where
  big : Fair w
  small : Fair v
  gap : Ev (w.l+1 ≤ v.l ∧ v.r ≤ w.r-1)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w v : Box} {j k : ℕ} {a b : Hy ℝ} {u : Hy (ESU → E)}
  {σ : Hy (ESU → TAlg)} {τ : Strength}

lemma Fair.lr (h : Fair w) : Ev (w.l ≤ (w.r : ℝ)) :=
  Ev.mono h.wide fun hw => by linarith

lemma Pairing.sub (h : Pairing w v) : v.Sub w :=
  h.gap.mono fun g => ⟨by linarith [g.1], by linarith [g.2]⟩

lemma Pairing.incl (h : Pairing w v) : Ev (v.S ⊆ w.S) :=
  Ev.mono h.sub fun g _ hp => ⟨Icc_subset_Icc g.1 g.2 hp.1, hp.2⟩

lemma quote {f : Hy (ESU → F)} (h : Cost τ w k u a) (hf : Smooth f) (C : ℝ)
    (hC : Ev (v.fee j f ≤ C * w.fee k u)) : Cost τ v j f a :=
  ⟨hf, h.fee.pre ((Bound.of_le (v.nn _ _) hC).trans (by ugrow []))⟩

lemma average {n m : ℕ} {N : Mfd n} {fr : N → Mat n m} {co : N → Mat m n}
    [T2Space N] [MeasurableSpace N] [OpensMeasurableSpace N] [LocallyCompactSpace N]
    {μ : Measure N} [IsFiniteMeasureOnCompacts μ] [SFinite μ] {s : Set N}
    {f : Hy (N → ESU → E)} (cf : IsDFrame N fr co) (hs : IsCompact s) (hne : s.Nonempty)
    (hf : Ev (Joint N f))
    (h : ∀ x : Hy N.carrier, Ev (x ∈ s) → Cost τ w k (f x) a) :
    Cost τ w k (fun p => ∫ x in s, f x p ∂μ) a := by
  obtain ⟨x, hx⟩ := ev_exists.mp (hf.mono fun g =>
    g.dNorm_witness (μ := μ) cf hs hne k w.l w.r)
  exact quote (h x hx.left) (hf.mono fun g => g.cm_mean hs) _ hx.right

lemma diff_price (h : Cost τ w (k+1) σ a) : Cost τ w k (connDiff₀ σ) a :=
  h.grad.add ((h.down k.le_succ).clm
    (ContinuousLinearMap.pi fun i => adjoint (ESU.A₀ i)))

lemma smooth_edge (h : Smooth u) (i : Fin 4) : Smooth (Ederiv i u) :=
  h.eds [i]

lemma fee_stationary {n m : ℕ} {N : Mfd n} {fr : N → Mat n m} {co : N → Mat m n}
    {f : N → ESU → E} {s : Set N} (cf : IsDFrame N fr co) (hs : IsCompact s)
    (hf : Joint N f) (hr : ∀ x t p, f x (ESU.shift t p) = f x p)
    (hw : Fair w) (k : ℕ) {x : Hy N.carrier} (hx : Ev (x ∈ s)) :
    Big w k (f x) 1 := by
  refine Cost.of_cap hw.short (.of_forall (hf.atPt x)) fun d _ => ?_
  have hc : Continuous (fun y : S3 × N => Ederivs d (f y.2) (0, y.1)) :=
    (Cm.continuous (hf.edges cf d)).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_univ.prod hs).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, .const C, hx.mono fun g p _ => ?_⟩
  change ‖Ederivs d (f x) p‖ ≤ C
  rw [show p = ESU.shift p.1 (0, p.2) by simp [ESU.shift], ← Ederivs_shift,
    funext (hr x p.1)]
  exact hC (_, _) ⟨trivial, g⟩

lemma fee_constant (hw : Fair w) (k : ℕ) {x : Hy E} (hx : ‖x‖ ≲ a) :
    Big w k (fun _ => x) a := by
  refine Cost.of_cap hw.short (.of_forall cm_const) fun d _ => ⟨‖x‖, hx, ?_⟩
  apply Ev.of_forall
  intro i p _
  cases d with
  | nil => exact le_rfl
  | cons j d => simp [Ederivs, frDs_const]

lemma fee_time (hw : Fair w) (k : ℕ) {t : Hy ℝ} (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    Big w k (fun _ => t) 1 :=
  fee_constant hw k (.of_le (.of_forall (norm_nonneg _)) (ht.mono fun g => by
    rw [Real.norm_eq_abs, abs_of_nonneg g.1]; exact g.2))

lemma fee_z (hw : Fair w) (k : ℕ) : Big w k ESU.z 1 :=
  Cost.stationary hw.short k ESU.cm_z ESU.z_shift

section
variable [FiniteDimensional ℝ E]

lemma smul_fee [Height.System] [Height.API] {f : Hy (ESU → ℝ)}
    (hw : Fair w) (hk : 6 ≤ k) (hj : j ≤ k)
    (h : Big w k f 1) (g : Cost τ w j u a) : Cost τ w j (fun p => f p • u p) a :=
  (h.mult g hw.wide hk hj (ContinuousLinearMap.lsmul ℝ ℝ)).pay
    (.of_ev_eq (.of_forall (one_mul _)))

variable [RM.LocalPWAPI]

lemma post_fee [FiniteDimensional ℝ F] (hw : Fair w) (hk : 3 ≤ k)
    (h : Big w k u 1) {H : E → F} (hH : ContDiff ℝ ∞ H) : Big w k (H ∘ u) 1 :=
  ((h.comp hw.wide hk .rfl (hH.sub (contDiff_const (c := H 0))) (sub_self _)).add
    (Cost.const hw.short k (H 0))).congr (.of_forall (funext fun _ => sub_add_cancel _ _))

open scoped Topology

lemma near_zero (hw : Fair w) (hk : 3 ≤ k)
    (ha : a ≺₀ 1) (h : Big w k u a) {P : E → Prop} (hP : ∀ᶠ x in 𝓝 (0 : E), P x) :
    Ev (∀ p ∈ w.S, P (u p)) := by
  obtain ⟨r, hr, hP'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hP
  obtain ⟨b, hb, hub⟩ := h.cap hw.wide hk
  filter_upwards [hb.trans_little ha hr, hub] with i g ubd p hp
  exact hP' (mem_closedBall_zero_iff.mpr ((ubd p hp).trans
    ((le_abs_self _).trans (by simpa using g))))

end

variable [Kinematics]

/-- Hypotheses for pulling back Sobolev estimates, in both directions. -/
structure Course (w : Box) (k : ℕ) (σ : Hy (ESU → TAlg)) : Prop where
  fair : Fair w
  height : 6 ≤ k
  bill : Big w (k+1) σ 1
  sail : Ev (Sail w.l w.r σ)

lemma Course.safe (c : Course w k σ) :
    Ev (∀ p ∈ w.S, ‖σ p‖ < radius ∧ 1/2 ≤ (jac σ p).det ∧ |(step (σ p)).1| ≤ 1/4) :=
  c.sail.mono fun h p hp => by
    have t := h.still 1 (right_mem_Icc.mpr zero_le_one) p hp
    rw [one_smul, one_smul] at t
    exact ⟨t.1, t.2.1, t.2.2.1⟩

variable [ChangeAPI]

def project (i j : Fin 4) : NL (Mat 4 4) ℝ :=
  linear (fun A => A i j) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

section
variable [RM.LocalPWAPI]

private lemma jac_bill (hw : Fair w) (hk : 3 ≤ k) (h : Big w (k+1) σ 1) :
    Big w k (jac σ) 1 :=
  post_fee hw hk ((h.down k.le_succ).prod (diff_price h)) smooth_jacWarp

lemma Course.bill_jac (c : Course w k σ) : Big w k (jac σ) 1 :=
  jac_bill c.fair (le_trans (by decide) c.height) c.bill

lemma speed_fee {η : Hy (ESU → TAlg)} (hw : Fair w) (hk : 3 ≤ k)
    (ha : a ≲ 1) (h : Big w k σ a) (g : Big w k η a) :
    Big w k (fun p => speed (σ p) (η p)) a :=
  (h.prod g).comp hw.wide hk ha speed_smooth (by
    change speed 0 0 = 0
    rw [speed, map_zero, show (0 : TAlg).e = 0 from rfl, Matrix.mulVec_zero])

variable [Height.System] [Height.API]

private lemma stream_fee {t : Hy ℝ} (hw : Fair w) (hk : 6 ≤ k)
    (ha : a ≲ 1) (h : Big w k σ a) (g : Big w (k+1) (t • σ) a) (i : Fin 4) :
    Big w k (stream σ t i) a :=
  have hj : 3 ≤ k := by omega
  Cost.sum Finset.univ fun j =>
    smul_fee hw hk le_rfl
      ((post_fee hw hj (jac_bill hw hj (g.pay ha)) back_smooth).clm (project i j))
      ((speed_fee hw hj ha (g.down k.le_succ) h).clm (ContinuousLinearMap.proj j))

omit [Height.System] [Height.API] in
private lemma near_safe (hw : Fair w) (hk : 3 ≤ k) (ha : a ≺₀ 1)
    (h : Big w (k+1) σ a) :
    Ev (∀ p ∈ w.S, ‖σ p‖ < radius ∧ 1/2 ≤ (jac σ p).det ∧ |(step (σ p)).1| ≤ 1/4) := by
  let P (x : TAlg × Frm TAlg) :=
    ‖x.1‖ < radius ∧ 1/2 ≤ (jacWarp x.1 x.2).det ∧ |(step x.1).1| ≤ 1/4
  refine near_zero (P := P) hw hk ha ((h.down k.le_succ).prod (diff_price h)) ?_
  exact (continuous_fst.norm.continuousAt.eventually
    (gt_mem_nhds (by simpa using radius_pos))).and
    (((contDiff_det.comp smooth_jacWarp).continuous.continuousAt.eventually
      (le_mem_nhds (by norm_num [jacWarp_zero]))).and
    ((smooth_step_time.continuous.comp continuous_fst).abs.continuousAt.eventually
      (ge_mem_nhds (by norm_num [step_zero]))))

omit [Kinematics] [ChangeAPI] [RM.LocalPWAPI] [Height.System] [Height.API] in
def Stops (σ : Hy (ESU → TAlg)) := Ev (∀ p, ESU.z p = 0 → σ p = 0)

theorem tiny_course (hw : Fair w) (hk : 6 ≤ k) (ha : a ≺₀ 1)
    (h : Big w (k+1) σ a) (hs : Stops σ) : Course w k σ := by
  refine ⟨hw, hk, h.pay ha.bound, ?_⟩
  have safe : Ev (∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ w.S,
      ‖t • σ p‖ < radius ∧ 1/2 ≤ (jac (t • σ) p).det ∧
      |(step (t • σ p)).1| ≤ 1/4 ∧ |leak (stream σ t) p| ≤ 1/2) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have g : Big w (k+1) (t • σ) a :=
      smul_fee hw (Nat.le_succ_of_le hk) le_rfl (fee_time hw _ ht) h
    have d : Big w 3 (leak (stream σ t)) a :=
      Cost.sum Finset.univ fun i =>
        ((stream_fee hw hk ha.bound (h.down k.le_succ) g i).down (by omega)).deriv i
    have e := near_zero hw le_rfl ha d (P := fun z => |z| ≤ 1/2)
      (continuous_id.abs.continuousAt.eventually (ge_mem_nhds (by norm_num)))
    filter_upwards [near_safe hw (by omega) ha g, e] with i m n p hp
    exact ⟨(m p hp).1, (m p hp).2.1, (m p hp).2.2, n p hp⟩
  filter_upwards [safe, h.sm, hs] with i s g m using ⟨g, m, s⟩

end

/-! ## Pullback -/

namespace Course
variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma moving (c : Course w k σ) (hu : Smooth u) : Smooth (u ∘ moved σ) :=
  Ev.mono (hu.and c.bill.sm) fun g => cm_pull g.1 g.2

private lemma forward_zero (c : Course w k σ) (hp : Pairing w v) (h : Cost τ w 0 u a) :
    Cost τ v 0 (u ∘ moved σ) a := by
  obtain ⟨M, -, hM⟩ := Sail.lpNorm_bounds (E := E)
  apply quote h (c.moving h.sm) M
  filter_upwards [c.sail, hp.gap, hp.big.lr, h.sm] with i s g l sm
  rw [Box.fee, dNorm_zero, Box.fee, dNorm_zero]
  exact (hM s l g.1 g.2 sm).1

private lemma backward_zero (c : Course w k σ) (hp : Pairing w v) (hu : Smooth u)
    (h : Cost τ w 0 (u ∘ moved σ) a) : Cost τ v 0 u a := by
  obtain ⟨M, -, hM⟩ := Sail.lpNorm_bounds (E := E)
  apply quote h hu M
  filter_upwards [c.sail, hp.gap, hp.big.lr, hu] with i s g l sm
  rw [Box.fee, dNorm_zero, Box.fee, dNorm_zero]
  exact (hM s l g.1 g.2 sm).2

omit [FiniteDimensional ℝ E] in
lemma edge (c : Course w k σ) (hu : Smooth u) (i : Fin 4) :
    Ev (EqOn (Ederiv i (u ∘ moved σ))
      (fun p => ∑ j, jac σ p j i • Ederiv j u (moved σ p)) w.S) := by
  filter_upwards [hu, c.bill.sm, c.safe] with n g m s p hp
  exact Ederiv_pull g m (s p hp).1 i

omit [FiniteDimensional ℝ E] in
lemma inverse_edge (c : Course w k σ) (hu : Smooth u) (j : Fin 4) :
    Ev (EqOn (fun p => ∑ i, back (jac σ p) i j • Ederiv i (u ∘ moved σ) p)
      (Ederiv j u ∘ moved σ) w.S) := by
  filter_upwards [hu, c.bill.sm, c.safe] with n g m s p hp
  have e i : Ederiv i (u ∘ moved σ) p = ∑ j, jac σ p j i • Ederiv j u (moved σ p) :=
    Ederiv_pull g m (s p hp).1 i
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, mul_comm (back _ _ _), ← Matrix.mul_apply,
    mul_back (s p hp).2.1]
  simp [Matrix.one_apply]

variable [RM.LocalPWAPI] [Height.System] [Height.API]

theorem forward (c : Course w k σ) (hp : Pairing w v) (hj : j ≤ k+1)
    (h : Cost τ w j u a) : Cost τ v j (u ∘ moved σ) a := by
  induction j generalizing u with
  | zero => exact c.forward_zero hp h
  | succ j ih =>
    refine (c.forward_zero hp (h.down (Nat.zero_le _))).of_deriv fun i => ?_
    have g : Cost τ v j (fun p => ∑ r, jac σ p r i • Ederiv r u (moved σ p)) a :=
      Cost.sum Finset.univ fun r => smul_fee hp.small c.height (Nat.le_of_succ_le_succ hj)
        ((c.bill_jac.shrink hp.sub).clm (project r i)) (ih (by omega) (h.deriv r))
    apply g.eqOn (smooth_edge (c.moving h.sm) i)
    filter_upwards [c.edge h.sm i, hp.incl] with n e s using (e.mono s).symm

theorem backward (c : Course w k σ) (hp : Pairing w v) (hj : j ≤ k+1)
    (hu : Smooth u) (h : Cost τ w j (u ∘ moved σ) a) : Cost τ v j u a := by
  induction j generalizing u with
  | zero => exact c.backward_zero hp hu h
  | succ j ih =>
    refine (c.backward_zero hp hu (h.down (Nat.zero_le _))).of_deriv fun r => ?_
    apply ih (by omega) (smooth_edge hu r)
    have g := post_fee c.fair (le_trans (by decide) c.height) c.bill_jac back_smooth
    exact (Cost.sum Finset.univ fun i =>
      smul_fee c.fair c.height (Nat.le_of_succ_le_succ hj)
        (g.clm (project i r)) (h.deriv i)).eqOn
        (c.moving (smooth_edge hu r)) (c.inverse_edge hu r)

end Course

variable [RM.LocalPWAPI] [Height.System] [Height.API]

section
variable [FiniteDimensional ℝ E]

theorem motion_error (hp : Pairing w v) (hk : 6 ≤ k) (ha : a ≺₀ 1)
    (h : Big w (k+1) σ a) (hs : Stops σ) (hj : j ≤ k)
    (hu : Big w (j+1) u b) : Big v j (u ∘ moved σ - u) (a*b) := by
  have c := tiny_course hp.big hk ha h hs
  suffices g : Big v j (slip σ σ u) (a*b) by
    apply g.eqOn ((c.moving hu.sm).sub hu.sm)
    filter_upwards [c.safe, hp.incl, h.sm, hu.sm] with i safe incl sm smooth p hp
    exact (slip_eq sm smooth (safe _ (incl hp)).1).symm
  apply average isDFrame_line isCompact_Icc (nonempty_Icc.mpr zero_le_one)
    (Ev.mono (h.sm.and hu.sm) fun g => run_joint g.1 g.1 g.2)
  intro t ht
  have g : Big w (k+1) (t • σ) a :=
    smul_fee hp.big (Nat.le_succ_of_le hk) le_rfl (fee_time hp.big _ ht) h
  have z : Stops (t • σ) :=
    Ev.mono hs fun e p hp => by simp [e p hp]
  have sp := speed_fee hp.big (by omega) ha.bound (g.down k.le_succ) (h.down k.le_succ)
  exact Cost.sum Finset.univ fun r =>
    ((sp.shrink hp.sub).clm (ContinuousLinearMap.proj r)).mult
      ((tiny_course hp.big hk ha g z).forward hp (by omega) (hu.deriv r))
      hp.small.wide hk hj (ContinuousLinearMap.lsmul ℝ ℝ)

end

/-! ## Gain for the smoothing operator -/

omit [Kinematics] [ChangeAPI] [RM.LocalPWAPI] in
lemma tap_fee (hw : Fair w) (hk : 6 ≤ k) {x : Hy Disk} (hx : ‖x‖ ≲ a) :
    Big w k (tap x) a :=
  smul_fee hw hk le_rfl (fee_z hw k)
    ((fee_constant hw k hx).clm emb.toContinuousLinearMap)

/-- Standard radius on which averaging displacements meet the pointwise conditions. -/
structure Cutoff (r : ℝ) : Prop where
  pos : 0 < r
  safe : ∀ x ∈ cut r, ∀ l b, Sail l b (tap x)

theorem cutoff_exists : ∃ r, Cutoff r := by
  suffices ∃ r : ℝ, 0 < r ∧ ∀ x ∈ cut r, ∀ l, Sail l (l+1) (tap x) by
    obtain ⟨r, hr, h⟩ := this
    exact ⟨r, hr, fun x hx l _ => ⟨(h x hx l).smooth, (h x hx l).wall, fun t ht p hp =>
      (h x hx p.1).still t ht p ⟨⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩, hp.2⟩⟩⟩
  obtain ⟨δ, td, pd⟩ := Budget.base.exists_eps
  have ev : Ev (∀ x ∈ cut δ, ∀ l, Sail l (l+1) (tap x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun l => ?_
    have hw : Fair ⟨l, l+1⟩ :=
      ⟨.of_forall (add_le_add_right (by norm_num) l),
        .of_ev_eq (.of_forall (add_sub_cancel_left l 1))⟩
    exact (tiny_course hw le_rfl (Budget.strict_base.mp td).little
      (tap_fee hw (by decide) (.of_le (.of_forall (norm_nonneg _))
        (hx.mono fun g => mem_closedBall_zero_iff.mp g)))
      (.of_forall (fun p hp => by simp [tap, hp]))).sail
  obtain ⟨i, h⟩ := (pd.and ev).exists_point
  exact ⟨_, h⟩

variable {r : ℝ}

omit [ChangeAPI] [RM.LocalPWAPI] in
lemma Cutoff.course (hr : Cutoff r) (hw : Fair w) (hk : 6 ≤ k)
    {x : Hy Disk} (hx : Ev (x ∈ cut r)) : Course w k (tap x) :=
  ⟨hw, hk, tap_fee hw (by omega)
    ((Bound.of_le (.of_forall (norm_nonneg _))
      (hx.mono fun g => mem_closedBall_zero_iff.mp g)).trans (.const r)),
   hx.mono fun g => hr.safe _ g _ _⟩

omit [ChangeAPI] [RM.LocalPWAPI] [Height.System] [Height.API] in
lemma Cutoff.norm_lt (hr : Cutoff r) (p : ESU) (hp : 0 ≤ ESU.z p)
    (x : Disk) (hx : x ∈ cut r) : ‖tap x p‖ < radius := by
  simpa using ((hr.safe x hx p.1 p.1).still 1 (right_mem_Icc.mpr zero_le_one)
    p ⟨⟨le_rfl, le_rfl⟩, hp⟩).1

variable [FiniteDimensional ℝ E] {χ : Disk → ESU → ℝ}

lemma weave_cost (hp : Pairing w v) (hk : 6 ≤ k) (hr : Cutoff r) (h : Weight r χ)
    (hu : Cost τ w k u a) : Cost τ v k (weave r χ u) a := by
  apply average (isDFrame_flat _) (cut_compact r)
    ⟨0, Metric.mem_closedBall_self hr.pos.le⟩
    (Ev.mono hu.sm fun g => (h.ribbon_light g).smooth)
  intro x hx
  exact smul_fee hp.small hk le_rfl
    (fee_stationary (isDFrame_flat _) (cut_compact r) h.smooth h.rest hp.small k hx)
    ((hr.course hp.big hk hx).forward hp k.le_succ hu)

theorem weave_gain (hp : Pairing w v) (hk : 6 ≤ k) (hr : Cutoff r) (h : Weight r χ)
    (hu : Cost τ w k u a) (d : ℕ) :
    Cost τ v (k+d) (fun p => ESU.z p ^ d • weave r χ u p) a := by
  induction d generalizing χ with
  | zero =>
    simp only [pow_zero, one_smul, Nat.add_zero]
    exact weave_cost hp hk hr h hu
  | succ d ih =>
    have base : Cost τ v k (fun p => ESU.z p ^ (d+1) • weave r χ u p) a :=
      smul_fee hp.small hk le_rfl
        (Cost.stationary hp.small.short k (ESU.cm_z.pow _) (fun _ _ => rfl))
        (weave_cost hp hk hr h hu)
    refine (base.down k.zero_le).of_deriv fun i => ?_
    refine (ih (h.w_follow d i)).eqOn (smooth_edge base.sm i) ?_
    exact Ev.mono hu.sm fun g p hp =>
      (h.weave_gain g d i p (hr.norm_lt p hp.2)).symm

end

/-! ## Effect on raw fields -/

section
open scoped PolyFamily
variable [Kinematics]

abbrev Jet := TAlg × Frm TAlg
abbrev Curvature := Two LorAlg
abbrev Connection := Frm TAlg

def rotorA (P : Mat 6 6) (J : Mat 4 4) : NL Connection Connection :=
  linear (fun a => fun i => gaugeA P 0 (pull₁ J a i)) (by poly_fam)

def rotorW (P : Mat 6 6) (J : Mat 4 4) : NL Curvature Curvature :=
  linear (fun a => map₂ (gaugeR P) (pull₂ J a)) (by poly_fam)

def swing (x : Jet) : NL Connection Connection :=
  linear (fun a i => tilt x.1 (a i))
    ⟨fun _ _ => funext fun _ => map_add .., fun r a => funext fun i => map_smul (tilt x.1) r (a i)⟩

def actA (x : Jet) := rotorA (rotor x.1) (jacWarp x.1 x.2)
def actW (x : Jet) := rotorW (rotor x.1) (jacWarp x.1 x.2)

lemma warping (x : Jet) (a : Connection) :
    diffWarp x.1 x.2 a = swing x x.2 + actA x a := rfl

lemma warpingW (x : Jet) (u : Raw) :
    (warp x.1 x.2 u).r = actW x u.r := rfl

variable [ChangeAPI]

lemma swing_zero : swing 0 = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  exact fun _ => funext fun _ => tilt_zero _

lemma actA_zero : actA 0 = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro a
  let u : Raw := (0, a + ESU.A₀, 0)
  have d : Adapter.diff u = a := add_sub_cancel_right a _
  have e := diff_warp 0 0 u
  have ww : diffWarp 0 0 a = swing 0 0 + actA 0 a := rfl
  rw [warp_zero, d, ww, map_zero, zero_add] at e
  exact e.symm

lemma actW_zero : actW 0 = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro a
  exact congrArg Raw.r (warp_zero (0, 0, a))

lemma swing_smooth : ContDiff ℝ ∞ swing :=
  contDiff_clm_apply_iff.mpr fun _ => contDiff_pi.mpr fun _ =>
    smooth_tilt.fun_comp (contDiff_fst.prodMk contDiff_const)

lemma actA_smooth : ContDiff ℝ ∞ actA := by
  refine contDiff_clm_apply_iff.mpr fun a => ?_
  have h : ContDiff ℝ ∞ (fun x : Jet => diffWarp x.1 x.2 a) :=
    smooth_diffWarp.fun_comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have e : (fun x => actA x a) = (fun x => diffWarp x.1 x.2 a - swing x x.2) := by
    funext x; rw [warping, add_sub_cancel_left]
  rw [e]
  exact h.sub (swing_smooth.clm_apply contDiff_snd)

lemma actW_smooth : ContDiff ℝ ∞ actW := by
  refine contDiff_clm_apply_iff.mpr fun a => ?_
  have h : ContDiff ℝ ∞ (fun x : Jet => warp x.1 x.2 (0, 0, a)) :=
    smooth_warp.fun_comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  exact h.snd.snd

def jet (σ : ESU → TAlg) (p : ESU) : Jet := (σ p, connDiff₀ σ p)

lemma conn_change (σ : ESU → TAlg) (g : Reel) (p : ESU) :
    conn (changeRaw σ g) p =
      swing (jet σ p) (connDiff₀ σ p) + actA (jet σ p) (conn g (moved σ p)) :=
  diff_warp _ _ _

omit [ChangeAPI] in
lemma weyl_change (σ : ESU → TAlg) (g : Reel) (p : ESU) :
    weyl (changeRaw σ g) p = actW (jet σ p) (weyl g (moved σ p)) := rfl

end

/-! ## The local invoice -/

variable {d : ℕ} {ε : Hy ℝ} {w v : Box} {g : Hy Reel} {σ : Hy (ESU → TAlg)}

structure Regime (d : ℕ) (ε : Hy ℝ) : Prop where
  high : 1000 ≤ d
  pos : Ev (0 < (ε : ℝ))
  tiny : ε ≺₀ 1

lemma Regime.saving (s : Regime d ε) : ε^2 ≺₀ ε := by ugrow [s.tiny]

structure Station (d : ℕ) (ε : Hy ℝ) (w : Box) (g : Hy Reel) : Prop where
  live : Ev (Live w.l w.r g)
  conn : Big w (d+1) (Optimal.conn g) ε
  weyl : Big w d (Optimal.weyl g) ε

lemma Station.shrink (h : Station d ε w g) (hv : v.Sub w) : Station d ε v g :=
  ⟨Ev.mono (h.live.and hv) (fun s => s.1.mono s.2.1 s.2.2),
   h.conn.shrink hv, h.weyl.shrink hv⟩

/-- Stage hypotheses: parameter small at one higher derivative than connection. -/
structure Invoice (d : ℕ) (ε : Hy ℝ) (w v : Box) (g : Hy Reel) (σ : Hy (ESU → TAlg)) :
    Prop extends Regime d ε where
  start : Station d ε w g
  pay : Big w (d+2) σ ε
  boxes : Pairing w v
  wall : Stops σ
  fixes : Ev (∀ p, Fixes p (σ p))

section

private lemma defect [RM.LocalPWAPI] [Height.System] [Height.API]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Jet → NL E E} (smooth : ContDiff ℝ ∞ L)
    (zero : L 0 = ContinuousLinearMap.id ℝ _) (h : Invoice d ε w v g σ)
    {u : Hy (ESU → E)} {j : ℕ} (hj : j ≤ d+1) (hu : Big v j u ε) :
    Big v j (fun p => L (jet σ p) (u p) - u p) (ε^2) := by
  have hx : Big w (d+1) (jet σ) ε :=
    (h.pay.down (by omega)).prod (diff_price h.pay)
  let I := ContinuousLinearMap.id ℝ E
  have hd := h.high
  have hg : Big v (d+1) (fun p => L (jet σ p) - I) ε :=
    (hx.shrink h.boxes.sub).comp h.boxes.small.wide (by omega) h.tiny.bound
      (smooth.sub contDiff_const) (sub_eq_zero.mpr zero)
  exact (hg.act hu h.boxes.small.wide (by omega) hj).pay (.of_ev_eq (.of_forall (sq _).symm))

variable [Kinematics] [ChangeAPI]
variable [RM.LocalPWAPI] [Height.System] [Height.API]

namespace Invoice

lemma course (h : Invoice d ε w v g σ) : Course w (d+1) σ :=
  tiny_course h.boxes.big (by have := h.high; omega) h.tiny h.pay h.wall

lemma conn_pull (h : Invoice d ε w v g σ) :
    Big v (d+1) (conn g ∘ moved σ) ε :=
  h.course.forward h.boxes (by omega) h.start.conn

omit [Kinematics] [ChangeAPI] [RM.LocalPWAPI] [Height.System] [Height.API] in
lemma diff_bill (h : Invoice d ε w v g σ) :
    Big v (d+1) (connDiff₀ σ) ε := (diff_price h.pay).shrink h.boxes.sub

lemma weyl_pull (h : Invoice d ε w v g σ) : Big v d (weyl g ∘ moved σ) ε :=
  h.course.forward h.boxes (by omega) h.start.weyl

lemma conn_error (h : Invoice d ε w v g σ) :
    Big v (d+1) (conn (changeRaw σ g) - connDiff₀ σ - conn g ∘ moved σ) (ε^2) := by
  apply ((defect swing_smooth swing_zero h le_rfl h.diff_bill).add
    (defect actA_smooth actA_zero h le_rfl h.conn_pull)).congr
  apply Ev.of_forall
  intro
  funext p
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, conn_change]
  abel

lemma weyl_error (h : Invoice d ε w v g σ) :
    Big v d (weyl (changeRaw σ g) - weyl g ∘ moved σ) (ε^2) :=
  defect actW_smooth actW_zero h d.le_succ h.weyl_pull

lemma conn_close (h : Invoice d ε w v g σ) :
    Big v d (conn (changeRaw σ g) - connDiff₀ σ - conn g) (ε^2) :=
  ((h.conn_error.down d.le_succ).add
    ((motion_error h.boxes h.course.height h.tiny h.pay h.wall d.le_succ h.start.conn).pay
      (.of_ev_eq (.of_forall (sq _).symm)))).congr
        (.of_forall (sub_add_sub_cancel ..))

lemma weyl_close (h : Invoice d ε w v g σ) :
    Big v (d-1) (weyl (changeRaw σ g) - weyl g) (ε^2) :=
  ((h.weyl_error.down (Nat.sub_le ..)).add
    ((motion_error h.boxes h.course.height h.tiny h.pay h.wall (by omega)
      (h.start.weyl.down (by have := h.high; omega))).pay
        (.of_ev_eq (.of_forall (sq _).symm)))).congr (.of_forall (sub_add_sub_cancel ..))

lemma forward (h : Invoice d ε w v g σ) (t : Tiny w d (weyl g) ε) :
    Tiny v d (weyl (changeRaw σ g)) ε :=
  ((h.weyl_error.save h.toRegime.saving).add
    (h.course.forward h.boxes (by omega) t)).congr (.of_forall (sub_add_cancel ..))

omit [Kinematics] [ChangeAPI] [RM.LocalPWAPI] [Height.System] [Height.API] in
lemma nest {x y z : Box} (h : x.Sub y) (g : y.Sub z) : x.Sub z :=
  Ev.mono (Ev.and h g) fun t => ⟨t.2.1.trans t.1.1, t.1.2.trans t.2.2⟩

lemma backward (h : Invoice d ε w v g σ) {x y : Box} (p : Pairing x y) (sub : x.Sub v)
    (t : Tiny x d (weyl (changeRaw σ g)) ε) : Tiny y d (weyl g) ε := by
  have c := tiny_course p.big h.course.height h.tiny
    (h.pay.shrink (nest sub h.boxes.sub)) h.wall
  exact c.backward p (by omega) h.start.weyl.sm
    ((t.sub ((h.weyl_error.shrink sub).save h.toRegime.saving)).congr
      (.of_forall (sub_sub_cancel ..)))

variable [SplitAPI]

lemma live (h : Invoice d ε w v g σ) : Ev (Live v.l v.r (changeRaw σ g)) := by
  filter_upwards [h.start.live, h.course.safe, h.pay.sm, h.wall, h.fixes,
    h.boxes.gap, h.boxes.incl, h.boxes.sub] with t l safe sm wall fixes gap incl sub
  have maps : MapsTo (moved σ) v.S w.S := by
    intro p hp
    have ⟨a, b⟩ := abs_le.mp (safe p (incl hp)).2.2
    have hz : 0 ≤ ESU.z (moved σ p) :=
      nonneg_of_mul_nonneg_right (by rw [moved, z_via (fixes p)]; exact hp.2)
        (factor_pos (σ p))
    change (step (σ p)).1 + p.1 ∈ w.I ∧ _
    exact ⟨⟨by linarith only [gap.1, a, hp.1.1],
      by linarith only [gap.2, b, hp.1.2]⟩, hz⟩
  refine ⟨cm_changeRaw sm l.smooth, ?_, ?_, ?_⟩
  · intro p hp
    refine good_changeRaw (sm.one p) ?_ (l.good _ (maps hp))
    rw [show {x | Fixes x (σ x)} = univ from eq_univ_of_forall fixes, interior_univ, closure_univ]
    trivial
  · intro p hp
    have eq := rawError_changeRaw ((sm p).of_le (by decide)) (safe p (incl hp)).1
      (l.smooth.one _) 0
    rwa [l.actual _ (maps hp), (linear_errorWarp ..).map_zero, currentWarp_of_zero] at eq
  · intro p hp hz
    rw [← sub_add_sub_cancel (changeRaw _ _ p) (g p)]
    exact rawEdge_add
      (edge_changeRaw (sm.one p) (fun x _ => wall x) le_rfl hz g)
      (l.wall p (Icc_subset_Icc sub.1 sub.2 hp) hz)

theorem finish (h : Invoice d ε w v g σ) : Station d ε v (changeRaw σ g) :=
  ⟨h.live,
   ((((h.conn_error.pay h.toRegime.saving.bound).add h.conn_pull).congr
      (.of_forall (sub_add_cancel ..))).add h.diff_bill).congr
      (.of_forall (sub_add_cancel ..)),
   ((h.weyl_error.pay h.toRegime.saving.bound).add h.weyl_pull).congr
      (.of_forall (sub_add_cancel ..))⟩

end Invoice

end

/-! ## Accounting for three steps -/

abbrev halo (t : Hy ℝ) (n : ℕ) : Box := ⟨t-n, t+1+n⟩

variable {t : Hy ℝ} {m n : ℕ} {f h : Hy Reel}

lemma halo_fair : Fair (halo t n) where
  wide := .of_forall (by
    intro
    change t - n + 1/4 ≤ (t:ℝ) + 1 + n
    linarith [(Nat.cast_nonneg (α := ℝ) n)])
  short :=
    (Bound.of_ev_eq (.of_forall (show ((t:ℝ)+1+n)-(t-n) = 1+2*n by ring))).trans
      (.const _)

lemma halo_sub (h : m ≤ n) : (halo t m).Sub (halo t n) :=
  let h' : (m:ℝ) ≤ n := by exact_mod_cast h
  .of_forall ⟨sub_le_sub_left h' _, add_le_add_right h' _⟩

lemma halo_pair (h : m < n) : Pairing (halo t n) (halo t m) where
  big := halo_fair
  small := halo_fair
  gap := .of_forall (by
    intro
    change t - n + 1 ≤ (t:ℝ) - m ∧ t+1+m ≤ (t:ℝ)+1+n-1
    have h' : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    constructor <;> linarith)

lemma halo_zero : halo t 0 = ⟨t, t+1⟩ := by simp [halo]

abbrev smallW (d : ℕ) (ε : Hy ℝ) (w : Box) (g : Hy Reel) :=
  Tiny w d (weyl g) ε

abbrev parity (d : ℕ) (ε : Hy ℝ) (w : Box) (g : Hy Reel) :=
  Big w d (Δconn g) (ε^2)

/-- Price accounting through a chain. Start at width m, arrive at n after k steps;
on the return path spend k more margins. -/
structure Flight (d : ℕ) (ε t : Hy ℝ) (m n k : ℕ) (g h : Hy Reel) : Prop where
  narrower : n ≤ m
  finish : Station d ε (halo t n) h
  close : Big (halo t n) (d-1) (weyl h - weyl g) (ε^2)
  flip : parity d ε (halo t m) g → parity d ε (halo t n) h
  forward : smallW d ε (halo t m) g → smallW d ε (halo t n) h
  backward (i : ℕ) : i+k ≤ n →
    smallW d ε (halo t (i+k)) h → smallW d ε (halo t i) g

lemma Flight.then_do {l j k : ℕ} (x : Flight d ε t l m j f g)
    (y : Flight d ε t m n k g h) : Flight d ε t l n (j+k) f h where
  narrower := y.narrower.trans x.narrower
  finish := y.finish
  close := (y.close.add (x.close.shrink (halo_sub y.narrower))).congr
    (.of_forall (sub_add_sub_cancel ..))
  flip p := y.flip (x.flip p)
  forward p := y.forward (x.forward p)
  backward i := by
    rw [← add_assoc]
    intro hi p
    exact x.backward i (by have := y.narrower; omega) (y.backward _ hi p)

lemma Invoice.flight [Kinematics] [ChangeAPI] [SplitAPI] [RM.LocalPWAPI]
    [Height.System] [Height.API] (z : Invoice d ε (halo t (n+7)) (halo t (n+6)) g σ)
    (flip : parity d ε (halo t (n+8)) g → parity d ε (halo t n) (changeRaw σ g)) :
    Flight d ε t (n+8) n 1 g (changeRaw σ g) where
  narrower := by omega
  finish := z.finish.shrink (halo_sub (by omega))
  close := z.weyl_close.shrink (halo_sub (by omega))
  flip := flip
  forward p := (z.forward (p.shrink (halo_sub (by omega)))).shrink (halo_sub (by omega))
  backward i hi p := z.backward (halo_pair (by omega)) (halo_sub (by omega)) p

variable {a b : Hy ℝ}

lemma halo_cost {τ : Strength} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Hy ℝ} {u : Hy (ESU → E)}
    (hh : Ev (a ≤ t - n ∧ (t:ℝ)+1+n ≤ b))
    (h : ∀ s : Hy ℝ, Ev (Fits a b s) → Cost τ ⟨s, s+1⟩ d u c) :
    Cost τ (halo t n) d u c := by
  suffices ∀ (k : ℕ) (x y : Hy ℝ),
      Ev (a ≤ (x:ℝ) ∧ y ≤ (b:ℝ) ∧ (y:ℝ) = x+1+k) → Cost τ ⟨x, y⟩ d u c by
    apply this (n+n)
    exact hh.mono fun g => ⟨g.1, g.2, by push_cast; ring⟩
  intro k
  induction k with
  | zero =>
    intro x y g
    apply (h x (g.mono fun p => by
      simp only [Nat.cast_zero] at p
      rlinear (expand := [Fits]) [p])).shrink
    exact g.mono fun p => ⟨le_rfl, by simpa using p.2.2.le⟩
  | succ k ih =>
    intro x y g
    apply Cost.glue (h x (g.mono fun p => by
      rlinear (expand := [Fits]) [p, Nat.cast_nonneg (α := ℝ) (k+1)]))
    exact ih _ _ (g.mono fun p => by
      rw [Nat.cast_succ] at p
      rlinear [p])

abbrev EvenWall (g : Reel) (a b : ℝ) :=
  ∀ p : ESU, p.1 ∈ Icc a b → ESU.z p = 0 → EvenJet g p

private lemma live_patch {a b : ℝ} (hab : a+1 ≤ b) {g : Reel}
    (h : ∀ t, Fits a b t → Live t (t+1) g ∧ EvenWall g t (t+1)) :
    Live a b g ∧ EvenWall g a b := by
  have cover (p : ESU) (hp : p.1 ∈ Icc a b) :
      ∃ t, Fits a b t ∧ p.1 ∈ Icc t (t+1) :=
    ⟨min p.1 (b-1), by rlinear (expand := [Fits]) [hab, hp]⟩
  refine ⟨⟨(h a ⟨le_rfl, hab⟩).1.smooth, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨t, fit, mem⟩ := cover p hp.1
    exact (h t fit).1.good p ⟨mem, hp.2⟩
  · intro p hp
    obtain ⟨t, fit, mem⟩ := cover p hp.1
    exact (h t fit).1.actual p ⟨mem, hp.2⟩
  · intro p hp
    obtain ⟨t, fit, mem⟩ := cover p hp
    exact (h t fit).1.wall p mem
  · intro p hp
    obtain ⟨t, fit, mem⟩ := cover p hp
    exact (h t fit).2 p mem

lemma core_sub : Box.Sub ⟨t, t+1⟩ (halo t n) := by
  rw [← halo_zero]
  exact halo_sub n.zero_le

private lemma room (t : Hy ℝ) :
    Ev (t-50 ≤ (t:ℝ) - (27 : ℕ) ∧ (t:ℝ)+1+(27 : ℕ) ≤ t+50) :=
  .of_forall (by intro; push_cast; rlinear)

variable [StillAPI]

/-- Return to API shape, over unit-time boxes in a possibly long interval. -/
theorem voyage (s : Regime d ε) (wide : Ev ((a:ℝ)+30000 ≤ b))
    (live : Ev (Live a b g)) (cool : Cool d ε a b g)
    (smooth : Smooth (Δconn g))
    (go : ∀ t : Hy ℝ, Station d ε (halo t 27) g →
      Flight d ε t 27 3 3 g h ∧ Ev (EvenWall h t (t+1))) :
    Trim d ε a b g h := by
  have gs : Smooth (weyl g) := live.mono fun l => cm_weyl l.smooth
  have trip (t : Hy ℝ) (ht : Ev (Fits (a+100) (b-100) t)) :
      Flight d ε t 27 3 3 g h ∧ Ev (EvenWall h t (t+1)) := by
    have sub : Ev (a ≤ (t:ℝ) - (27 : ℕ) ∧ (t:ℝ)+1+(27 : ℕ) ≤ b) :=
      ht.mono fun p => by push_cast; rlinear (expand := [Fits]) [p]
    exact go t ⟨(live.and sub).mono (fun p => p.1.mono p.2.1 p.2.2),
      halo_cost sub (fun x hx =>
        ⟨live.mono (fun l => cm_conn l.smooth), cool.connection x hx⟩),
      halo_cost sub (fun x hx => ⟨gs, cool.curvature x hx⟩)⟩
  have dst (t : Hy ℝ) (ht : Ev (Fits (a+100) (b-100) t)) : Station d ε ⟨t, t+1⟩ h :=
    (trip t ht).1.finish.shrink core_sub
  have patch : Ev (∀ t, Fits (a+100) (b-100) t → Live t (t+1) h ∧ EvenWall h t (t+1)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (dst t ht).live.and (trip t ht).2
  have both := (wide.and patch).mono fun p => live_patch (by rlinear [p.1]) p.2
  have link (t : Hy ℝ) (ht : Ev (Fits (a+200) (b-200) t)) : Flight d ε t 27 3 3 g h :=
    (trip t (ht.mono fun p => by rlinear (expand := [Fits]) [p])).1
  have e := s.pos.mono fun p => p.ne'
  refine ⟨both.left, both.right,
    ⟨fun t ht => (dst t ht).weyl.ample, fun t ht => (dst t ht).conn.ample⟩,
    fun t ht => ((trip t ht).1.close.shrink core_sub).ample,
    fun {t} ht p => ?_, fun {t} ht p => ?_, fun {t} ht p => ?_⟩
  · exact (((link t ht).flip
      (halo_cost (room t) fun x hx => ⟨smooth, p x hx⟩)).shrink core_sub).ample
  · have q : smallW d ε (halo t 27) g := halo_cost (room t) fun x hx => ⟨gs, (p x hx).little⟩
    exact (((link t ht).forward q).shrink core_sub).small.strict e
  · have j := link t ht
    have q : smallW d ε (halo t 27) h :=
      halo_cost (room t) fun x hx => ⟨j.finish.weyl.sm, (p x hx).little⟩
    exact ((j.backward 0 le_rfl (q.shrink (halo_sub (by decide)))).shrink core_sub).small.strict e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Silk
