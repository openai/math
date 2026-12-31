module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Stages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Reflected plane profile

Basic algebraic and differential facts for the plane curvature used in ADi.
Also some formulas for the screen, to be used in propagation of the incident
curvature (ADh).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothAt TensorLinear
open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open _root_.Matrix

variable {θ : V 3} {R : Mat 3 3}

/-- Symmetric, transverse, (screen) trace-free. -/
structure STF (θ : V 3) (R : Mat 3 3) : Prop where
  symm : R.IsSymm
  perp : R *ᵥ θ = 0
  trace : R.trace = 0

namespace STF

lemma smul (h : STF θ R) (c : ℝ) : STF θ (c • R) where
  symm := h.symm.smul c
  perp := by rw [smul_mulVec, h.perp, smul_zero]
  trace := by rw [trace_smul, h.trace, smul_zero]

lemma bil_right (h : STF θ R) (v : V 3) : bil R v θ = 0 := by
  rw [bil, h.perp, dotProduct_zero]

lemma bil_left (h : STF θ R) (v : V 3) : bil R θ v = 0 := by
  rw [bil_comm h.symm, h.bil_right]

lemma neg (h : STF θ R) : STF (-θ) R :=
  ⟨h.symm, by rw [mulVec_neg, h.perp, neg_zero], h.trace⟩

lemma of_hasDerivAt {f : ℝ → Mat 3 3} {u : ℝ}
    (hf : HasDerivAt f R u) (h : ∀ᶠ x in 𝓝 u, STF θ (f x)) : STF θ R := by
  let S : Submodule ℝ (Mat 3 3) :=
    { carrier := {R | STF θ R}
      zero_mem' := ⟨isSymm_zero, zero_mulVec _, trace_zero ..⟩
      add_mem' := fun {A B} (ha : STF θ A) (hb : STF θ B) =>
        ⟨ha.symm.add hb.symm, by rw [add_mulVec, ha.perp, hb.perp, add_zero],
          by rw [trace_add, ha.trace, hb.trace, add_zero]⟩
      smul_mem' := fun c _ ha => smul ha c }
  refine S.closed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope
    (h.filter_mono nhdsWithin_le_nhds |>.mono fun x hx => ?_)
  rw [slope_def_module]
  exact S.smul_mem _ (S.sub_mem hx h.self_of_nhds)

end STF

lemma bil_transverse (R : Mat 3 3) (a b : V 4) :
    bil (transverse R) a b = bil R (sp a) (sp b) := by
  rw [transverse, bil_pull, jacmat_sp_eq_sliceIncl,
    sliceIncl_transpose_mulVec, sliceIncl_transpose_mulVec]

/-- Plane evaluation (all indices down). -/
lemma eval4_plane (l : V 4) (R : Mat 3 3) (a b c d : V 4) :
    eval4 (plane l R) a b c d =
      (l ⬝ᵥ a * l ⬝ᵥ c) * bil R (sp b) (sp d) + bil R (sp a) (sp c) * (l ⬝ᵥ b * l ⬝ᵥ d) -
      (l ⬝ᵥ a * l ⬝ᵥ d) * bil R (sp b) (sp c) - bil R (sp a) (sp d) * (l ⬝ᵥ b * l ⬝ᵥ c) := by
  change eval4 (kulkarni (vecMulVec l l) _) .. = _
  simp only [eval4_kulkarni, bil_vecMulVec, bil_transverse]

lemma eval4_add (D E : T4 4) (a b c d : V 4) :
    eval4 (D + E) a b c d = eval4 D a b c d + eval4 E a b c d := by
  simp only [eval4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] lemma plane_zero (l : V 4) : plane l 0 = 0 := by
  rw [plane, transverse, zero_pull, kulkarni_zero]

/-- Linear dependence on screen tensor. -/
def planeLin (l : V 4) : Mat 3 3 →L[ℝ] T4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := plane l
      map_add' := fun A B => by rw [plane, transverse, add_pull, kulkarni_add]; rfl
      map_smul' := fun c A => by rw [plane, transverse, smul_pull, kulkarni_smul]; rfl }

lemma eta_tx (u : ℝ) (x : V 3) : eta 4 *ᵥ tx u x = tx (-u) x := by
  funext i
  rw [eta_mulVec_apply]
  cases i using Fin.cases
  · rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right (Fin.succ_ne_zero _)]; rfl

namespace STF

lemma transverse_symm (h : STF θ R) : (transverse R).IsSymm := h.symm.pull _

lemma transverse_trace (h : STF θ R) : (eta 4 * transverse R).trace = 0 := by
  have he : (sliceIncl 3)ᵀ * eta 4 * sliceIncl 3 = 1 :=
    (pull_sliceIncl _).trans (sliceMetric_eta _)
  rw [transverse, jacmat_sp_eq_sliceIncl, pull, transpose_transpose,
    ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, he, Matrix.one_mul, h.trace]

lemma transverse_null (h : STF θ R) :
    transverse R *ᵥ eta 4 *ᵥ tx 1 θ = 0 := by
  funext i
  rw [← bil_single_left, bil_transverse, eta_tx, sp_tx, h.bil_right]; rfl

lemma plane_trace (h : STF θ R) (hθ : rad θ = 1) (k j : Fin 4) :
    ∑ i, ∑ l, (eta 4)⁻¹ i l * plane (tx 1 θ) R l k i j = 0 := by
  have hn : bil (eta 4) (tx 1 θ) (tx 1 θ) = 0 := by
    rw [bil_eta_tx, rad_eq_one.mp hθ, mul_one, neg_add_cancel]
  have ht : ∑ i, (eta 4 * transverse R) i i = 0 := h.transverse_trace
  rw [inv_eta]
  tensor_linear unfolding [plane, kulkarni, bil]
    [ht, hn, h.transverse_null, (isSymm_eta 4).eq, h.transverse_symm.eq]

end STF

/-- The phase wedge vanishes. -/
lemma plane_wedge (l : V 4) (R : Mat 3 3) (a b i j k : Fin 4) :
    l i * plane l R a b j k + l j * plane l R a b k i + l k * plane l R a b i j = 0 := by
  tensor_linear unfolding [plane, kulkarni]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {n : ℕ∞ω}

lemma cd_transverse {f : E → Mat 3 3} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => transverse (f y)) x := by
  unfold transverse pull
  smooth_at

lemma cd_plane {l : E → V 4} {f : E → Mat 3 3}
    (hl : ContDiffAt ℝ n l x) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => plane (l y) (f y)) x := by
  have ht := cd_transverse hf
  unfold plane kulkarni
  simp only [of_apply]
  smooth_at

/-- ∂ along the first coordinate as ordinary derivative. -/
lemma hasDerivAt_pd {f : V 4 → E} {u : ℝ} (hf : DifferentiableAt ℝ f (tx u θ)) :
    HasDerivAt (fun s => f (tx s θ)) (pd 0 f (tx u θ)) u := by
  have h := (hasDerivAt_id' u).tx (hasDerivAt_const u θ)
  rw [tx_single_zero] at h
  exact hf.hasFDerivAt.comp_hasDerivAt u h

/-! ## Window profile -/

namespace Window.Ok
variable {w : Window} {k : ℕ} (h : w.Ok k) {u : ℝ}
include h

lemma R_cd {u : E → ℝ} {θ : E → V 3}
    (hu : ContDiffAt ℝ n u x) (hθ : ContDiffAt ℝ n θ x) (hn : n + 1 ≤ k)
    (hr : rad (θ x) = 1) (ht : u x ≤ w.hi (θ x) + w.gap) :
    ContDiffAt ℝ n (fun y => w.R (u y) (θ y)) x := by
  have hc := ((h.news_cd _ hr _ ht).pd 0 hn).comp x (hu.tx hθ)
  exact (contDiffAt_const (c := (-1 / 2 : ℝ))).smul hc

lemma R_stf (hk : k ≠ 0) (hθ : rad θ = 1) (hu : u < w.hi θ + w.gap) :
    STF θ (w.R u θ) := by
  have hdiff := (h.news_cd _ hθ _ hu.le).differentiableAt (by exact_mod_cast hk)
  refine STF.smul (STF.of_hasDerivAt (hasDerivAt_pd hdiff) ?_) _
  filter_upwards [gt_mem_nhds hu] with x hx
  obtain ⟨h1, h2, h3⟩ := h.news_stf _ hθ _ hx.le
  exact ⟨h1, h2, h3⟩

lemma R_early (hk : k ≠ 0) (hθ : rad θ = 1) (hu : u < w.early) :
    w.R u θ = 0 := by
  have hu' : u ≤ w.hi θ + w.gap :=
    hu.le.trans ((h.before _ hθ).trans (le_add_of_nonneg_right h.pos.le))
  have hdiff := (h.news_cd _ hθ _ hu').differentiableAt (by exact_mod_cast hk)
  rw [R, (hasDerivAt_pd hdiff).unique
    ((hasDerivAt_const u 0).congr_of_eventuallyEq ?_), smul_zero]
  filter_upwards [gt_mem_nhds hu] with x hx
  exact h.news_zero _ hθ _ hx.le

variable {t : V 4}

lemma profile_cd (hn : n + 1 ≤ k)
    (ht : 0 < radius t)
    (hout : t 0 ≤ w.hi (angle t) + w.gap)
    (hin : t 0 - 2 * depth t ≤ w.hi (angle t) + w.gap) :
    ContDiffAt ℝ n w.profile t :=
  (cd_plane (contDiffAt_const.tx (cd_angle ht).neg)
    (h.R_cd cd_zero.contDiffAt (cd_angle ht) hn (rad_angle ht) hout)).add
  (cd_plane (contDiffAt_const.tx (cd_angle ht))
    (h.R_cd (cd_zero.contDiffAt.sub (contDiffAt_const.mul (cd_depth ht)))
      (cd_angle ht) hn (rad_angle ht) hin))

lemma profile_single (hk : k ≠ 0) (ht : 0 < radius t)
    (hin : t 0 - 2 * depth t < w.early) :
    w.profile t = plane (tx 1 (-angle t)) (w.R (t 0) (angle t)) := by
  rw [profile, h.R_early hk (rad_angle ht) hin, plane_zero, add_zero]

lemma profile_zero (hk : k ≠ 0) (ht : 0 < radius t)
    (hout : t 0 < w.early) (hin : t 0 - 2 * depth t < w.early) :
    w.profile t = 0 := by
  rw [h.profile_single hk ht hin, h.R_early hk (rad_angle ht) hout, plane_zero]

omit h in
private lemma rad_wall (ht : depth t = 0) : rad (angle t) = 1 :=
  rad_angle (by rw [← one_add_depth, ht, add_zero]; exact zero_lt_one)

lemma eval4_profile_normal (hk : k ≠ 0) (ht : depth t = 0)
    (hu : t 0 < w.hi (angle t) + w.gap) (u : ℝ) (b c d : V 4) :
    eval4 (w.profile t) (tx 0 (u • angle t)) b c d =
      2 * u * ((angle t ⬝ᵥ sp c) * bil (w.R (t 0) (angle t)) (sp b) (sp d) -
        (angle t ⬝ᵥ sp d) * bil (w.R (t 0) (angle t)) (sp b) (sp c)) := by
  have ha := rad_wall ht
  have hs := h.R_stf hk ha hu
  rw [profile, ht, mul_zero, sub_zero, eval4_add]
  simp only [eval4_plane, sp_tx, bil_smul_left, hs.bil_left, Rig.tx_dot, one_mul,
    tx_zero, zero_add, neg_dotProduct, dotProduct_smul, smul_eq_mul,
    rad_eq_one.mp ha, mul_zero, zero_mul, add_zero, sub_zero]
  ring

lemma eval4_profile_wall (hk : k ≠ 0) (ht : depth t = 0)
    (hu : t 0 < w.hi (angle t) + w.gap) (u v : ℝ) (b d : V 4) :
    eval4 (w.profile t) (tx 0 (u • angle t)) b (tx 0 (v • angle t)) d =
      2 * u * v * bil (w.R (t 0) (angle t)) (sp b) (sp d) := by
  have ha := rad_wall ht
  rw [h.eval4_profile_normal hk ht hu, sp_tx, bil_smul_right, (h.R_stf hk ha hu).bil_right,
    mul_zero, mul_zero, sub_zero, dotProduct_smul, smul_eq_mul, rad_eq_one.mp ha, mul_one,
    ← mul_assoc]

lemma eval_profile (hk : k ≠ 0) (hθ : rad θ = 1)
    (hu : u < w.hi θ + w.gap) (v w' : V 4) :
    eval4 (w.profile (tx u θ)) (tx 0 (-θ)) v (tx 0 (-θ)) w' =
      2 * bil (w.R u θ) (sp v) (sp w') := by
  have ht : depth (tx u θ) = 0 := by rw [depth, radius_tx, hθ, sub_self]
  have ha : angle (tx u θ) = θ := by rw [angle_tx, dir_eq hθ]
  simpa only [ha, neg_one_smul, tx_zero, mul_neg_one, neg_neg] using
    h.eval4_profile_wall hk ht (by rwa [tx_zero, ha]) (-1) (-1) v w'

end Window.Ok

/-! ## Radial derivatives -/

lemma Plan.dU_last (L : Plan) (θ : V 3) : L.last.dU θ = tx 1 (-θ) := by
  simp only [Rig.dU, Plan.last, neg_one_smul]

lemma Plan.dD_last (L : Plan) (θ : V 3) : L.last.dD θ = tx 0 (-θ) := by
  simp only [Rig.dD, Plan.last, inv_one, sub_self, neg_one_smul]

lemma hasDerivAt_label {U D : ℝ → ℝ} {a u d : ℝ}
    (hU : HasDerivAt U u a) (hD : HasDerivAt D d a) (θ : V 3) :
    HasDerivAt (fun s => label (U s) (D s) θ) (tx u (d • θ)) a :=
  hU.tx ((hD.const_add 1).smul_const θ)

lemma hasDerivAt_line (a b : ℝ) : HasDerivAt (fun s => a + s * b) b 0 := by
  simpa only [one_mul] using (((hasDerivAt_id' 0).mul_const b).const_add a)

/-- Radial restriction via formula in U and depth. -/
lemma fderiv_radial {F : V 4 → E} {f : V 3 → ℝ → ℝ → E} {t : V 4}
    (ht : 0 < radius t)
    (hf : DifferentiableAt ℝ F t)
    (he : F =ᶠ[𝓝 t] fun y => f (angle y) (y 0) (depth y))
    {u d : ℝ} {e : E}
    (hd : HasDerivAt (fun s => f (angle t) (t 0 + s * u) (depth t + s * d)) e 0) :
    fderiv ℝ F t (tx u (d • angle t)) = e := by
  let p s := label (t 0 + s * u) (depth t + s * d) (angle t)
  have hp : p 0 = t := by simp only [p, zero_mul, add_zero, label_depth]
  have hp' : HasDerivAt p (tx u (d • angle t)) 0 :=
    hasDerivAt_label (hasDerivAt_line _ _) (hasDerivAt_line _ _) _
  have hf' : HasFDerivAt F (fderiv ℝ F t) (p 0) := by rw [hp]; exact hf.hasFDerivAt
  refine (hf'.comp_hasDerivAt 0 hp').unique (hd.congr_of_eventuallyEq ?_)
  have hp'' : Tendsto p (𝓝 0) (𝓝 t) := by
    have hh : Tendsto p (𝓝 0) (𝓝 (p 0)) := hp'.continuousAt
    rwa [hp] at hh
  have hz : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 + (depth t + s * d) :=
    ((hasDerivAt_line (depth t) d).const_add 1).continuousAt.eventually
      (lt_mem_nhds (by simpa only [zero_mul, add_zero, one_add_depth] using ht))
  filter_upwards [hp''.eventually he, hz] with s hs hzs
  exact hs.trans (by rw [angle_label hzs (rad_angle ht), depth_label hzs (rad_angle ht)]; rfl)

namespace Window.Ok
variable {w : Window} {k : ℕ} (h : w.Ok k)
include h

lemma R_hasDeriv (hk : 2 ≤ k) (hθ : rad θ = 1) {u : ℝ} (hu : u < w.hi θ + w.gap) :
    ∃ R, STF θ R ∧ HasDerivAt (fun x => w.R x θ) R u := by
  have hn : (1 : ℕ∞ω) + 1 ≤ k := by exact_mod_cast hk
  have hd := ((h.R_cd contDiffAt_id contDiffAt_const hn hθ hu.le).differentiableAt
    one_ne_zero).hasDerivAt
  refine ⟨_, STF.of_hasDerivAt hd ?_, hd⟩
  filter_upwards [gt_mem_nhds hu] with x hx
  exact h.R_stf (by omega) hθ hx

lemma profile_phase (hk : 2 ≤ k) (L : Plan) {t : V 4}
    (ht : 0 < radius t)
    (hout : t 0 < w.hi (angle t) + w.gap)
    (hin : t 0 - 2 * depth t < w.hi (angle t) + w.gap) :
    ∃ Rout Rin, STF (angle t) Rout ∧ STF (angle t) Rin ∧ ∀ v : V 4,
      fderiv ℝ w.profile t (L.last.push 0 t v) =
        (tx 1 (-angle t) ⬝ᵥ v) • plane (tx 1 (-angle t)) Rout +
        (tx 1 (angle t) ⬝ᵥ v) • plane (tx 1 (angle t)) Rin := by
  obtain ⟨Ro, ho, ho'⟩ := h.R_hasDeriv hk (rad_angle ht) hout
  obtain ⟨Ri, hi, hi'⟩ := h.R_hasDeriv hk (rad_angle ht) hin
  refine ⟨Ro, Ri, ho, hi, fun v => ?_⟩
  have hn : (1 : ℕ∞ω) + 1 ≤ k := by exact_mod_cast hk
  have hd := (h.profile_cd hn ht hout.le hin.le).differentiableAt one_ne_zero
  rw [Rig.push_zero, L.dU_last, L.dD_last]
  refine fderiv_radial (f := fun θ u d => plane (tx 1 (-θ)) (w.R u θ) +
    plane (tx 1 θ) (w.R (u - 2 * d) θ)) ht hd .rfl ?_
  let lo := tx 1 (-angle t)
  let ln := tx 0 (-angle t)
  let li := tx 1 (angle t)
  have hu := hasDerivAt_line (t 0) (lo ⬝ᵥ v)
  have hx := hu.fun_sub ((hasDerivAt_line (depth t) (ln ⬝ᵥ v)).const_mul 2)
  rw [show lo ⬝ᵥ v - 2 * (ln ⬝ᵥ v) = li ⬝ᵥ v by
    simp only [lo, ln, li, Rig.tx_dot, neg_dotProduct]; ring] at hx
  exact (((planeLin lo).hasFDerivAt.comp_hasDerivAt _ ho').scomp_of_eq 0 hu
    (by simp only [zero_mul, add_zero])).add
    (((planeLin li).hasFDerivAt.comp_hasDerivAt _ hi').scomp_of_eq 0 hx
      (by simp only [zero_mul, add_zero]))

end Window.Ok

/-! ## Screen projection algebra -/

/-- Screen inclusion/projection: columns `e_i`. -/
def scr (θ : V 3) : Mat 4 3 := sliceIncl 3 * scrProj θ

lemma outer_mulVec {m n : ℕ} (u : V m) (v w : V n) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

lemma proj_transpose (θ : V 3) : (scrProj θ)ᵀ = scrProj θ := by
  rw [scrProj, transpose_sub, transpose_vecMulVec, transpose_one]

lemma proj_mulVec (θ z : V 3) : scrProj θ *ᵥ z = z - (θ ⬝ᵥ z) • θ := by
  rw [scrProj, sub_mulVec, one_mulVec, outer_mulVec]

lemma proj_trace (hθ : rad θ = 1) : (scrProj θ).trace = 2 := by
  rw [scrProj, trace_sub, trace_vecMulVec, trace_one, Fintype.card_fin, rad_eq_one.mp hθ]
  norm_num

lemma proj_perp (hθ : rad θ = 1) (z : V 3) : θ ⬝ᵥ scrProj θ *ᵥ z = 0 := by
  rw [proj_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, rad_eq_one.mp hθ,
    mul_one, sub_self]

lemma proj_mulVec_perp {z : V 3} (h : θ ⬝ᵥ z = 0) : scrProj θ *ᵥ z = z := by
  rw [proj_mulVec, h, zero_smul, sub_zero]

lemma proj_sq (hθ : rad θ = 1) : scrProj θ * scrProj θ = scrProj θ := by
  refine ext_of_mulVec_single (fun i => ?_)
  rw [← mulVec_mulVec, proj_mulVec_perp (proj_perp hθ _)]

lemma scr_mulVec (θ z : V 3) :
    scr θ *ᵥ z = tx 0 (scrProj θ *ᵥ z) := by
  rw [scr, ← mulVec_mulVec, sliceIncl_mulVec]

lemma scr_col (θ : V 3) (i : Fin 3) :
    (scr θ).col i = tx 0 (scrProj θ *ᵥ Pi.single i 1) := by
  rw [← scr_mulVec, mulVec_single_one]

lemma scr_sp (θ : V 3) (v : V 4) :
    scr θ *ᵥ sp v = tx 0 (screen θ v) := by
  rw [scr_mulVec, proj_mulVec, screen]

lemma scr_transpose (θ : V 3) (v : V 4) :
    (scr θ)ᵀ *ᵥ v = screen θ v := by
  rw [scr, transpose_mul, proj_transpose, ← mulVec_mulVec, sliceIncl_transpose_mulVec,
    proj_mulVec, screen]

lemma eta_pull_scr (hθ : rad θ = 1) : pull (eta 4) (scr θ) = scrProj θ := by
  rw [scr, pull_mul, pull_sliceIncl, sliceMetric_eta, pull, proj_transpose,
    Matrix.mul_one, proj_sq hθ]

lemma screen_perp (hθ : rad θ = 1) (v : V 4) :
    θ ⬝ᵥ screen θ v = 0 := by rw [screen, ← proj_mulVec, proj_perp hθ]

lemma scr_pair (hθ : rad θ = 1) (v : V 4) :
    (scr θ * (scr θ)ᵀ) *ᵥ v = tx 0 (screen θ v) := by
  rw [← mulVec_mulVec, scr_transpose, scr_mulVec, proj_mulVec_perp (screen_perp hθ _)]

/-- Remove screen trace. Intended for transverse tensors. -/
def tf (θ : V 3) (B : Mat 3 3) : Mat 3 3 :=
  B - (B.trace / 2) • scrProj θ

lemma scrTF_tf (θ : V 3) (g : Mat 4 4) :
    scrTF θ g = tf θ (pull g (scr θ)) := by
  rw [scr, pull_mul, pull_sliceIncl, pull, proj_transpose]
  rfl

lemma tf_add (θ : V 3) (A B : Mat 3 3) :
    tf θ (A + B) = tf θ A + tf θ B := by
  rw [tf, trace_add, add_div, add_smul, add_sub_add_comm]
  rfl

lemma tf_smul (θ : V 3) (c : ℝ) (A : Mat 3 3) :
    tf θ (c • A) = c • tf θ A := by
  rw [tf, trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, ← smul_sub]
  rfl

lemma tf_proj (hθ : rad θ = 1) : tf θ (scrProj θ) = 0 := by
  rw [tf, proj_trace hθ, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul, sub_self]

def tfLin (θ : V 3) : Mat 3 3 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := tf θ
      map_add' := tf_add θ
      map_smul' := tf_smul θ }

lemma cd_proj {θ : E → V 3} (h : ContDiffAt ℝ n θ x) :
    ContDiffAt ℝ n (fun y => scrProj (θ y)) x := by
  unfold scrProj vecMulVec
  smooth_at

lemma cd_scr {θ : E → V 3} (h : ContDiffAt ℝ n θ x) :
    ContDiffAt ℝ n (fun y => scr (θ y)) x := by
  have hp := cd_proj h
  unfold scr
  smooth_at

lemma cd_tf {θ : E → V 3} {A : E → Mat 3 3}
    (h : ContDiffAt ℝ n θ x) (ha : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => tf (θ y) (A y)) x := by
  have hp := cd_proj h
  unfold tf
  smooth_at

namespace Plan

variable (L : Plan)

private lemma first_t : L.first.t - L.first.C⁻¹ = -L.first.t := by
  simp only [first, mul_inv]
  ring

lemma eta_dU (θ : V 3) : eta 4 *ᵥ L.first.dU θ = L.first.vD θ := by
  rw [Rig.dU, eta_tx, Rig.vD]

lemma eta_dD (θ : V 3) : eta 4 *ᵥ L.first.dD θ = L.first.vU θ := by
  rw [Rig.dD, eta_tx, Rig.vU, first_t, neg_neg]

lemma eta_vU (θ : V 3) : eta 4 *ᵥ L.first.vU θ = L.first.dD θ := by
  rw [Rig.vU, eta_tx, Rig.dD, first_t]

lemma vU_null (hθ : rad θ = 1) : bil (eta 4) (L.first.vU θ) (L.first.vU θ) = 0 := by
  rw [bil, L.eta_vU, dotProduct_comm, Rig.dD_vU hθ]

lemma vU_scr (hθ : rad θ = 1) (i : Fin 3) :
    bil (eta 4) (L.first.vU θ) ((scr θ).col i) = 0 := by
  rw [Rig.vU, scr_col, bil_eta_tx, smul_dotProduct, proj_perp hθ, mul_zero,
    smul_zero, neg_zero, add_zero]

/-- Minkowski (inverse) metric in null and screen decomposition. -/
lemma eta_split (hC : L.first.C ≠ 0) (hθ : rad θ = 1) :
    eta 4 = vecMulVec (L.first.vU θ) (L.first.vD θ) +
      vecMulVec (L.first.vD θ) (L.first.vU θ) + scr θ * (scr θ)ᵀ := by
  have flip (x y : V 4) : x ⬝ᵥ eta 4 *ᵥ y = eta 4 *ᵥ x ⬝ᵥ y :=
    (bil_comm (isSymm_eta 4) x y).trans (dotProduct_comm ..)
  have hs (v : V 4) : screen θ (eta 4 *ᵥ v) = screen θ v := by
    rw [← tx_sp v, eta_tx, screen, screen, sp_tx, sp_tx]
  refine ext_of_mulVec_single (fun i => ?_)
  let v : V 4 := Pi.single i 1
  have h := Rig.split hC θ (eta 4 *ᵥ v)
  rw [flip, flip, hs, L.eta_dU, L.eta_dD] at h
  rw [add_mulVec, add_mulVec, outer_mulVec, outer_mulVec, scr_pair hθ]
  exact h.symm

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
