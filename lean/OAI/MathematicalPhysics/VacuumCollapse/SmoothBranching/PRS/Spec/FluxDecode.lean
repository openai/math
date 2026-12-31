module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxMomentum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Lab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Profile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Volterra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Decoding spherical EF perturbations

Part of the paired-mode solver (PRS I.C and SB Rb). We implement the map
from a radial profile (not necessarily a solution) to physical fields in
an EF panel, by an auxiliary family.

* First part: extension lemmas for the canonical gas variable, including
  at the polar-axis impingement. We use polynomial sampling in angular
  variables. As in `Sphere.Shot.Volterra`, the radial extension uses a high
  power of compatibility through the horizon and a perspective transform.
* `Flux.family` and its regularity. `Flux.decode` is the output, the pair of
  first variations along the two amplitude directions. The result has the
  correct metric slots and is a mode in the sense of scaling.

The transport equation is identified in the second part of this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open scoped Tempo

open Bichar Render

open Sphere

/-! ## Polar extension in momentum

This is for finite-order smoothness near a horizon, where rays supporting
the gas tail pile up at the radial direction. At polar angle `θ` we read
the gas unknown on the frame bundle at `g * SO.phase θ`. The polynomial
dependence on the frame is used to carry out this polar extension.

We borrow smoothness in the purely radial variables, and combine it with
the elementary homogeneous-extension argument for angular coefficients.
-/

section

def align (g : SO) (w : V 2) := g * SO.phase (polarArg w)

lemma align_ang (g : SO) (w : V 2) : SO.ang (align g w) = SO.ang g :=
  SO.phase_ang ..

lemma align_up (g : SO) (w : V 2) :
    rad w • (align g w).1.col 0 = SO.up g *ᵥ w := by
  rw [← SO.up_ax, align, SO.phase_up, ← mulVec_mulVec]
  congr 1
  exact polarW_arg w

lemma align_eq {g h : SO} (ha : SO.ang g = SO.ang h) {w : V 2} (hw : w ≠ 0)
    (hw' : SO.up g *ᵥ w = SO.up h *ᵥ ax (rad w)) :
    align g w = h :=
  SO.eq_of_ang_col ((align_ang ..).trans ha) <|
    smul_right_injective _ (rad_pos_iff.mpr hw).ne' (by beta_reduce; rw [align_up, hw', SO.up_ax])

lemma align_ax (g : SO) {z} (hz : 0 < z) : align g (ax z) = g := by
  apply align_eq rfl
  · exact rad_pos_iff.mp (by rw [rad_ax hz.le]; exact hz)
  · rw [rad_ax hz.le]

lemma align_polarW (g : SO) (θ) {z} (hz : 0 < z) :
    align g (polarW θ z) = g * SO.phase θ := by
  apply align_eq (SO.phase_ang ..).symm
  · exact rad_pos_iff.mp (by rwa [rad_polarW, abs_of_pos hz])
  · rw [rad_polarW, abs_of_pos hz, SO.phase_up, polarW, mulVec_mulVec]

lemma align_rel {g h : SO} (ha : SO.ang g = SO.ang h) {w : V 2} (hw : w ≠ 0) :
    align g (SO.rel g h *ᵥ w) = align h w := by
  have e := ortho_rad w (SO.ortho_rel ha)
  apply align_eq (ha.trans (align_ang ..).symm) (rad_pos_iff.mp (e.symm ▸ rad_pos_iff.mpr hw))
  rw [mulVec_mulVec, SO.up_mul_rel ha, e, SO.up_ax, align_up]

lemma align_smul {a : ℝ} (ha : 0 < a) (g : SO) (w : V 2) :
    align g (a • w) = align g w := by
  by_cases hw : w = 0
  · rw [hw, smul_zero]
  apply align_eq (align_ang ..).symm (smul_ne_zero ha.ne' hw)
  rw [rad_smul, abs_of_pos ha, SO.up_ax, mul_smul, align_up, mulVec_smul]

end

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

private lemma power_bound {f : V 2 → F}
    (hh : ∀ a : ℝ, 0 < a → ∀ w, f (a • w) = a^(n+1) • f w) (hz : f 0 = 0)
    (hd : ∀ w, w ≠ 0 → ContDiffAt ℝ n f w) :
    ∃ C, ∀ w, ‖f w‖ ≤ C * ‖w‖^(n+1) := by
  have hc : ContinuousOn f (Metric.sphere 0 1) :=
    fun w hw => (hd w (by rintro rfl; simp at hw)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere ..).exists_bound_of_continuousOn hc
  refine ⟨C, fun w => ?_⟩
  by_cases hw : w = 0
  · simp [hw,hz]
  have hp := norm_pos_iff.mpr hw
  have e := hh ‖w‖ hp (‖w‖⁻¹ • w)
  rw [smul_inv_smul₀ hp.ne'] at e
  rw [e, norm_smul, Real.norm_of_nonneg (pow_nonneg hp.le _), _root_.mul_comm C]
  refine mul_le_mul_of_nonneg_left (hC _ ?_) (by positivity)
  simp [norm_smul, hp.ne']

private lemma homogeneous_cd {f : V 2 → F}
    (hh : ∀ a : ℝ, 0 < a → ∀ w, f (a • w) = a^(n+1) • f w) (hz : f 0 = 0)
    (hd : ∀ w, w ≠ 0 → ContDiffAt ℝ n f w) :
    ContDiff ℝ n f := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · subst w
      rw [ContinuousAt, hz]
      obtain ⟨C,hC⟩ := power_bound hh hz hd
      refine squeeze_zero_norm hC ?_
      simpa using! ((continuous_const (y := C)).mul
        (continuous_norm.pow (0+1))).tendsto (0 : V 2)
    · exact (hd w hw).continuousAt
  | succ n ih =>
    obtain ⟨C,hC⟩ := power_bound hh hz hd
    have dz : HasFDerivAt f (0 : V 2 →L[ℝ] F) 0 := by
      apply hasFDerivAt_iff_isLittleO.mpr
      simp only [hz, sub_zero, _root_.zero_apply]
      apply Asymptotics.isLittleO_iff.mpr
      intro c hc
      have t : Tendsto (fun w : V 2 => C * ‖w‖^(n+1)) (𝓝 0) (𝓝 0) := by
        simpa using! ((continuous_const (y := C)).mul
          (continuous_norm.pow (n+1))).tendsto (0 : V 2)
      filter_upwards [t.eventually (gt_mem_nhds hc)] with w hw
      refine (hC w).trans ?_
      rw [pow_succ, ← _root_.mul_assoc]
      exact mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
    have df : Differentiable ℝ f := by
      intro w
      by_cases hw : w = 0
      · exact hw ▸ dz.differentiableAt
      · exact (hd w hw).differentiableAt (by norm_cast)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨df, by simp, ih ?_ dz.fderiv (fun w hw => (hd w hw).fderiv_right (by simp))⟩
    intro a ha w
    apply smul_right_injective _ ha.ne'
    beta_reduce
    have e : (fun w => f (a • w)) = a^(n+1+1) • f := funext (hh a ha)
    rw [← fderiv_comp_smul, e, fderiv_const_smul (df w), smul_smul, pow_succ']

variable {m : ℕ}

private lemma phase_coef {p : SO → ℝ} (hp : APoly m p) (n : ℕ) :
    ContDiff ℝ n (fun w => rad w^(n+1) * p (SO.phase (polarArg w))) := by
  apply homogeneous_cd
  · intro a ha w
    have e := align_smul ha 1 w
    simp only [align, one_mul] at e
    rw [rad_smul, abs_of_pos ha, e, mul_pow, smul_eq_mul, _root_.mul_assoc]
  · simp
  · intro w hw
    exact ((contDiffAt_rad hw).pow _).mul (hp.contDiffAt (g := fun v => SO.phase (polarArg v))
      (fun _ => (cd_phase_arg hw).matrix_elem _ _))

lemma cd_align {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → SO → F} {w : E → V 2} {g : E → SO}
    (hf : ∀ᶠ y in 𝓝 x, APoly m (f y))
    (hd : ∀ g, ContDiffAt ℝ n (fun y => f y g) x)
    (dw : ContDiffAt ℝ n w x) (dg : ContDiffAt ℝ n (fun y => (g y).1) x) :
    ContDiffAt ℝ n (fun y => rad (w y)^(n+1) • f y (align (g y) (w y))) x := by
  let G := IsPoly.grid rotCoord m
  have : ContDiffAt ℝ n (fun y => ∑ i,
      (rad (w y)^(n+1) * G.atom i (SO.phase (polarArg (w y)))) • f y (g y * G.point i)) x := by
    apply ContDiffAt.sum
    intro i _
    have dp := dg.matrix_mul (contDiffAt_const (c := (G.point i).1))
    exact (cdGo x dw (phase_coef (G.mem i) n).contDiffAt).smul
      (IsPoly.contDiffAt_eval (g := fun y => g y * G.point i) hf hd (fun _ => dp.matrix_elem _ _))
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hf] with y hy
  simp only [mul_smul, ← Finset.smul_sum]
  exact congrArg (_ • ·) ((hy.rot_left (g y)).reconstruct G _).symm

end

section
open scoped RealArith
open Sphere.Shooting

private lemma cone {f φ : ℝ × ℝ → ℝ} {q} {x : ℝ} {n : ℕ}
    (cq : ContDiffAt ℝ n q x)
    (hb : ∀ y v, 2 < |v| → φ (y,v) = 0)
    (hf : ∀ᶠ y in 𝓝 x, ∀ v, ContDiffAt ℝ n φ (y,v))
    (he : ∀ᶠ r in 𝓝 (x,(0:ℝ)), 0 < r.2 →
      f r = q r.1 ^ (8 * (n+1)) * φ (r.1, Radial.energy (q r.1) r.2)) :
    ContDiffAt ℝ n (fun r : ℝ × V 2 => f (r.1, rad r.2) / rad r.2 ^ (n+3)) (x, 0) := by
  let d := 8 * (n+1)
  let ψ (r : (ℝ × ℝ) × ℝ) := (r.1.2/2 - r.2)^d * φ (r.1.1,r.2)
  let Q (r : ℝ × V 2) := (r.1,r.2 ⬝ᵥ r.2/2 - q r.1, r.2 ⬝ᵥ r.2)
  have cQ : ContDiffAt ℝ n Q (x,0) := by
    have cs := contDiffAt_snd.dotProduct (k := (n:ℕ∞ω)) (x := (x,(0 : V 2))) contDiffAt_snd
    exact contDiffAt_fst.prodMk (((cs.div_const _).sub
      (cq.comp (x,0) contDiffAt_fst)).prodMk cs)
  have hm : 2*(n+1) < d - (n+3) := by unfold d; omega
  have c : ContDiffAt ℝ n (Perspective.cone (d - (n+3)) ψ) (Q (x,0)) := by
    refine Perspective.cdCone (B := 2) ?_ ?_ hm
    · exact Eventually.of_forall fun y v hv => by simp only [ψ, hb _ v hv, mul_zero]
    · filter_upwards [continuousAt_fst.eventually hf] with y hy
      intro v
      exact (((contDiffAt_fst.snd.div_const _).sub contDiffAt_snd).pow _).mul
        (cdGo (y,v) (contDiffAt_fst.fst.prodMk contDiffAt_snd) (hy v))
  have t : Tendsto (fun r : ℝ × V 2 => (r.1, rad r.2)) (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa using (continuous_fst.prodMk (continuous_rad.comp continuous_snd)).tendsto (x,(0:V 2))
  refine (c.comp _ cQ).congr_of_eventuallyEq ?_
  filter_upwards [t.eventually he] with ⟨y,w⟩ he
  change f (y, rad w) / rad w ^ (n+3) =
    rad w ^ (d - (n+3)) * ((rad w/2 - (w ⬝ᵥ w/2 - q y) / rad w)^d *
      φ (y, (w ⬝ᵥ w/2 - q y) / rad w))
  rcases (rad_nonneg w).eq_or_lt with h|h
  · rw [← h, zero_pow (by omega), zero_pow (by omega), div_zero, zero_mul]
  · have e : rad w/2 - (rad w ^ 2/2 - q y) / rad w = q y / rad w := by
      field_simp; ring
    rw [he h, ← rad_sq, e, div_pow, pow_sub₀ _ h.ne' (by omega)]
    unfold Radial.energy
    field_simp
    exact _root_.mul_comm ..

private lemma tail_energy {q z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (he : 1 < |Radial.energy q z|) :
    Pair.zTail q |Radial.energy q z| = z := by
  have h := Radial.energy_mul q hz.ne'
  unfold Pair.zTail
  generalize Radial.energy q z = e at *
  rw [sq_abs, show e^2 + 2 * q = (e-z)^2 by rarith [h], Real.sqrt_sq_eq_abs]
  rcases (lt_abs.mp he) with h|h
  · rw [abs_of_pos (hz.trans (hz'.trans h)), abs_of_pos (sub_pos.mpr (hz'.trans h)),
      sub_sub_cancel, abs_of_pos hz]
  · rw [abs_of_neg (by linarith : e < 0), abs_of_neg (by linarith : e-z < 0),
      show -e - -(e-z) = -z by ring, abs_neg, abs_of_pos hz]

private lemma energy_tail {q e : ℝ} (hq : -(1/2) < q) (hne : q ≠ 0) (he : 1 < e) :
    0 < Pair.zTail q e ∧ |Radial.energy q (Pair.zTail q e)| = e := by
  have he0 : 0 < e := zero_lt_one.trans he
  unfold Pair.zTail
  have h := Real.sq_sqrt (show 0 ≤ e^2 + 2*q by nlinarith)
  generalize √(e^2 + 2*q) = d at *
  have hd : e-d ≠ 0 := fun he => hne (by rw [sub_eq_zero.mp he] at h; linarith)
  refine ⟨abs_pos.mpr hd, ?_⟩
  have id : |e-d|^2/2 - q = e * (e-d) := by rw [sq_abs]; rarith [h]
  unfold Radial.energy
  rw [id, abs_div, abs_mul, abs_abs, abs_of_pos he0, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hd)]

variable {R : Radial} {m n : ℕ} {P : Profile m} {y : ℝ}

lemma cd_quotient (cq : ContDiffAt ℝ n R.q y)
    (cr : ∀ᶠ t in 𝓝 y, P.RegAt R n t)
    (cs : R.q y = 0 → Sealed R y n P)
    (L : Gas m →L[ℝ] ℝ) (w : V 2) :
    ContDiffAt ℝ n (fun t : ℝ × V 2 => L (P.gas t.1 (rad t.2)) / rad t.2 ^ (n+3)) (y,w) := by
  by_cases hw : w ≠ 0
  · have d := cdGo (n := n) (y,w) contDiffAt_snd (contDiffAt_rad hw)
    have hp := rad_pos_iff.mpr hw
    exact (cdGo _ (cdGo (y,w) (contDiffAt_fst.prodMk d)
      (cr.self_of_nhds.gas _ hp)) L.contDiff.contDiffAt).div (d.pow _) (pow_ne_zero _ hp.ne')
  have := not_not.mp hw; subst w
  let k := 8 * (n+1)
  let B := Icc (1.6:ℝ) 1.9
  have lo {e : ℝ} (he : e ∈ B) : 1 < e := lt_of_lt_of_le (by norm_num) he.1
  by_cases h : R.q y = 0
  case neg =>
    apply cone (f := fun r => L (P.gas r.1 r.2)) (φ := 0) cq
      (fun _ _ _ => rfl) (Eventually.of_forall fun _ _ => contDiffAt_const)
    have id := show ContinuousAt (fun r : ℝ × ℝ => min 1 (|R.q r.1|/3)) (y,0) from
      continuousAt_const.min (((cq.continuousAt.comp continuousAt_fst).abs).div_const _)
    filter_upwards [continuousAt_fst.eventually cr,
      continuousAt_snd.eventually_lt id (by dsimp; positivity)] with r hr g hz
    rw [hr.band _ hz (fun he => g.not_ge <| z_lower hz (he.2.le.trans (by norm_num))),
      map_zero, Pi.zero_apply, mul_zero]
  classical
  let f := fun t e => (R.q t ^ k)⁻¹ • P.gas t (Pair.zTail (R.q t) e)
  let φ := fun r : ℝ × ℝ => if |r.2| ∈ B then L (f r.1 |r.2|) else 0
  apply cone (f := fun r => L (P.gas r.1 r.2)) (φ := φ) cq
  · exact fun _ _ hv => ite_eq_right fun h => hv.not_ge <| h.2.trans (by norm_num)
  · have cd : ∀ᶠ t in 𝓝 y, ∀ e ∈ B, ContDiffAt ℝ n (Function.uncurry f) (t,e) := by
      refine eventually_forall_compact isCompact_Icc (fun e he => ?_)
      rw [← nhds_prod_eq]
      exact (cs h e he).eventually (by simp)
    have z : ∀ᶠ t in 𝓝 y, ∀ v, 1 < |v| → φ (t,v) = L (f t |v|) := by
      filter_upwards [cr, cq.continuousAt.eventually
        (lt_mem_nhds (show -(1/2) < R.q y by rw [h]; norm_num))] with t hr hq v hv
      by_cases he : |v| ∈ B
      · exact ite_eq_left he
      · simp only [φ, ite_eq_right he, f]
        by_cases h' : R.q t = 0
        · rw [h', zero_pow (by unfold k; omega), _root_.inv_zero, zero_smul, map_zero]
        obtain ⟨hp,id⟩ := energy_tail hq h' hv
        rw [hr.band _ hp (fun g => he (id ▸ Ioo_subset_Icc_self g)), smul_zero, map_zero]
    filter_upwards [cd, z.eventually_nhds] with t ht hz v
    by_cases hv : |v| ∈ B
    · refine (cdGo _ (cdGo (t,v) (contDiffAt_fst.prodMk
        (contDiffAt_snd.norm ℝ (abs_pos.mp (zero_lt_one.trans (lo hv))))) (ht _ hv))
        L.contDiff.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually hz,
        continuousAt_snd.abs.eventually (lt_mem_nhds (lo hv))] with ⟨_,_⟩ g h using g _ h
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      exact ((continuousAt_snd (p := (t,v))).abs.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hv)).mono fun _ h => ite_eq_right h
  · filter_upwards [continuousAt_fst.eventually cr,
      continuousAt_snd.eventually (gt_mem_nhds zero_lt_one)] with ⟨t,z⟩ hr hz' hz
    dsimp at hz hz' ⊢
    by_cases he : |Radial.energy (R.q t) z| ∈ B
    · have e := tail_energy hz hz' (lo he)
      have hq : R.q t ≠ 0 := by
        intro h
        unfold Pair.zTail at e
        rw [h, mul_zero, add_zero, Real.sqrt_sq (abs_nonneg _), sub_self, abs_zero] at e
        exact hz.ne e
      simp only [φ, ite_eq_left he, f, e, map_smul, smul_eq_mul]
      exact (mul_inv_cancel_left₀ (pow_ne_zero _ hq) _).symm
    · rw [hr.band _ hz (fun g => he (Ioo_subset_Icc_self g)), map_zero]
      simp only [φ, ite_eq_right he, mul_zero]

end

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E}

lemma cd_gas {n : ℕ} {y : E → ℝ} {w : E → V 2} {g : E → SO}
    {R : Radial} {P : Profile m}
    (cq : ContDiffAt ℝ n R.q (y x))
    (cr : ∀ᶠ t in 𝓝 (y x), P.RegAt R n t)
    (cs : R.q (y x) = 0 → Sealed R (y x) n P)
    (dy : ContDiffAt ℝ n y x) (dw : ContDiffAt ℝ n w x)
    (dg : ContDiffAt ℝ n (fun x => (g x).1) x) :
    ContDiffAt ℝ n (fun t => (rad (w t)^2)⁻¹ • P.gas (y t) (rad (w t)) (align (g t) (w t))) x := by
  let f := fun t h => (rad (w t) ^ (n+3))⁻¹ • P.gas (y t) (rad (w t)) h
  have df (h : SO) : ContDiffAt ℝ n (fun t => f t h) x := by
    have d (L : ℂ →L[ℝ] ℝ) : ContDiffAt ℝ n (fun t => L (f t h)) x := by
      refine (cdGo _ (dy.prodMk dw) (cd_quotient cq cr cs
        (L.comp ((Angular.eval h).restrictScalars ℝ)) _)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      dsimp only [f]
      rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
      rfl
    exact cdGo x ((d (part 0)).prodMk (d (part 1)))
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  refine (cd_align (Eventually.of_forall fun _ => (P.gas ..).poly.const_smul _) df dw dg)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [f]
  rw [smul_smul, show n+3 = n+1+2 by rfl, pow_add _ (n+1)]
  by_cases h : rad (w t) = 0
  · simp [h]
  rw [mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ h)]

/-! ## Metric data at a frame -/

namespace Lens

def sample (g : SO) : Polar m →L[ℝ] Strain :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ((u.1.1 g).re, (u.1.2.1 g).re, fun i => (u.1.2.2 g i).re,
        realMat 0 (u.2 g))
      map_add' := fun u v => by simp; rfl
      map_smul' := fun a u => by simp; rfl }

lemma sample_eq (g) (u : Polar m) :
    sample g u = ((u.1.1 g).re, (u.1.2.1 g).re, fun i => (u.1.2.2 g i).re, realMat 0 (u.2 g)) :=
  rfl

lemma cd_sample {n : ℕ∞ω} {g : E → SO} {u : E → Polar m}
    (dg : ContDiffAt ℝ n (fun x => (g x).1) x) (du : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun x => sample (g x) (u x)) x :=
  (cdGo x (Angular.contDiffAt_val du.fst.fst dg) (part 0).contDiff.contDiffAt).prodMk
    ((cdGo x (Angular.contDiffAt_val du.fst.snd.fst dg) (part 0).contDiff.contDiffAt).prodMk
      ((contDiffAt_pi.mpr fun i => cdGo x (contDiffAt_pi.mp
        (Angular.contDiffAt_val du.fst.snd.snd dg) i) (part 0).contDiff.contDiffAt).prodMk
        (cdGo x (Angular.contDiffAt_val du.snd dg) (realMat 0).contDiff.contDiffAt)))

lemma sample_symm (g) (u : Polar m) : (sample g u).H.IsSymm :=
  Matrix.IsSymm.ext fun _ _ => congrArg Complex.re ((u.2.symm g).apply _ _)

lemma sample_trace (g) (u : Polar m) : (sample g u).H.trace = 0 := by
  change (realMat 0 (u.2 g)).trace = _
  simpa [trace] using congrArg (part 0) (u.2.trace g)

lemma sample_rot {g h : SO} (e : SO.ang g = SO.ang h) (u : Polar m) :
    Rot (sample g u) (sample h u) (SO.rel g h) where
  f := congrArg Complex.re (u.1.1.frame e).symm
  speed := congrArg Complex.re (u.1.2.1.frame e).symm
  Z := by
    simp only [sample_eq, Strain.Z, ← u.1.2.2.frame e]
    ext
    simp [mulVec, dotProduct, rel]
  H := by
    simp only [sample_eq, Strain.H, ← u.2.frame e]
    exact realMat_pullC 0 (SO.rel g h) (u.2 g)

lemma strain_eq (q : ℝ) (g : SO) (u : Polar m) :
    strain q (sample g u) = realMat 0 (Polar.eval q g u) := by
  rw [Polar.eval_apply, Source.eval_apply, Polar.asSource_apply, Data.eval_apply, Data.eval_apply,
    strain, dR, (sample_symm g u).eq, baseVariation, sample_eq]
  have b0 a b c d M : blocks a b c d M 0 = pack4 a b 0 := rfl
  have b1 a b c d M : blocks a b c d M 1 = pack4 c d 0 := rfl
  have b2 a b c d M (i : Fin 2) : blocks a b c d M i.succ.succ = pack4 0 0 (M i) :=
    blocks_succ_succ ..
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, transpose_apply,
    vecMulVec_apply, realMat_apply, baseMat, ang, ds, smul_eq_mul, Strain.H, Strain.v,
    Strain.Z, Strain.f]
  cases i using ef_cases <;> cases j using ef_cases <;>
    simp [b0, b1, b2, pack4_succ_succ, join_ss, join_sy, join_sa,
      join_ys, join_yy, join_ya, join_as, join_ay, join_aa] <;> try rfl
  · ring
  · rename_i i j
    rw [(u.2.symm g).apply i j]
    simp only [Matrix.one_apply]
    split <;> simp <;> ring

end Lens

/-! ## Decoder

From a profile, make an actual family of fields in a panel. We are only
after its infinitesimal properties but it's useful to write down this
family (e.g. integral transformations are mode-independent).

Introduce a small complex amplitude a; use the real part after scaling
the wave by a. Thus we vary in the two real directions 1 and −I for the
real and imaginary outputs.
-/

namespace Flux

def scale (s : ℝ) : ℝ := Real.exp (-s) / √Real.pi

def pulse (ν a : ℂ) (s : ℝ) : ℂ := a * Complex.exp (-ν * s)

@[simp] lemma pulse_zero (ν s) : pulse ν 0 s = 0 := zero_mul _

lemma pulse_smul (ν a s) (t : ℝ) : pulse ν (t • a) s = t • pulse ν a s :=
  smul_mul_assoc ..

lemma cd_pulse {n : ℕ∞ω} (ν : ℂ) {a : E → ℂ} {s : E → ℝ}
    (da : ContDiffAt ℝ n a x) (ds : ContDiffAt ℝ n s x) :
    ContDiffAt ℝ n (fun x => pulse ν (a x) (s x)) x :=
  da.mul (contDiffAt_const.mul (cplx ds)).cexp

variable (S : Box) (i : Bool) (ν : ℂ) (P : Profile m)

def lens (t : ℝ × ℝ) (g : SO) : Lens := ((S.panel i).frame t g, S.q i t.2, S.a i t)

def shape (a : ℂ) (t : ℝ × ℝ) (g : SO) : Strain :=
  Lens.sample g (pulse ν a t.1 • (P.state t.2).1)

def leaf (a : ℂ) (t : ℝ × ℝ) (g : SO) (w : V 2) :=
  let z := rad w
  scale t.1 * ((S.p.rad i).f t.2 z + (pulse ν a t.1 * P.gas t.2 z (align g w)).re) / z^2

def model (a : ℂ) (t : ℝ × ℝ) (g : SO) :=
  ((lens S i t g).metric (shape ν P a t g),
    (lens S i t g).root (Box.sign i) (shape ν P a t g) (leaf S i ν P a t g))

open Classical in
/-- Use the panel location where possible, default to background. -/
def family (a : ℂ) : Motion :=
  fun x => if h : x ∈ S.Domain i (Iio (S.top i))
    then model S i ν P a h.choose h.choose_spec.2.choose
    else background S x

@[simp] lemma shape_zero (t g) : shape ν P 0 t g = 0 := by simp [shape]

lemma shape_smul (r : ℝ) (a t g) : shape ν P (r • a) t g = r • shape ν P a t g := by
  rw [shape, pulse_smul, smul_assoc, map_smul, shape]

variable {S i} {t : ℝ × ℝ}

section
variable (H : S.Valid) (hy : t.2 < S.top i)
include H hy

lemma lens_valid (g) : (lens S i t g).Valid (Box.sign i) 0 :=
  Lens.valid_zero _ (H.view _ hy g)

omit H hy in
lemma leaf_rot {g h : SO} (e : SO.ang g = SO.ang h) (a w) :
    leaf S i ν P a t h w = leaf S i ν P a t g (SO.rel g h *ᵥ w) := by
  simp only [leaf, ortho_rad _ (SO.ortho_rel e)]
  by_cases hw : w = 0
  · simp [hw]
  rw [align_rel e hw]

lemma model_rot {g h : SO} (e : SO.ang g = SO.ang h) (a) :
    model S i ν P a t h = model S i ν P a t g := by
  have r : Lens.Rot (shape ν P a t g) (shape ν P a t h) (SO.rel g h) :=
    Lens.sample_rot e _
  have o := SO.ortho_rel e
  have d : lens S i t h = (lens S i t g).rotate (SO.rel g h) :=
    Prod.ext (Panel.frame_rel e
      ((H.regular_one hy g).smooth.differentiableAt one_ne_zero)).symm rfl
  rw [model, d, r.rot_metric o, r.rot_root o (leaf_rot ν P e a), model]

lemma model_zero (g) :
    model S i ν P 0 t g = background S ((S.panel i).atFrame t g) := by
  rw [model, shape_zero]
  refine Prod.ext (Lens.metric_zero _ (H.view _ hy g)) ?_
  apply Lens.root_base _ (H.view _ hy g) (H.arc _ hy g)
  · simp [background, Box.B, Gas.promote]
  · intro w
    simp [leaf, scale]
    ring

lemma family_eq (a g) :
    family S i ν P a ((S.panel i).atFrame t g) = model S i ν P a t g := by
  have hx := (H.atFrame_domain i t g (Iio (S.top i))).mpr hy
  have e := H.injective i univ (mem_univ _) (mem_univ _) hx.choose_spec.2.choose_spec.symm
  rw [family, dite_eq_left hx]
  -- avoid rewriting inside choose
  exact (congrArg (model S i ν P a · _) e.1.symm).trans (model_rot ν P H hy e.2 _)

end

lemma family_zero (H : S.Valid) (i : Bool) : family S i ν P 0 = background S := by
  funext x
  by_cases hx : x ∈ S.Domain i (Iio (S.top i))
  · obtain ⟨t,hy,g,rfl⟩ := hx
    rw [family_eq ν P H hy, model_zero ν P H hy]
  · rw [family, dite_eq_right hx]

/-- Hypotheses used to read a perturbation and differentiate it at
a frame (with punctured momentum space). The last condition is only
needed at the horizon, for full Cartesian smoothness. -/
structure On (S : Box) (i : Bool) (P : Profile m) (n : ℕ) (y : ℝ) : Prop where
  valid : S.Valid
  order : 2 ≤ n
  loc : y < S.top i
  small : y = S.p.c i → S.p.Small i n
  smooth : ∀ᶠ y in 𝓝 y, P.RegAt (S.p.rad i) n y
  tail : y = S.p.c i → Sealed (S.p.rad i) y n P

variable {P} {n : ℕ} {y : ℝ}

namespace On

variable (h : On S i P n y)
include h

lemma nonzero : (n : ℕ∞ω) ≠ 0 := by have := h.order; norm_cast; omega

lemma reg : P.RegAt (S.p.rad i) n y := h.smooth.self_of_nhds

lemma radial : RadialAt (S.p.rad i) n y :=
  radialAt h.valid.pair h.loc (or_iff_not_imp_right.mpr (fun he =>
    h.valid.q_ne (mt h.small he) h.loc))

lemma sealed : S.q i y = 0 → Sealed (S.p.rad i) y n P :=
  fun e => h.tail (by_contra fun ne => h.valid.q_ne ne h.loc e)

end On

lemma nat_le_top (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top

lemma On.exactAt (h : On S i P n t.2) (g) :
    (background S).ExactAt n ((S.panel i).atFrame t g) :=
  background_exact h.valid (h.valid.regular_atFrame h.order h.loc g h.small)

lemma leaf_zero (H : S.Valid) (hy : t.2 < S.top i) (P : Profile m) (g w) :
    leaf S i ν P 0 t g w =
    S.B ((S.panel i).atFrame t g) ((lens S i t g).cart (Box.sign i) 0 1 w) := by
  change _ = (background S ((S.panel i).atFrame t g)).2 _
  rw [← model_zero ν P H hy, model, shape_zero]
  simp [(lens_valid H hy g).root_cart _ one_pos, Lens.hom]

namespace On
section

variable {t : E → ℝ × ℝ} {g : E → SO} {a : E → ℂ}
    (h : On S i P n (t x).2)
    (dt : ContDiffAt ℝ n t x)
    (dg : ContDiffAt ℝ n (fun x => (g x).1) x)
    (da : ContDiffAt ℝ n a x)
include h dt dg

lemma cd_place : ContDiffAt ℝ n (fun x => (S.panel i).atFrame (t x) (g x)) x :=
  cdGo x (dt.prodMk (SO.contDiffAt_ang dg))
    ((h.valid.regular h.loc (g x)).smooth.of_le (nat_le_top n))

lemma cd_lens : ContDiffAt ℝ n (fun x => lens S i (t x) (g x)) x := by
  have hp := h.valid.regular h.loc (g x)
  exact (Panel.contDiffAt_frame (hp.smooth.of_le (by rw [← Nat.cast_succ]; exact nat_le_top _))
    dt dg).prodMk <| (cdGo x dt.snd h.radial.q).prodMk
      ((dt.fst.neg.exp.div (cdGo x dt.snd h.radial.R) (h.valid.R_pos h.loc).ne').pow 2)

include da

lemma cd_shape : ContDiffAt ℝ n (fun x => shape ν P (a x) (t x) (g x)) x :=
  Lens.cd_sample dg ((cd_pulse ν da dt.fst).smul (cdGo x dt.snd h.reg.state).fst)

lemma cd_leaf {w : E → V 2} (dw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun x => leaf S i ν P (a x) (t x) (g x) (w x)) x := by
  have v := lens_valid h.valid h.loc (g x)
  have dc := Lens.cd_cart (σ := Box.sign i) (h.cd_lens dt dg) (contDiffAt_const (c := 0))
    contDiffAt_const dw (one_ne_zero) v.detA
  have db := cdGo x ((h.cd_place dt dg).prodMk dc)
    ((h.exactAt (g x)).root _ (v.cart_ne one_pos _))
  have ds : ContDiffAt ℝ n (fun x => scale (t x).1) x := dt.fst.neg.exp.div_const _
  have df := cd_gas (y := fun x => (t x).2) (x := x) h.radial.q h.smooth h.sealed dt.snd dw dg
  refine (db.add (ds.mul (cdGo x ((cd_pulse ν da dt.fst).mul df)
    (part 0).contDiff.contDiffAt))).congr_of_eventuallyEq ?_
  filter_upwards [dt.snd.continuousAt.eventually (gt_mem_nhds h.loc)] with u hu
  simp only [Function.uncurry, Motion.B, background]
  rw [← leaf_zero ν h.valid hu P, mul_smul_comm, map_smul]
  simp only [smul_eq_mul, part_zero, leaf, pulse_zero, zero_mul, Complex.zero_re, add_zero]
  ring

end

lemma leaf_band (H : S.Valid) (hy : t.2 < S.top i) (hb : Banded (S.q i t.2) (P.gas t.2))
    {w : V 2} (he : |Radial.energy (S.q i t.2) (rad w)| ∉ Ioo 1.6 1.9)
    (a g) : leaf S i ν P a t g w = 0 := by
  rcases (rad_nonneg w).eq_or_lt with h|h
  · simp [leaf, ← h]
  · simp only [leaf, f_zero H.pair hy h he, hb _ h he]
    simp

lemma leaf_far (H : S.Valid) (hy : t.2 < S.top i) (hb : Banded (S.q i t.2) (P.gas t.2))
    {w : V 2} (hk : max 0 (5 + S.q i t.2) < rad w)
    (a g) : leaf S i ν P a t g w = 0 := by
  obtain ⟨hz,h⟩ := max_lt_iff.mp hk
  apply leaf_band ν H hy hb
  exact fun he => h.not_ge (z_upper hz (he.2.le.trans (by norm_num)))

/-! Returning to Cartesian coordinates. -/

/-- Locally, positions can be read smoothly in the panel. -/
lemma atlas (H : S.Valid) (hy : t.2 < S.top i)
    {z : E → V 4} (dz : ContDiffAt ℝ n z x)
    (g : SO) (e : z x = (S.panel i).atFrame t g) :
    ∃ (u : E → ℝ × ℝ) (G : E → SO), ContDiffAt ℝ n u x ∧
      ContDiffAt ℝ n (fun x => (G x).1) x ∧ u x = t ∧
      ∀ᶠ x in 𝓝 x, (u x).2 < S.top i ∧ (S.panel i).atFrame (u x) (G x) = z x := by
  have hn : sp (z x) ≠ 0 := e.symm ▸ H.sp_ne i t g
  have hs : S.loc i (z x) = t := e.symm ▸ H.loc_atFrame i t g
  have du := cdGo _ dz ((H.loc_cd hn (hs.symm ▸ hy)).of_le (nat_le_top n))
  have hv := dz.sp.continuousAt.eventually_ne hn
  obtain ⟨G,dG,hG⟩ := SO.exists_cd_ang (cdGo x dz.sp (contDiffAt_dir hn))
    (hv.mono fun _ h => rad_dir h)
  refine ⟨_, _, du, dG, hs, ?_⟩
  filter_upwards [hv,hG,du.snd.continuousAt.eventually
    (gt_mem_nhds (hs.symm ▸ hy))] with y hn hg hl
  exact ⟨hl, by rw [Panel.atFrame,hg]; exact H.point_loc i hn⟩

lemma smooth_family (h : On S i P n t.2) (g) :
    Motion.Family (family S i ν P) n 0 ((S.panel i).atFrame t g) where
  metric := by
    let x : ℂ × V 4 := (0, (S.panel i).atFrame t g)
    obtain ⟨u,G,du,dG,e,ep⟩ := atlas (x := x) (n := n) h.valid h.loc contDiffAt_snd g rfl
    have hx : On S i P n (u x).2 := e.symm ▸ h
    refine (Lens.cd_metric (hx.cd_lens du dG) (hx.cd_shape ν du dG contDiffAt_fst)
      (σ := Box.sign i) ?_).congr_of_eventuallyEq ?_
    · rw [show x.1 = 0 by rfl, shape_zero]; exact lens_valid h.valid hx.loc _
    · filter_upwards [ep] with z hz
      have e := family_eq ν P h.valid hz.1 z.1 (G z)
      rw [hz.2] at e
      exact congrArg Prod.fst e
  root p hp := by
    let x : ℂ × V 4 × V 3 := (0, (S.panel i).atFrame t g, p)
    obtain ⟨u,G,du,dG,e,ep⟩ := atlas (x := x) (n := n) h.valid h.loc contDiffAt_snd.fst g rfl
    have hx : On S i P n (u x).2 := e.symm ▸ h
    refine (Lens.cd_root (σ := Box.sign i) (hx.cd_lens du dG)
      (hx.cd_shape ν du dG contDiffAt_fst)
      (fun _ => hx.cd_leaf ν du dG contDiffAt_fst) ?_ contDiffAt_snd.snd hp ?_).congr_of_eventuallyEq ?_
    · let K z := max 0 (5 + S.q i (u z).2)
      have dc : ContinuousAt K x := continuousAt_const.max <| continuousAt_const.add
        (cdGo x du.snd hx.radial.q).continuousAt
      obtain ⟨b,hb⟩ := exists_gt (K x)
      refine ⟨b, ?_⟩
      filter_upwards [dc.eventually (gt_mem_nhds hb), ep,
        du.snd.continuousAt.eventually hx.smooth] with z hb hz hr w hw
      exact leaf_far ν h.valid hz.1 hr.band ((mem_Iio.mp hb).trans hw) _ _
    · rw [show x.1 = 0 by rfl, shape_zero]; exact lens_valid h.valid hx.loc _
    · filter_upwards [ep] with z hz
      have e := family_eq ν P h.valid hz.1 z.1 (G z)
      rw [hz.2] at e
      exact congrFun (congrArg Prod.snd e) _

end On

/-! ## Reading the tangent -/

def coord (j : Fin 2) : ℂ := if j = 0 then 1 else -Complex.I

lemma coord_part (j) (z : ℂ) : (coord j * z).re = part j z := by
  fin_cases j <;> simp [coord]

lemma realMat_coord {n k : ℕ} (j) (A : CMat n k) :
    realMat 0 (coord j • A) = realMat j A :=
  Matrix.ext fun _ _ => coord_part j _

lemma pulse_part (j) (s : ℝ) (z : ℂ) :
    (pulse ν (coord j) s * z).re = part j (Complex.exp (-ν * s) * z) := by
  rw [pulse, _root_.mul_assoc, coord_part]

variable (S i P)

def curve (j : Fin 2) (r : ℝ) : Motion := family S i ν P (r • coord j)

def decode (j : Fin 2) : Motion := Motion.velocity (curve S i ν P j)

variable {S i}

lemma curve_zero (H : S.Valid) (i) (j) : curve S i ν P j 0 = background S := by
  rw [curve, zero_smul, family_zero _ _ H]

lemma curve_eq (H : S.Valid) (hy : t.2 < S.top i) (j r g) :
    curve S i ν P j r ((S.panel i).atFrame t g) = model S i ν P (r • coord j) t g :=
  family_eq ν P H hy _ _

variable {P}

namespace On

variable (h : On S i P n t.2)
include h

lemma smooth_curve (g j) :
    Motion.Family (curve S i ν P j) n 0 ((S.panel i).atFrame t g) :=
  Motion.Family.via (f := fun r : ℝ => r • coord j) 0
    (by simpa using h.smooth_family ν g) (contDiffAt_id.smul contDiffAt_const)

lemma decode_reg {k} (hk : k+1 ≤ n) (g j) :
    (decode S i ν P j).Reg k ((S.panel i).atFrame t g) := by
  refine ((h.smooth_curve ν g j).of_le hk).velocity_reg
    (.of_forall fun r => ?_) (.of_forall fun r => ?_) (.of_forall fun r => ?_)
  · rw [Motion.g, curve_eq ν P h.valid h.loc]; exact Lens.metric_symm ..
  · rw [Motion.B, curve_eq ν P h.valid h.loc]; exact Lens.root_zero ..
  · rw [Motion.B, curve_eq ν P h.valid h.loc]; exact Lens.root_homo _ _ _ _
omit h in
lemma deriv_pull {f : ℝ → Mat 4 4} {r d} (h : HasDerivAt f d r) (A : Mat 4 4) :
    HasDerivAt (fun r => pull (f r) A) (pull d A) r := by
  simpa using! ((hasDerivAt_const r Aᵀ).matrix_mul h).matrix_mul (hasDerivAt_const _ A)

lemma metric (g j) :
    (S.panel i).read (decode S i ν P j).g t g =
      S.a i t • realMat j
        (Complex.exp (-ν * t.1) • Polar.eval (S.q i t.2) g (P.state t.2).1) := by
  let A := (S.panel i).frame t g
  let x := (S.panel i).atFrame t g
  have hd := ((h.smooth_curve ν g j).of_le h.order).deriv_g
  have hd' : HasDerivAt (fun r => pull ((curve S i ν P j r).g x) A)
      ((S.panel i).read (decode S i ν P j).g t g) 0 :=
    deriv_pull hd _
  refine hd'.unique ?_
  simp only [x, Motion.g, curve_eq ν P h.valid h.loc, model, shape_smul]
  refine ((lens S i t g).deriv_metric _ (lens_valid h.valid h.loc g).detA).congr_deriv ?_
  rw [shape, Lens.strain_eq, map_smul, pulse, mul_smul, realMat_coord]
  rfl

end On

/-! ## Mode property -/

variable (P)

lemma family_scale (H : S.Valid) (hy : t.2 < S.top i) (g a) (r : ℝ) :
    let x := (S.panel i).atFrame t g
    let M := family S i ν P (a * Complex.exp (ν * r)) x
    family S i ν P a (Real.exp r • x) = (M.1, (Real.exp r)⁻¹ • M.2) := by
  let t' := (t.1 + -r, t.2)
  have ep : (S.panel i).atFrame t' g = Real.exp r • (S.panel i).atFrame t g := by
    simpa using H.similar i t (-r) g
  have el : lens S i t' g = (lens S i t g).scale (Real.exp r) := by
    refine Prod.ext (by simpa using! H.frame_shift hy (-r) g) (Prod.ext rfl ?_)
    change S.a i t' = _ ^ 2 * S.a i t
    simp only [Box.a, t', neg_add, neg_neg, Real.exp_add]; ring
  have ea : pulse ν a t'.1 = pulse ν (a * Complex.exp (ν * r)) t.1 := by
    simp only [pulse, t', Complex.ofReal_add, Complex.ofReal_neg, _root_.mul_add, neg_mul_neg,
      Complex.exp_add]
    ring
  have eu : shape ν P a t' g = shape ν P (a * Complex.exp (ν * r)) t g := by
    rw [shape, ea]; rfl
  dsimp only
  rw [← ep, family_eq ν P H (t := t') hy, family_eq ν P H hy, model, model, el, eu]
  have hn := (Real.exp_pos r).ne'
  refine Prod.ext (Lens.metric_scale _ hn _) (Lens.root_scale _ _ hn _ (fun w => ?_))
  simp only [leaf, ea]
  simp only [scale, t', neg_add, neg_neg, Real.exp_add]
  ring

open Cyl

private lemma deriv_wave {f g : ℂ → E} {c : ℝ} {w : ℂ}
    (hf : DifferentiableAt ℝ f 0) (e : ∀ a, g a = c • f (a * w)) (j : Fin 2) :
    deriv (fun r : ℝ => g (r • coord j)) 0 =
      cscale (c * w) (fun i => deriv (fun r : ℝ => f (r • coord i)) 0) j := by
  have d (v : ℂ) : HasDerivAt (fun r : ℝ => f (r • v)) (fderiv ℝ f 0 v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf.hasFDerivAt) (Lens.deriv_line v)
  have id : coord j * w = cscale w coord j := by
    fin_cases j <;> apply Complex.ext <;> simp [cscale_fst, cscale_snd, coord]
  simp only [e, smul_mul_assoc, (d _).deriv]
  refine ((d _).const_smul c).deriv.trans ?_
  rw [cscale_mul, cscale_real, id, Pi.smul_apply]
  exact congrArg _ (map_cscale (fderiv ℝ f 0).toLinearMap _ _ _)

variable {P}

lemma On.wave (h : On S i P n t.2) (g) :
    Motion.Wave ν (decode S i ν P) ((S.panel i).atFrame t g) := by
  let x := (S.panel i).atFrame t g
  let M := family S i ν P
  have hf := h.smooth_family ν g
  constructor
  · intro r j
    beta_reduce
    rw [← one_mul (Complex.exp _), ← Complex.ofReal_one]
    refine deriv_wave (f := fun a => (M a).g x)
      (g := fun a => (M a).g (Real.exp r • x)) ?_ (fun a => ?_) j
    · exact (cdGo 0 (contDiffAt_id.prodMk contDiffAt_const) hf.metric).differentiableAt h.nonzero
    · rw [one_smul]
      have := congrArg Prod.fst (family_scale ν P h.valid h.loc g a r); exact this
  · intro r j
    ext p
    have e : Complex.exp ((ν - 1) * r) = ↑((Real.exp r)⁻¹) * Complex.exp (ν * r) := by
      rw [← Real.exp_neg, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_neg]; ring_nf
    rw [cscale_eval, e]
    refine deriv_wave (f := fun a => (M a).B x p)
      (g := fun a => (M a).B (Real.exp r • x) p) ?_ (fun a => ?_) j
    · by_cases hp : p ≠ 0
      · exact (cdGo 0 (contDiffAt_id.prodMk contDiffAt_const)
          (hf.root p hp)).differentiableAt h.nonzero
      · have := not_not.mp hp; subst p
        simp only [Motion.B, M, x, family_eq ν P h.valid h.loc, model, Lens.root_zero]
        exact differentiableAt_const _
    · exact congrFun (congrArg Prod.snd (family_scale ν P h.valid h.loc g a r)) p

/-! ## Zero and vacuum regions -/

lemma decode_zero (H : S.Valid) (hy : t.2 < S.top i) (hp : P.IsAt t.2 0) (j g) :
    decode S i ν P j ((S.panel i).atFrame t g) = 0 := by
  have he (r : ℝ) : curve S i ν P j r ((S.panel i).atFrame t g) =
      background S ((S.panel i).atFrame t g) := by
    rw [curve_eq ν P H hy, ← model_zero ν P H hy, model, model]
    have el (a) : leaf S i ν P a t g = leaf S i ν P 0 t g := by
      ext w
      rcases (rad_nonneg w).eq_or_lt with h|h
      · simp [leaf, ← h]
      · simp [leaf, hp.gas _ h]
    rw [el]
    simp [shape, hp.state]
  simp [decode, Motion.velocity, Motion.g, Motion.B, he]
  rfl

lemma decode_vacuum (H : S.Valid) (hy : t.2 < S.top i)
    (hv : ∀ z, 0 < z → (S.p.rad i).f t.2 z = 0)
    (hp : ∀ z, 0 < z → P.gas t.2 z = 0) (j g) :
    (decode S i ν P j).B ((S.panel i).atFrame t g) = 0 := by
  have hl (a w) : leaf S i ν P a t g w = 0 := by
    rcases (rad_nonneg w).eq_or_lt with h|h
    · simp [leaf, ← h]
    · simp [leaf, hv _ h, hp _ h]
  ext
  simp [decode, Motion.velocity, Motion.B, curve_eq ν P H hy, model, Lens.root, Lens.hom, hl]

end Flux
end

/-!
# Linearized Vlasov in EF panels

Part of the paired-mode solver (PRS I.C and SB Rb4). The main lemma
is `On.transport`, identification between

* Cartesian linearized transport of the gas root, and
* the reduced Vlasov expression `vlasov` at a radial location.

Proof: put the EF family of `Decode` into a stereo chart and apply
`Canon.variation`, i.e. linearize in canonical variables. At chart
center and transverse momentum ax(1) we compute the Hamiltonian
vectors of both the unperturbed Hamiltonian and the unperturbed
root. Thus only two directional derivatives are needed, both along
the first angular axis (`advect`, `deflect`). The latter uses the
first-order state equation for differentiating the metric variables.

Finally, passing between the panels on the overlap is simple because
that same choice of unit transverse momentum is preserved (with
direction reversed). The rate factor only keeps track of which EF
time normalizes the Vlasov equation.
-/

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar hiding Phase
open Render

open scoped Tempo
open Sphere

namespace Flux

open Canon

variable {m n : ℕ} (S : Box) (i : Bool)

/-- Physical momentum corresponding to canonical transverse angular
momentum 1 and positive z. This choice makes sense simultaneously in
both panels on the overlap (up to identifying opposite angular frames). -/
def ticket (t : ℝ × ℝ) (g : SO) (z : ℝ) :=
  z⁻¹ • momentum ((S.panel i).frame t g) (S.q i t.2) (Box.sign i) (ax z)

/-- Speed of Cartesian time along EF time. -/
def rate (t : ℝ × ℝ) (g : SO) (z : ℝ) :=
  ((S.panel i).frame t g *ᵥ arcVel (S.q i t.2) (ax z)) 0

variable {S i} {t : ℝ × ℝ} {z : ℝ}

lemma ticket_ne (H : S.Valid) (hy : t.2 < S.top i) (g) (hz : 0 < z) :
    ticket S i t g z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hz.ne') ((H.view _ hy g).momentum_ne _)

lemma rate_ne (H : S.Valid) (hy : t.2 < S.top i) (g z) : rate S i t g z ≠ 0 :=
  right_ne_zero_of_mul ((H.view _ hy g).arc_pos _).ne'

/-! ## Chart variation -/

namespace Vlasov
open Sphere.Extensions

/-- Chart momentum components. The spherical covector `ζ` in the
orthonormal angular frame differs by the stereo conformal factor from
the canonical chart momentum. This distinction is invisible to first
order at the angular origin. -/
def ζ (p : Phase) := (SO.c (tail2 p.1))⁻¹ • sp p.2

def c (p : Phase) := -p.2 0

def tag (p : Phase) := head2 p.1

def frame (g : SO) (p : Phase) := g * SO.r (tail2 p.1)

variable (S i) (ν : ℂ) (P : Profile m) (g : SO) (j : Fin 2)

def L (p : Phase) := lens S i (tag p) (frame g p)
def U (p : Phase) := shape ν P (coord j) (tag p) (frame g p)

def H (r : ℝ) (p : Phase) := (L S i g p).hamil (r • U ν P g j p) (c p) (ζ p)
def lift (r : ℝ) (p : Phase) := (L S i g p).cart (Box.sign i) (r • U ν P g j p) (c p) (ζ p)

def J (p : Phase) := Lens.jump (U ν P g j p) (c p) (ζ p)

def C (r : ℝ) (p : Phase) :=
  Lens.hom (leaf S i ν P (r • coord j) (tag p) (frame g p)) (c p) (ζ p)

def D (p : Phase) := deriv (C S i ν P g j · p) 0

variable {S i P}

section
variable {r : ℝ} {p : Phase} (hv : S.Valid) (hy : (tag p).2 < S.top i)
    (h : (L S i g p).Valid (Box.sign i) (r • U ν P g j p))
    (hc : 0 < c p)
include hv hy h hc

lemma rule :
    let M := curve S i ν P j r
    let X := (S.panel i).map g
    let x := X p.1
    let k := lift S i ν P g j r p
    Sliced (M.g x) ∧ k ≠ 0 ∧ C S i ν P g j r p = M.B x k ∧
      ∀ v, wav (M.g x) k ⬝ᵥ fderiv ℝ X p.1 v =
           -Box.sign i * (tx (-H S i ν P g j r p) p.2 ⬝ᵥ v) := by
  dsimp only [Motion.g, Motion.B]
  rw [show (S.panel i).map g p.1 =
      (S.panel i).atFrame (tag p) (frame g p) from rfl, curve_eq ν P hv hy, model, shape_smul]
  refine ⟨h.view.sliced, h.cart_ne hc _, (h.root_cart _ hc _).symm, fun v => ?_⟩
  have e : jacmat ((S.panel i).map g) p.1 = (L S i g p).A * SO.zoom (tail2 p.1) :=
    Panel.jacmat_map ((hv.regular_one hy (frame g p)).smooth.differentiableAt one_ne_zero)
  change wav ((L S i g p).metric (r • U ν P g j p)) _ ⬝ᵥ _ = _
  rw [lift, h.wav_cart hc, ← jacmat_mulVec, e, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, transpose_outCov _ _ h.detA, smul_dotProduct, smul_eq_mul]
  congr 1
  have ep (s) : tx s p.2 = pack4 s (p.2 0) (sp p.2) := by rw [pack4, tx_sp]
  induction v using pack4_cases
  rw [SO.zoom_mulVec, Lens.covector, ep, dot_pack4, dot_pack4, dotProduct_smul, ζ,
    smul_dotProduct, smul_inv_smul₀ (SO.c_pos _).ne', c, neg_neg]
  rfl

end

def atZ (t : ℝ × ℝ) (z : ℝ) : Phase :=
  (center4 t, tx (-z⁻¹) (ax 1))

section
variable (t z)

@[simp] lemma tag_at : tag (atZ t z) = t := head2_center4 t
@[simp] lemma c_at : c (atZ t z) = z⁻¹ := neg_neg _
@[simp] lemma frame_at : frame g (atZ t z) = g := by simp [atZ,frame]
@[simp] lemma ζ_at : ζ (atZ t z) = ax 1 := by simp [atZ,ζ]

end

lemma vary (h : On S i P n t.2) (hn : 4 ≤ n) (hz : 0 < z) :
    let p := atZ t z
    let X := (S.panel i).map g
    let F := H S i ν P g j
    let δ := D S i ν P g j
    let R := C S i ν P g j
    let J := J ν P g j
    Var F J p ∧ Var R δ p ∧
    speed (F 0) X p *
        (background S).dL (decode S i ν P j) ((S.panel i).atFrame t g) (ticket S i t g z) =
      fderiv ℝ δ p (χ (F 0) p) - fderiv ℝ J p (sharp (fderiv ℝ (R 0) p)) := by
  intro p X F δ R J
  let x := ((0:ℝ),p)
  have hc : 0 < c p := by simpa [p] using hz
  have hn' : (3 : ℕ∞ω) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hx : On S i P n (tag x.2).2 := by simpa [x,p] using h
  have dt : ContDiffAt ℝ n (fun x => tag x.2) x :=
    cdGo x contDiffAt_snd.fst contDiff_head2.contDiffAt
  have dw := cdGo (n := n) x contDiffAt_snd.fst contDiff_tail2.contDiffAt
  have dg : ContDiffAt ℝ n (fun x => (frame g x.2).1) x :=
    contDiffAt_const.matrix_mul (cdGo x dw SO.contDiff_r.contDiffAt)
  have dl : ContDiffAt ℝ n (fun x => L S i g x.2) x :=
    On.cd_lens (x := x) (t := fun x : ℝ × Phase => tag x.2) hx dt dg
  have du : ContDiffAt ℝ n (fun x => x.1 • U ν P g j x.2) x :=
    contDiffAt_fst.smul (On.cd_shape (x := x) (t := fun x : ℝ × Phase => tag x.2)
      ν hx dt dg contDiffAt_const)
  have dc : ContDiffAt ℝ n (fun x => c x.2) x :=
    (contDiffAt_pi.mp contDiffAt_snd.snd 0).neg
  have dz : ContDiffAt ℝ n (fun x => ζ x.2) x :=
    ((cdGo x dw SO.contDiff_c.contDiffAt).inv (SO.c_pos _).ne').smul contDiffAt_snd.snd.sp
  have f : Var F J p := ⟨(Lens.cd_hamil dl du dc dz hc.ne').of_le hn',
    Eventually.of_forall fun _ => Lens.deriv_hamil ..⟩
  have b : Var R δ p := by
    have d : ContDiffAt ℝ n (Function.uncurry R) x :=
      (On.cd_leaf (x := x) (t := fun x : ℝ × Phase => tag x.2) ν hx dt dg
        (contDiffAt_fst.smul contDiffAt_const) ((dc.inv hc.ne').smul dz)).div
        (dc.pow 2) (pow_ne_zero _ hc.ne')
    refine ⟨d.of_le hn', ?_⟩
    filter_upwards [((continuousAt_const (y := (0:ℝ))).prodMk continuousAt_id).eventually
      (d.eventually (by simp))] with p hp
    exact ((cdGo 0 (contDiffAt_id.prodMk contDiffAt_const) hp).differentiableAt h.nonzero).hasDerivAt
  refine ⟨f,b,?_⟩
  have hv : (L S i g x.2).Valid (Box.sign i) (x.1 • U ν P g j x.2) := by
    rw [show x.1 = 0 from rfl, zero_smul]; exact lens_valid hx.valid hx.loc _
  have ex : X p.1 = (S.panel i).atFrame t g := Panel.map_center4 ..
  have ep : lift S i ν P g j 0 p = ticket S i t g z := by
    simp only [p, lift, L, tag_at, frame_at, c_at, ζ_at, zero_smul]
    rw [(lens_valid h.valid h.loc g).cart_aux (inv_pos.mpr hz)]
    rw [Lens.frame_zero, Lens.Q_zero, Lens.M_zero, one_mulVec, inv_inv, smul_ax, mul_one]; rfl
  rw [← curve_zero ν P h.valid i j, ← ex, ← ep]
  have hr := h.valid.regular h.loc g
  apply variation (p := lift S i ν P g j) (X := X)
    (by rw [ex]; exact (h.smooth_curve ν g j).of_le hn) _ f b
    (hr.map.of_le (by decide)) _ ((Lens.cd_cart (σ := Box.sign i) dl du dc dz hc.ne' hv.detA).of_le
      ((by decide : (1:ℕ∞ω) ≤ 3).trans hn')) (neg_ne_zero.mpr (Box.sign_ne i))
  · filter_upwards [dt.snd.continuousAt.eventually (gt_mem_nhds hx.loc),
      dc.continuousAt.eventually (lt_mem_nhds hc), Lens.ev_valid dl du hv]
      with ⟨r,p⟩ hy hc hv
    exact rule ν g j h.valid hy hv hc
  · rw [curve_zero ν P h.valid, ex]
    exact (h.exactAt g).L
  · intro a b e
    exact (mulVec_injective_iff_det_ne (A := jacmat X p.1)).mpr hr.det
      (by rwa [jacmat_mulVec, jacmat_mulVec])

/-! ## Kinematics at stereo center -/

def loc (s y : ℝ) (w : V 2) (b : ℝ) (l : V 2) : Phase :=
  (pack4 s y w, tx (-b) (SO.c w • l))

lemma loc_at (t z) : loc t.1 t.2 0 z⁻¹ (ax 1) = atZ t z := by
  simp [loc, atZ, center4]

lemma der_loc {s y : ℝ → ℝ} {w : ℝ → V 2} {b : ℝ → ℝ} {l : ℝ → V 2} {s' y' w' b' l'}
    (ds : HasDerivAt s s' 0) (dy : HasDerivAt y y' 0) (dw : HasDerivAt w w' 0)
    (ew : w 0 = 0) (db : HasDerivAt b b' 0) (dl : HasDerivAt l l' 0) :
    HasDerivAt (fun r => loc (s r) (y r) (w r) (b r) (l r))
      (pack4 s' y' w', tx (-b') l') 0 := by
  refine (ds.pack4 dy dw).prodMk (db.neg.tx ?_)
  exact ((derGo 0 dw (SO.contDiff_c (k := 1)).contDiffAt.differentiableAt_one).smul dl).congr_deriv
    (by simp [SO.fderiv_c, ew])

lemma loc_ζ (s y w b l) : ζ (loc s y w b l) = l := by
  simp [ζ, loc, inv_smul_smul₀ (SO.c_pos w).ne']

lemma loc_tag (s y w b l) : tag (loc s y w b l) = (s,y) := rfl
lemma loc_c (s y w b l) : c (loc s y w b l) = b := neg_neg _

lemma H_loc (S i) (P : Profile m) (s y w b l) :
    H S i ν P g j 0 (loc s y w b l) = -(S.q i y * b) + l ⬝ᵥ l / (2*b) := by
  simp [H, loc_ζ, loc_c, Lens.hamil, Strain.Z]; exact Or.inl rfl

lemma Var_diff {F : ℝ → Phase → ℝ} {K p} (f : Var F K p) : DifferentiableAt ℝ (F 0) p :=
  (cdGo p (contDiffAt_const.prodMk contDiffAt_id) f.cd).differentiableAt (by decide)

lemma dH (f : Var (H S i ν P g j) (J ν P g j) (atZ t z))
    (h : On S i P n t.2) (hz : 0 < z) (y' w' b' l') :
    fderiv ℝ (H S i ν P g j 0) (atZ t z) (pack4 0 y' w', tx (-b') l') =
      (S.p.rad i).k t.2 / z * y' - (S.q i t.2 + z^2 / 2) * b' + z * l' 0 := by
  obtain ⟨y,ey,dy⟩ := path t.2 y'
  obtain ⟨w,ew,dw⟩ := path (0:V 2) w'
  obtain ⟨b,eb,db⟩ := path z⁻¹ b'
  obtain ⟨l,el,dl⟩ := path (ax 1) l'
  have d := der_loc (hasDerivAt_const 0 t.1) dy dw ew db dl
  have dq := (ey.symm ▸ (h.valid.pair.frozen _ _ h.loc)).dq.comp _ dy
  have e : loc t.1 (y 0) (w 0) (b 0) (l 0) = atZ t z := by rw [ey,ew,eb,el,loc_at]
  rw [← e]
  refine (derGo (f := H S i ν P g j 0) _ d (e.symm ▸ Var_diff f)).unique ?_
  simp only [H_loc]
  refine ((dq.mul db).neg.add ((dl.dotProduct dl).div (db.const_mul 2)
    (by rw [eb]; positivity))).congr_deriv ?_
  simp only [Function.comp_apply, ey, eb, el, dotProduct_comm (ax 1) l', dot_ax, ax_zero, Box.q]
  field_simp
  ring

lemma C_loc (S i) (P : Profile m) (s y w) {b : ℝ} (hb : 0 < b) (l) :
    C S i ν P g j 0 (loc s y w b l) =
      scale s * (S.p.rad i).f y (rad l / b) / rad l ^ 2 := by
  simp only [C, Lens.hom, leaf, loc_ζ, loc_c, loc_tag, zero_smul, pulse_zero, zero_mul,
    Complex.zero_re, add_zero, rad_smul, abs_of_pos (inv_pos.mpr hb)]
  field_simp

private lemma d_rad {l : ℝ → V 2} {l'} (dl : HasDerivAt l l' 0) (el : l 0 = ax 1) :
    HasDerivAt (fun r => rad (l r)) (l' 0) 0 := by
  have r : rad (l 0) = 1 := by rw [el, rad_ax zero_le_one]
  have h : l 0 ≠ 0 := rad_pos_iff.mp (by rw [r]; exact one_pos)
  refine (derGo 0 dl (contDiffAt_rad (k := 1) h).differentiableAt_one).congr_deriv ?_
  rw [fderiv_rad h, SmoothBranching.dir, r, inv_one, one_smul, el, dotProduct_comm, dot_ax, mul_one]

private lemma d_f {y z : ℝ → ℝ} {y' z' : ℝ} {g : Radial}
    (d : DifferentiableAt ℝ (Function.uncurry g.f) (y 0,z 0))
    (dy : HasDerivAt y y' 0) (dz : HasDerivAt z z' 0) :
    HasDerivAt (fun r => g.f (y r) (z r))
      (y' * Pair.fy g (y 0) (z 0) + z' * Pair.fz g (y 0) (z 0)) 0 := by
  refine (derGo 0 (dy.prodMk dz) d).congr_deriv ?_
  rw [show (y',z') = y' • ((1:ℝ),(0:ℝ)) + z' • ((0:ℝ),(1:ℝ)) by simp, map_add, map_smul, map_smul]
  rfl

lemma dC (f : Var (C S i ν P g j) (D S i ν P g j) (atZ t z))
    (h : On S i P n t.2) (hz : 0 < z) (y' w' b' l') :
    fderiv ℝ (C S i ν P g j 0) (atZ t z) (pack4 0 y' w', tx (-b') l') =
      scale t.1 * (Pair.fy (S.p.rad i) t.2 z * y' - z^2 * Pair.fz (S.p.rad i) t.2 z * b' +
        (z * Pair.fz (S.p.rad i) t.2 z - 2 * (S.p.rad i).f t.2 z) * l' 0) := by
  obtain ⟨y,ey,dy⟩ := path t.2 y'
  obtain ⟨w,ew,dw⟩ := path (0:V 2) w'
  obtain ⟨b,eb,db⟩ := path z⁻¹ b'
  obtain ⟨l,el,dl⟩ := path (ax 1) l'
  have hb : 0 < b 0 := eb.symm ▸ inv_pos.mpr hz
  have r : rad (l 0) = 1 := by rw [el, rad_ax zero_le_one]
  have e : loc t.1 (y 0) (w 0) (b 0) (l 0) = atZ t z := by rw [ey,ew,eb,el,loc_at]
  have d := der_loc (hasDerivAt_const 0 t.1) dy dw ew db dl
  rw [← e]
  refine (derGo (f := C S i ν P g j 0) _ d (e.symm ▸ Var_diff f)).unique ?_
  have dr := d_rad dl el
  have dg : DifferentiableAt ℝ (Function.uncurry (S.p.rad i).f)
      (y 0, rad (l 0) / b 0) := by
    rw [ey]; exact (h.radial.f _).differentiableAt h.nonzero
  refine (((((d_f dg dy (dr.div db hb.ne')).const_mul (scale t.1)).div
    (dr.pow 2) (by simp [r])).congr_deriv ?_).congr_of_eventuallyEq ?_)
  · simp only [Pi.pow_apply, Pi.div_apply, ey, eb, r, one_div, inv_inv, one_pow]
    push_cast
    field_simp
    ring
  · filter_upwards [db.continuousAt.eventually (lt_mem_nhds hb)] with r hr
    exact C_loc _ _ _ _ _ _ _ _ _ hr _

private lemma sharp_ax {M : Phase →L[ℝ] ℝ} {d k z : ℝ}
    (h : ∀ y w b l, M (pack4 0 y w, tx (-b) l) = k*y - d*b + z*l 0) :
    sharp M = (pack4 0 d (ax z), tx (-k) 0) := by
  apply sharp_eq _ _ rfl
  · intro x
    have h := h (x 0) (sp x) 0 0
    simpa [pack4, dotProduct_comm _ x, Bichar.dot_tx, _root_.mul_comm] using h
  · intro p
    have h := h 0 0 (-p 0) (sp p)
    rw [pack4, sp_tx, dotProduct_comm, Bichar.dot_tx, dot_ax]
    simpa [_root_.mul_comm] using h

lemma char_H (f : Var (H S i ν P g j) (J ν P g j) (atZ t z))
    (h : On S i P n t.2) (hz : 0 < z) :
    χ (H S i ν P g j 0) (atZ t z) =
      (pack4 1 (S.q i t.2 + z^2 / 2) (ax z), tx (-((S.p.rad i).k t.2 / z)) 0) := by
  rw [χ, char, sharp_ax (dH ν g j f h hz)]
  simp [dt,pack4,← tx_add]

lemma sharp_C (f : Var (C S i ν P g j) (D S i ν P g j) (atZ t z))
    (h : On S i P n t.2) (hz : 0 < z) :
    sharp (fderiv ℝ (C S i ν P g j 0) (atZ t z)) =
      scale t.1 •
        (pack4 0 (z^2 * Pair.fz (S.p.rad i) t.2 z)
          (ax (z * Pair.fz (S.p.rad i) t.2 z - 2 * (S.p.rad i).f t.2 z)),
          tx (-Pair.fy (S.p.rad i) t.2 z) 0) := by
  rw [Prod.smul_mk, smul_pack4, mul_zero, smul_ax, ← tx_smul, smul_zero, mul_neg]
  apply sharp_ax
  intro _ _ _ _
  rw [dC ν g j f h hz]; ring

lemma speed_H (f : Var (H S i ν P g j) (J ν P g j) (atZ t z))
    (h : On S i P n t.2) (hz : 0 < z) :
    speed (H S i ν P g j 0) ((S.panel i).map g) (atZ t z) = rate S i t g z := by
  rw [speed, char_H ν g j f h hz, ← jacmat_mulVec, rate, arcVel, dot_ax, ax_zero, ← sq]
  rfl

/-! ## Differentiation along the angular-axis path -/

/-- Read a complex angular field with temporal prefactor, real or imaginary part. -/
def out (ν : ℂ) (s : ℝ) (g : SO) (j : Fin 2) : Gas m →L[ℝ] ℝ :=
  (part 0).comp (((pulse ν (coord j) s • Angular.eval g) : Gas m →L[ℂ] ℂ).restrictScalars ℝ)

lemma out_eq (s) (u : Gas m) :
    out ν s g j u = (pulse ν (coord j) s * u g).re := rfl

private lemma der_eval {u : ℝ → Gas m} {w : ℝ → V 2} {u' w'}
    (du : HasDerivAt u u' 0) (dw : HasDerivAt w (ax w') 0) (ew : w 0 = 0) :
    HasDerivAt (fun r => u r (g * SO.r (w r))) ((u' + w' • spin (u 0)) g) 0 := by
  let f := fun p : Gas m × V 2 => p.1 (g * SO.r p.2)
  have df : DifferentiableAt ℝ f (u 0,w 0) :=
    (Angular.contDiffAt_val (k:=1) contDiffAt_fst (contDiffAt_const.matrix_mul
      (cdGo _ contDiffAt_snd SO.contDiff_r.contDiffAt))).differentiableAt_one
  refine (derGo _ (du.prodMk dw) df).congr_deriv ?_
  rw [show (u', ax w') = (u',0) + (0,ax w') by simp, map_add, partial_fst df, partial_snd df, ew]
  rw [Angular.add_apply, Angular.real_smul_apply, spin_apply, Angular.D_apply, pd, ← map_smul]
  have e : (w' • Pi.single (0:Fin 2) (1:ℝ)) = ax w' := by
    ext i; fin_cases i <;> simp [ax]
  have h0 : (fun x => f (x,0)) = ((Angular.eval g).restrictScalars ℝ : Gas m →L[ℝ] ℂ) := by
    ext x : 1; simp [f]; rfl
  rw [e,h0, ContinuousLinearMap.fderiv]
  rfl

lemma der_out {s : ℝ → ℝ} {u : ℝ → Gas m} {w : ℝ → V 2} {s' u' w'}
    (ds : HasDerivAt s s' 0) (du : HasDerivAt u u' 0)
    (dw : HasDerivAt w (ax w') 0) (ew : w 0 = 0) :
    HasDerivAt (fun r => out ν (s r) (g * SO.r (w r)) j (u r))
      (out ν (s 0) g j ((-ν*s') • u 0 + u' + w' • spin (u 0))) 0 := by
  have de := (ds.ofReal_comp.const_mul (-ν)).cexp.const_mul (coord j)
  rw [add_assoc]
  simp only [out_eq, pulse, Angular.add_apply, Angular.smul_apply]
  refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((de.mul (der_eval g du dw ew)).congr_deriv ?_)
  simp only [ew, SO.r_zero, mul_one, Angular.add_apply, smul_eq_mul]; ring

def launch (s y : ℝ) (w : V 2) (z : ℝ) := loc s y w z⁻¹ (ax 1)

lemma der_launch {s y z : ℝ → ℝ} {w : ℝ → V 2} {s' y' w' z'}
    (ds : HasDerivAt s s' 0) (dy : HasDerivAt y y' 0) (dw : HasDerivAt w (ax w') 0)
    (ew : w 0 = 0) (dz : HasDerivAt z z' 0) (hz : z 0 ≠ 0) :
    HasDerivAt (fun r => launch (s r) (y r) (w r) (z r))
      (pack4 s' y' (ax w'), tx (z'/z 0^2) 0) 0 :=
  (der_loc ds dy dw ew (dz.inv hz) (hasDerivAt_const 0 (ax 1))).congr_deriv (by rw [neg_div,neg_neg])

lemma frame_loc (s y w b l) : frame g (loc s y w b l) = g * SO.r w := by simp [frame, loc]

lemma D_launch (S i) (P : Profile m) (s y w) (hz : 0 < z) :
    D S i ν P g j (launch s y w z) = scale s * out ν s (g * SO.r w) j (P.gas y z) := by
  simp only [D, C, Lens.hom, leaf, launch, loc_tag, loc_c, loc_ζ, frame_loc, inv_inv, smul_ax, mul_one,
    rad_ax hz.le, align_ax _ hz, pulse_smul, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
  exact (((((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _).const_mul _).div_const _
    |>.div_const _ |>.congr_deriv (by rw [out_eq]; field_simp)).deriv

lemma advect (F : Var (H S i ν P g j) (J ν P g j) (atZ t z))
    (f : Var (C S i ν P g j) (D S i ν P g j) (atZ t z))
    (h : On S i P n t.2) (hz : 0 < z) :
    let d := (z^2 / 2 + S.q i t.2, -(S.p.rad i).k t.2 * z)
    fderiv ℝ (D S i ν P g j) (atZ t z) (χ (H S i ν P g j 0) (atZ t z)) =
      scale t.1 * out ν t.1 g j
        (fderiv ℝ (Function.uncurry P.gas) (t.2,z) d -
          ((1 + ν) • P.gas t.2 z - z • spin (P.gas t.2 z))) := by
  intro d
  obtain ⟨s,es,ds⟩ := path t.1 1
  obtain ⟨y,ey,dy⟩ := path t.2 d.1
  obtain ⟨w,ew,dw⟩ := path (0:V 2) (ax z)
  obtain ⟨r,er,dr⟩ := path z d.2
  have hr : 0 < r 0 := er.symm ▸ hz
  have dl := (der_launch ds dy dw ew dr hr.ne').congr_deriv
    (g' := χ (H S i ν P g j 0) (atZ t z)) (by
      rw [char_H ν g j F h hz, er]; simp only [d, add_comm (z^2 / 2) (S.q i t.2)]
      congr 2; field_simp)
  have e : launch (s 0) (y 0) (w 0) (r 0) = atZ t z := by rw [es,ey,ew,er,launch,loc_at]
  have dlD := derGo 0 dl (f := D S i ν P g j) (e.symm ▸ f.diff)
  rw [e] at dlD
  refine dlD.unique ?_
  have dscale : HasDerivAt (fun x => scale (s x)) (-scale t.1) 0 :=
    (ds.neg.exp.div_const _).congr_deriv (by simp [es, scale, neg_div])
  have dg := derGo 0 (dy.prodMk dr) (f := Function.uncurry P.gas)
    (by rw [ey,er]; exact (h.reg.gas _ hz).differentiableAt h.nonzero)
  rw [ey,er] at dg
  refine ((dscale.mul (der_out ν g j ds dg dw ew)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.uncurry, ew, SO.r_zero, mul_one, es, ey, er, Complex.ofReal_one]
    rw [neg_mul, ← mul_neg, ← _root_.mul_add, ← map_neg, ← map_add]
    congr 2
    rw [add_smul, one_smul, neg_smul]; abel
  · filter_upwards [dr.continuousAt.eventually (lt_mem_nhds hr)] with x hx
    exact D_launch _ _ _ _ _ _ _ _ _ hx

def gap (z : ℝ) (u : Polar m) : Gas m := Formula.ham 1 (ray 0 z) u

/-- Hamiltonian jump at unit angular momentum. -/
lemma jump_eq (u : Polar m) (a : ℂ) (hz : z ≠ 0) :
    Lens.jump (Lens.sample g (a • u)) z⁻¹ (ax 1) = -(a * gap z u g).re := by
  have h (M : Mat 2 2) : ax 1 ⬝ᵥ M *ᵥ ax 1 = M 0 0 := by
    rw [dotProduct_comm, dot_ax, mul_one]; exact (dot_ax _ _).trans (mul_one _)
  simp [Lens.jump, h, Lens.sample_eq, Strain.v, Strain.Z, Strain.H,
    gap, Formula.ham, ray, val0_apply, val1_apply, val2_apply]
  field_simp
  ring

lemma J_launch (P : Profile m) (s y w) (hz : z ≠ 0) :
    J ν P g j (launch s y w z) = out ν s (g * SO.r w) j (-gap z (P.state y).1) := by
  rw [J, U, shape, launch, loc_c, loc_ζ, loc_tag, frame_loc, jump_eq _ _ _ hz, map_neg, out_eq]

private lemma gap_der_aux {u : ℝ → Polar m} {z : ℝ → ℝ} (v : Polar m) (fy fz : ℝ)
    (du : HasDerivAt u ((z 0 ^ 2 * fz) • v) 0)
    (dz : HasDerivAt z (-(z 0 ^ 2 * fy)) 0)
    (hz : z 0 ≠ 0) :
    HasDerivAt (fun r => -gap (z r) (u r))
      ((-fy:ℂ) • (val0 (u 0).1.2.1 - ((z 0:ℂ)^2/2) • val2 (u 0).2)
        - ((z 0:ℂ)*fz) • Formula.zham (ray 0 (z 0)) v) 0 := by
  have da := ((val0 (m := m)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (deriv_fst (deriv_snd (deriv_fst du)))
  have db := ((val1 (m := m)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (deriv_snd (deriv_snd (deriv_fst du)))
  have dc := ((val2 (m := m)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (deriv_snd du)
  simp only [gap, Formula.ham, ray, one_smul]
  refine (((dz.inv hz).ofReal_comp.smul da).add
    (db.add ((dz.ofReal_comp.div_const 2).smul dc))).neg.congr_deriv ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Function.comp_apply, Formula.zham, Pi.inv_apply,
    ContinuousLinearMap.coe_restrictScalars', ← Complex.coe_smul, map_smul]
  push_cast
  have : (z 0:ℂ) ≠ 0 := by exact_mod_cast hz
  match_scalars <;> field_simp

lemma emit_gap (g : Radial) (s y z : ℝ) (u : State m) (F : SO) :
    out ν s F j (gasSource (g.l y) (ray (g.q y) z) (particle g y z) u) =
      out ν s F j (
        (- (Pair.fy g y z:ℂ)) • (val0 u.1.1.2.1 - ((z:ℂ)^2/2) • val2 u.1.2)
        - ((z:ℂ)*Pair.fz g y z) • Formula.zham (ray 0 z) (du (g.l y) u)
        + (z * Pair.fz g y z - 2 * g.f y z) • spin (-gap z u.1)) := by
  rw [gasSource_apply, Formula.emit, particle, map_neg, ← neg_smul_neg
    (z * Pair.fz g y z - 2 * g.f y z), neg_neg, neg_sub, ← Complex.coe_smul]
  push_cast
  rfl

lemma deflect (F : Var (H S i ν P g j) (J ν P g j) (atZ t z))
    (f : Var (C S i ν P g j) (D S i ν P g j) (atZ t z))
    (h : On S i P n t.2) (hz : 0 < z)
    (hu : (deriv P.state t.2).1 = du ((S.p.rad i).l t.2) (P.state t.2)) :
    let K := gasSource ((S.p.rad i).l t.2) (ray (S.q i t.2) z)
      (particle (S.p.rad i) t.2 z) (P.state t.2)
    fderiv ℝ (J ν P g j) (atZ t z) (sharp (fderiv ℝ (C S i ν P g j 0) (atZ t z))) =
      scale t.1 * out ν t.1 g j K := by
  rw [sharp_C ν g j f h hz, map_smul, smul_eq_mul]
  dsimp only
  rw [emit_gap]
  congr 1
  let fy := Pair.fy (S.p.rad i) t.2 z
  let fz := Pair.fz (S.p.rad i) t.2 z
  obtain ⟨y,ey,dy⟩ := path t.2 (z^2 * fz)
  obtain ⟨w,ew,dw⟩ := path (0:V 2) (ax (z * fz - 2 * (S.p.rad i).f t.2 z))
  obtain ⟨r,er,dr⟩ := path z (-(z^2 * fy))
  have hr : r 0 ≠ 0 := er.symm ▸ hz.ne'
  have dl := der_launch (hasDerivAt_const 0 t.1) dy dw ew dr hr
  rw [er, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hz.ne')] at dl
  have e : launch t.1 (y 0) (w 0) (r 0) = atZ t z := by rw [ey,ew,er,launch,loc_at]
  have dlJ := derGo 0 dl (f := J ν P g j) (e.symm ▸ F.diff)
  rw [e] at dlJ
  refine dlJ.unique ?_
  have ds := (h.reg.state.differentiableAt h.nonzero).hasDerivAt
  have du := deriv_fst (ds.scomp_of_eq 0 dy ey.symm)
  rw [Prod.smul_fst, hu, ← er] at du
  have dk := gap_der_aux _ fy fz du (z := r) (by rw [er]; exact dr) hr
  have de := der_out ν g j (hasDerivAt_const 0 t.1) dk dw ew
  refine (de.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply, ey, er, Complex.ofReal_zero, mul_zero, zero_smul, zero_add]
    rfl
  · filter_upwards [dr.continuousAt.eventually_ne hr] with x hx
    exact J_launch _ _ _ _ _ _ _ hx

end Vlasov

open Vlasov

theorem On.transport (ν : ℂ) {P : Profile m} (h : On S i P n t.2) (hn : 4 ≤ n) (hz : 0 < z)
    (hu : (deriv P.state t.2).1 = du ((S.p.rad i).l t.2) (P.state t.2)) (g j) :
    rate S i t g z * (background S).dL (decode S i ν P j)
      ((S.panel i).atFrame t g) (ticket S i t g z) =
      scale t.1 * out ν t.1 g j (vlasov (S.p.rad i) ν P t.2 z) := by
  obtain ⟨F,f,e⟩ := vary ν g j h hn hz
  rw [← speed_H ν g j F h hz, e, advect ν g j F f h hz, deflect ν g j F f h hz hu,
    ← _root_.mul_sub, ← map_sub, vlasov, sub_sub]

/-! ## Recovering the physical equation

It suffices to check zero on ticket momenta: scale using homogeneity,
then use continuity to fill in both exceptional radial rays.
-/

private lemma homo_L {m : Motion} {x : V 4} (h : ∀ᶠ y in 𝓝 x, m.Reg 3 y) :
    Gas.Homo (-2) (m.L x) := by
  intro c p hc hp
  let v : Phase := (tang (m.g x) p, force m.g x p)
  obtain ⟨f,e,d⟩ := path ((x,p):Phase) v
  have dp (p) (hp : p ≠ 0) := (h.self_of_nhds.root p hp).differentiableAt (by decide)
  have d₁ := derGo _ d (f := Function.uncurry m.B) (e.symm ▸ dp p hp)
  have d₂ := derGo _ ((deriv_fst d).prodMk ((deriv_snd d).const_smul c)) (f := Function.uncurry m.B)
    (by simpa [e] using dp _ (smul_ne_zero hc.ne' hp))
  rw [e] at d₁
  simp only [Pi.smul_apply, e] at d₂
  rw [Motion.L, Gas.liouville, tang_smul _ _ hc, force_smul _ _ _ hc.le]
  refine d₂.unique ((d₁.const_mul _).congr_of_eventuallyEq ?_)
  have := d.continuousAt
  rw [ContinuousAt,e] at this
  filter_upwards [this.fst_nhds.eventually h,
    this.snd_nhds.eventually (eventually_ne_nhds hp)] with _ hy hp
  exact hy.homo hc hp

lemma homo_dL {m h : Motion} {x : V 4}
    (hm : ∀ᶠ y in 𝓝 x, m.Reg 3 y) (hh : ∀ᶠ y in 𝓝 x, h.Reg 3 y)
    (hd : Sliced (m.g x)) : Gas.Homo (-2) (m.dL h x) := by
  intro c p hc hp
  have d (p) (hp : p ≠ 0) :=
    Motion.hasDerivAt_dL hm.self_of_nhds hd hh.self_of_nhds hp
  refine (d _ (smul_ne_zero hc.ne' hp)).unique (((d p hp).const_mul _).congr_of_eventuallyEq ?_)
  refine .of_forall fun t => homo_L (m := m + t • h) ?_ hc hp
  filter_upwards [hm, hh] with _ hm hh using hm.add (hh.smul t)

private lemma fill {v w p : V 3} {f : V 3 → ℝ} (hf : ContinuousAt f p)
    (hz : ∀ u, u ∉ Submodule.span ℝ {v,w} → f u = 0) : f p = 0 := by
  classical
  let X := Submodule.span ℝ {v,w}
  by_cases h : p ∈ X
  · have hX : Module.finrank ℝ X < Module.finrank ℝ (V 3) :=
      (finrank_span_le_card _).trans_lt (by
        by_cases e : v = w <;> simp [V, e])
    obtain ⟨u,hu⟩ := X.exists_of_finrank_lt hX
    have t : Tendsto (fun c : ℝ => c • u + p) (𝓝[≠] 0) (𝓝 p) := by
      simpa [ContinuousWithinAt] using! ((continuous_id.smul (continuous_const (y := u))).add
        (continuous_const (y := p))).continuousWithinAt (x := (0:ℝ)) (s := {0}ᶜ)
    refine isClosed_singleton.mem_of_tendsto (hf.tendsto.comp t) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hz _ (fun he => hu c hc ((X.add_mem_iff_left h).mp he))
  · exact hz p h

lemma dL_zero (H : S.Valid) (hy : t.2 < S.top i) {g : SO} {m h : Motion}
    (hm : ∀ᶠ y in 𝓝 ((S.panel i).atFrame t g), m.Reg 3 y)
    (hh : ∀ᶠ y in 𝓝 ((S.panel i).atFrame t g), h.Reg 3 y)
    (hd : Sliced (m.g ((S.panel i).atFrame t g)))
    (hz : ∀ g z, 0 < z → m.dL h ((S.panel i).atFrame t g) (ticket S i t g z) = 0)
    {p} (hp : p ≠ 0) : m.dL h ((S.panel i).atFrame t g) p = 0 := by
  let A := (S.panel i).frame t g
  apply fill (v := momentum A (S.q i t.2) (Box.sign i) 0) (w := pole A (Box.sign i))
  · exact (cdGo p (contDiffAt_const.prodMk contDiffAt_id) (Motion.cd_dL (k := 1)
      hm.self_of_nhds hd hh.self_of_nhds hp)).continuousAt
  intro u hu
  rcases (H.view _ hy g).rays (p := u)
    (fun e => hu (e.symm ▸ Submodule.zero_mem _)) with ⟨c,hc,w,rfl⟩ | ⟨c,_,rfl⟩
  · have hw : w ≠ 0 := by
      rintro rfl
      exact hu (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
    have hp := rad_pos_iff.mpr hw
    have tz := hz (g * SO.phase (polarArg w)) _ hp
    rw [Panel.atFrame_phase] at tz
    have e := homo_dL hm hh hd (mul_pos hc hp)
      (ticket_ne H hy (g * SO.phase (polarArg w)) hp)
    rwa [tz, mul_zero, ticket, smul_smul, mul_inv_cancel_right₀ hp.ne',
      (H.regular_one hy g).momentum_phase, polarW_arg] at e
  · exact (hu (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ rfl)))).elim

/-! ## Identification on the overlap -/

lemma rate_eq (H : S.Valid) (hy : t.2 < S.top i) (g) (hz : 0 < z) :
    rate S i t g z =
      -(Box.sign i) * S.a i t * z *
        aff (Cyl.met S.g ((S.panel i).atFrame t g)) (ticket S i t g z) := by
  rw [ticket, aff_smul _ _ (inv_nonneg.mpr hz.le), (H.view i hy g).aff_momentum]
  have ha := H.a_pos hy
  unfold rate
  field_simp
  simp [sq, Box.sign_mul_self]

lemma transition (H : S.Valid) (hl : S.p.c i < t.2) (hy : t.2 < S.top i)
    (g) (hz : 0 < z) :
    let t' := (t.1 - S.p.w i t.2, S.p.Y - t.2)
    let z' := 2 * S.q i t.2 / z
    let g' := g * SO.phase Real.pi
    (S.panel (!i)).atFrame t' g' = (S.panel i).atFrame t g ∧
    ticket S (!i) t' g' z' = ticket S i t g z ∧
    rate S i t g z = (-z/z') * rate S (!i) t' g' z' := by
  intro t' z' g'
  have hp : t'.2 < S.top (!i) := (S.lt_top_other i).mpr hl
  have hq := H.q_pos hl hy
  have hz' : 0 < z' := div_pos (by positivity) hz
  have he : (S.panel (!i)).atFrame t' g' = (S.panel i).atFrame t g :=
    (Panel.atFrame_phase _).trans (H.atFrame_match hl hy g).symm
  have hv : ticket S (!i) t' g' z' = ticket S i t g z := by
    have q' : S.q (!i) t'.2 = S.q i t.2 := (H.pair.matching _ _ hl hy).q
    have e : (S.panel (!i)).frame t' g = (S.panel i).frame t g * swapFrame (S.q i t.2) := by
      rw [H.frame_match hl hy, Matrix.mul_assoc, swapFrame_mul, Matrix.mul_one]
    have sc : swapScale (S.q i t.2) (ax z) = z'/z := by
      rw [swapScale,dot_ax,ax_zero]; unfold z'; field_simp
    have sw : polarW Real.pi z' = swapW (S.q i t.2) (ax z) := by
      rw [polarW_pi, swapW, sc, smul_ax, neg_mul, div_mul_cancel₀ _ hz.ne']
    have hw := rad_pos_iff.mp (show 0 < rad (ax z) by rwa [rad_ax hz.le])
    rw [ticket, (H.regular_one hp g).momentum_phase, q', Box.sign_not, sw, e, momentum_swap hq hw,
      sc, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hz'.ne']
    rfl
  refine ⟨he,hv,?_⟩
  have ha : S.a (!i) t' = S.a i t := H.a_match hl hy
  rw [rate_eq H hy g hz, rate_eq H hp g' hz', hv, he, ha, Box.sign_not]
  field_simp

end Flux

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
