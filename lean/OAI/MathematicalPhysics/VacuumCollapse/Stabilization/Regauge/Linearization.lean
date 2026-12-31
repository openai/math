module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Force
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Residual decomposition and linearization

Identifies `residual` as a sum, and the directional derivative of
`force` via that of `residual`.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "D" => Ground (V 4)

/-!
## Residual = principal + force

We pass to the physical metric to use the transformation law for
the constraint one-form, then apply the algebra calculation.
-/

section Decomposition

open Stabilization.Branching.EAlg.Reduced (Param phys)

@[expose] public section

def weight (z : V 4) : ℝ := 2 * z 0

theorem weight_cd {n} : ContDiff ℝ n weight := by unfold weight; fun_prop

theorem weight_dif : Differentiable ℝ weight :=
  weight_cd.differentiable one_ne_zero

theorem physical_eq (q : U) :
    physical q = fun z => mat (phys (weight z) (q.uncurry z)) :=
  funext fun _ => (Reduced.mat_phys ..).symm

theorem env_weight (e : Setup) (q : U) (y z : V 4) :
    (((e.expand 0).env q).uncurry y).2.1.1 = grad weight z := by
  rw [Ground.uncurry, Scene.env, Doctrine.env_dell]
  simp [Scene.actDell, Setup.expand, Paint.basic, poke]
  funext i
  let w : V 4 →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.proj 0
  change _ = fderiv ℝ w z (Pi.single i 1)
  rw [w.fderiv]
  simp [w, Pi.single_apply, eq_comm]

end

private theorem hess_move {v : D} (h : Differentiable ℝ v.uncurry) (z) :
    WJ.hess (move v) z = WJ.hess v.uncurry z := by
  funext a b
  have hb : pd b (move v) = fun y => Pi.single b 1 + pd b v.uncurry y :=
    funext fun y => (pd_fun_add differentiableAt_id (h y)).trans (by rw [← pd_id (x := y)]; rfl)
  rw [WJ.hess, hb, pd_const_add]
  rfl

open Stabilization.Branching.EAlg.Reduced (ReducedAPI)
variable [ReducedAPI]

private theorem physi {p : Param} {s : V 4 → PDE.Ein.Settings} {z} {q : U}
    (hs : p.1.1 = s z) (hw : p.2.1.1 = grad weight z)
    (hc : ContDiff ℝ 1 q.uncurry) (hg : Reduced.Good (q.uncurry z)) :
    Reduced.C (p, q.j1.uncurry z) = PDE.Ein.C s (physical q) z := by
  rw [physical_eq, uncurry_j1]
  exact ReducedAPI.C_phys hs hw (weight_dif z) (hc.differentiable one_ne_zero z) hg

public theorem Compatible.decomposition {q : U} {v : D} (h : Compatible q v)
    (hq : ContDiff ℝ 1 q.uncurry) (hv : ContDiff ℝ 2 v.uncurry)
    (hp : ContDiff ℝ 1 (shove q v).uncurry)
    (e z) :
    residual e q v z = (principal (coeff q) v).uncurry z + (force e q v).uncurry z := by
  let y := move v z
  let s := fun y => ((settings e q v).uncurry y).1.1
  let p := (settings e q v).uncurry y
  let A := jacobian (v.j1.uncurry z)
  let H := WJ.hess v.uncurry z
  have ha := jacmat_move (h.dif z)
  have he : ((e.expand 0).C (shove q v)).uncurry y =
      PDE.Ein.C s (physical (shove q v)) y :=
    physi rfl (env_weight ..) hp (h.good y)
  have hl : (adjust A H p).1.1 = Reduced.pullSettings (move v) s z := by
    rw [Reduced.pullSettings, ha, hess_move h.dif]; rfl
  have hr := physi hl (env_weight ..) hq (h.framed z).good
  have hm : ContDiffAt ℝ 2 (move v) z := contDiffAt_id.add hv.contDiffAt
  rw [← h.pullback, ReducedAPI.C_pull hm (h.det_ne z)
    (physical_isMetric hp.contDiffAt (h.good y)), ha] at hr
  rw [residual, he, ← hr, force_uncurry]
  have hx : (principal (coeff q) v).uncurry z =
      -WJ.boxJet (Reduced.psym (q.uncurry z)) H := by
    change -WJ.boxJet _ (v.j2.uncurry z).2 = _
    rw [uncurry_j2]
    rfl
  rw [hx]
  rw [density, show (payload q v).uncurry z = (q.j1.uncurry z, v.j1.uncurry z) from rfl]
  exact adjust_C A H (pd_comm hv.contDiffAt) p (q.j1.uncurry z) (h.framed z).good (h.framed z).det

end Decomposition

/-!
## Infinitesimal pushforward

The path for differentiating the residual at the base as we vary
the displacement. We parametrize here with a minus sign: the
pushforward is a pullback by the inverse, and two minus signs
cancel to give the Lie derivative.
-/

section Path

section

def slide (w : D) (t : ℝ) : D := -t • w

theorem slide_zero (w : D) : slide w 0 = 0 := by simp [slide]

theorem move_slide_deriv (w : D) (z) :
    HasDerivAt (fun t => move (slide w t) z) (-w.uncurry z) 0 := by
  simpa only [neg_one_smul] using!
    (((hasDerivAt_id' (0 : ℝ)).neg.smul_const (w.uncurry z)).const_add z)

variable {w : D}

theorem slide_jac_deriv (z) :
    HasDerivAt (fun t => jacobian ((slide w t).j1.uncurry z))
      (-jacmat w.uncurry z) 0 := by
  have he (t) : jacobian ((slide w t).j1.uncurry z) = 1 + -t • jacmat w.uncurry z := by
    rw [jacobian, uncurry_j1]
    congr 1
    ext i j
    change pd j (-t • w.uncurry) z i = _
    rw [pd_const_smul]; rfl
  simp only [he]
  simpa only [neg_one_smul] using!
    (((hasDerivAt_id' (0 : ℝ)).neg.smul_const (jacmat w.uncurry z)).const_add 1)

theorem eval_slide_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → V 4 → E} {z} {g'}
    (hf : DifferentiableAt ℝ (Function.uncurry g) (0,z))
    (hd : HasDerivAt (fun t => g t z) g' 0) (w : D) :
    HasDerivAt (fun t => g t (move (slide w t) z))
      (g' - fderiv ℝ (g 0) z (w.uncurry z)) 0 := by
  let L := fderiv ℝ (Function.uncurry g) (0,z)
  have h₁ : g' = L (1,0) := by
    rw [← hd.deriv, ← fderiv_apply_one_eq_deriv]
    exact DFunLike.congr_fun (fderiv_slice1 hf) 1
  have h₂ : fderiv ℝ (g 0) z (w.uncurry z) = L (0, w.uncurry z) :=
    DFunLike.congr_fun (fderiv_slice2 hf) _
  have hl : HasFDerivAt (Function.uncurry g) L (0, move (slide w 0) z) := by
    rw [slide_zero, move_zero]
    exact hf.hasFDerivAt
  rw [h₁, h₂, ← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
  exact hl.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (move_slide_deriv w z))

theorem slide_jac_zero (z) :
    jacobian ((slide w 0).j1.uncurry z) = 1 := by
  rw [slide_zero, j1_zero]
  exact jacobian_zero

private theorem pull_variation
    {g : ℝ → V 4 → Mat 4 4} {z} {g'}
    (hf : DifferentiableAt ℝ (Function.uncurry g) (0,z))
    (hd : HasDerivAt (fun t => g t z) g' 0)
    (he : ∀ᶠ t in 𝓝 0, pull (g t (move (slide w t) z))
      (jacobian ((slide w t).j1.uncurry z)) = g 0 z) :
    g' = Coord.lieDeriv w.uncurry (g 0) z := by
  have hJ := slide_jac_deriv (w := w) z
  have hm := (hJ.matrix_transpose.matrix_mul (eval_slide_deriv hf hd w)).matrix_mul hJ
  have hz := hm.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  rw [slide_jac_zero, slide_zero, move_zero, id_eq] at hz
  simp only [Matrix.transpose_neg, neg_mul, Matrix.transpose_one, one_mul, mul_one,
    mul_neg] at hz
  unfold Coord.lieDeriv
  linear_combination (norm := abel) hz

def path (u : U) (w : D) (t : ℝ) : U := shove u (slide w t)

structure Test (P : ℝ) (u : U) (w : D) : Prop where
  pos : 0 < P
  echo : Echo P u
  echo_w : Echo P w
  good (z) : Reduced.Good (u.uncurry z)
  cd : ContDiff ℝ 3 u.uncurry
  cd_w : ContDiff ℝ 3 w.uncurry

namespace Test

variable {P : ℝ} {u : U} (h : Test P u w)
include h

theorem path_zero : path u w 0 = u := by rw [path, slide_zero, shove_zero h.good]

theorem slide_cd (t) : ContDiff ℝ 3 (slide w t).uncurry :=
  (contDiff_const (c := -t)).smul h.cd_w

private theorem slide_echo (t) : Echo P (slide w t) :=
  fun _ ha z => congrArg (-t • ·) (h.echo_w ha z)

private theorem slide_plot :
    EchoPlot P 3 (pure ()) (fun _ => slide w) (slide w) := by
  refine ⟨fun z => ?_, .of_forall fun _ => h.slide_echo _, .of_forall h.slide_echo⟩
  norm_cast
  exact (contDiff_fst.neg.smul (h.cd_w.comp contDiff_snd)).contDiffAt.tendsCAt

private theorem field {ι : Type} (l : Filter ι) : Converges P 3 l (fun _ => u) u :=
  ⟨fun _ => by norm_cast; exact h.cd.contDiffAt.tendsCAt, .of_forall fun _ => h.echo⟩

private theorem path_plot :
    EchoPlot P 2 (pure ()) (fun _ => path u w) (path u w) :=
  (h.field _).plot.shove h.slide_plot (slide_zero w) h.pos h.good le_rfl

theorem joint (z) :
    ContDiffAt ℝ 2 (fun p : ℝ × V 4 => (path u w p.1).uncurry p.2) (0,z) := by
  simpa using (h.path_plot.tends z).contDiffAt

theorem converges : Converges P 2 (𝓝 0) (path u w) u := by
  simpa only [h.path_zero] using h.path_plot.trace_lim

theorem path_cd : ∀ᶠ t in 𝓝 0, ContDiff ℝ 1 (path u w t).uncurry := by
  simpa using (h.converges.of_le (show 1 ≤ 2 by decide)).ev_cd h.pos

theorem compatible : ∀ᶠ t in 𝓝 0, Compatible u (slide w t) := by
  have ht := h.slide_plot.trace_lim
  rw [slide_zero] at ht
  exact (h.field _).compatible ht (by decide) h.pos h.good

open Stabilization.Branching.EAlg.Reduced (phys vary)

private theorem variation {z a}
    (ha : HasDerivAt (fun t => (path u w t).uncurry z) a 0) :
    mat (vary (weight z) (u.uncurry z) a) =
      Coord.lieDeriv w.uncurry (physical u) z := by
  have he := h.path_zero
  suffices mat (vary (weight z) ((path u w 0).uncurry z) a) =
      Coord.lieDeriv w.uncurry (physical (path u w 0)) z by rwa [he] at this
  refine pull_variation (g := fun t => physical (path u w t)) ?_ ?_ ?_
  · simp only [physical_eq]
    exact mat.differentiableAt.comp _ ((Reduced.phys_cd
      (weight_cd.comp contDiff_snd).contDiffAt (h.joint z)).differentiableAt (by decide))
  · simp only [physical_eq, ← Reduced.fderiv_phys]
    have hd : ContDiffAt ℝ 1 (phys (weight z)) ((path u w 0).uncurry z) :=
      Reduced.phys_cd contDiffAt_const contDiffAt_id
    have hx := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 ha
    exact mat.hasFDerivAt.comp_hasDerivAt 0 hx
  · filter_upwards [h.compatible] with t ht
    rw [he, ← jacmat_move (ht.dif z)]
    exact congrFun ht.pullback z

private theorem J_variation (e : Setup) (z) :
    mat (vary (weight z) (u.uncurry z) (((e.expand 0).J u w).uncurry z)) =
      Coord.lieDeriv w.uncurry (physical u) z := by
  change mat (vary _ _ (Reduced.J
    (((e.expand 0).env u).uncurry z, u.j1.uncurry z) (w.j1.uncurry z))) = _
  rw [uncurry_j1, uncurry_j1, Reduced.J_phys
    (h.cd.differentiable (by decide) z) (weight_dif z) (env_weight ..) (h.good z),
    physical_eq]
  exact lie_j1 ((Reduced.phys_cd weight_cd.contDiffAt h.cd.contDiffAt).differentiableAt
    (by decide)) w.uncurry

theorem path_deriv (e : Setup) (z) :
    HasDerivAt (fun t => (path u w t).uncurry z)
      (((e.expand 0).J u w).uncurry z) 0 := by
  have hd : DifferentiableAt ℝ (fun t => (path u w t).uncurry z) 0 :=
    ((h.joint z).differentiableAt (by decide)).comp (f := fun t => (t,z)) 0
      (differentiableAt_id.prodMk (differentiableAt_const z))
  have hi : Function.Injective (vary (weight z) (u.uncurry z)) := fun _ _ he =>
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
        (Reduced.lift_det (h.good z))))
      (smul_right_injective _ (Real.exp_ne_zero _) he)
  rw [← hi (mat_injective ((h.variation hd.hasDerivAt).trans (h.J_variation e z).symm))]
  exact hd.hasDerivAt

end Test

end

end Path

/-!
## Derivative at the reference solution

Because the gauge vanishes here, the evaluation point moving and
the Jacobian changing make no contribution. Thus the derivative
of the residual involves precisely the derivative of the Scene
constraint map applied to the negative Lie derivative. This
identifies with the auxiliary X equation; subtract off the
principal part to identify the derivative of `force`.
-/

section Linearization

variable {P : ℝ} {u : U} {w : D} {e : Setup}

private lemma principal_smul (a) (t : ℝ) :
    principal a (t • w) = t • principal a w := by
  funext y x
  simp [principal, Ground.j2_smul, WJ.boxJet, Finset.smul_sum, smul_comm t]

private lemma normalized_X {a} (ha : Reduced.Good a) (x) :
    Reduced.psym a *ᵥ Reduced.normX a *ᵥ x = -x := by
  rw [Matrix.mulVec_mulVec, Reduced.psym, Reduced.normX, Reduced.invG,
    smul_mul_assoc, mul_smul_comm, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_ne),
    smul_smul, mul_neg, inv_mul_cancel₀ ha.den_pos.ne', Matrix.smul_mulVec,
    Matrix.one_mulVec, neg_one_smul]

variable [Taylor.API] [WardAPI]

namespace Test

variable (h : Test P u w) (hs : Shape 4 (e.expand 0))
  (hg : (e.expand 0).C u = 0)
include h hs hg

private lemma gauge_deriv (z) :
    HasDerivAt (fun t => ((e.expand 0).C (path u w t)).uncurry (move (slide w t) z))
      ((NX u ((e.expand 0).aux .x u w)).uncurry z) 0 := by
  obtain ⟨hf, hd⟩ := Taylor.API.gauge_path (hs.of_le (by decide)) h.joint
    (by rw [h.path_zero]; exact h.good) (h.path_deriv e) z
  have hk : (e.expand 0).Desk .e u z := ⟨hs, rfl, h.cd.contDiffAt, h.good z⟩
  rw [h.path_zero, ← WardAPI.aux_x hk
    ((h.cd_w.of_le (by decide)).contDiffAt)
    (by rw [hg, j1_zero]; rfl)] at hd
  have he := eval_slide_deriv
    (g := fun t => ((e.expand 0).C (path u w t)).uncurry) hf hd w
  simpa [h.path_zero, hg, show (0 : D).uncurry = 0 from rfl] using! he

private lemma residual_deriv (z) :
    HasDerivAt (fun t => residual e u (slide w t) z)
      (-((e.expand 0).aux .x u w).uncurry z) 0 := by
  have hA := slide_jac_deriv (w := w) z
  have hd := hA.matrix_mulVec
    ((hasDerivAt_const _ (Reduced.psym (u.uncurry z))).matrix_mulVec
      (hA.matrix_transpose.matrix_mulVec (h.gauge_deriv hs hg z)))
  have hz : ((e.expand 0).C (path u w 0)).uncurry (move (slide w 0) z) = 0 := by
    rw [h.path_zero, hg]; rfl
  simp only [hz, slide_jac_zero, Matrix.mulVec_zero, zero_add,
    Matrix.transpose_one, Matrix.one_mulVec] at hd
  rw [← normalized_X (h.good z)]
  exact hd

variable [Reduced.ReducedAPI]

lemma force_deriv {B : D →ₗ[ℝ] D}
    (hb : wave (coeff u) B w = (e.expand 0).aux .x u w) (z) :
    HasDerivAt (fun t : ℝ => (force e u (t • w)).uncurry z)
      ((B w).uncurry z) 0 := by
  have hr := h.residual_deriv hs hg z
  let p := (principal (coeff u) w).uncurry z
  let f := fun t => (force e u (slide w t)).uncurry z
  have hd : HasDerivAt f (-(B w).uncurry z) 0 := by
    rw [← hb] at hr
    change HasDerivAt _ (-(p + (B w).uncurry z)) 0 at hr
    have he := hr.add ((hasDerivAt_id' (0 : ℝ)).smul_const p)
    rw [one_smul, neg_add_rev, add_assoc, neg_add_cancel, add_zero] at he
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [h.compatible, h.path_cd] with t ht hp
    rw [Pi.add_apply, ht.decomposition (h.cd.of_le (by decide))
      ((h.slide_cd t).of_le (by decide)) hp, add_right_comm, slide, principal_smul]
    change f t = (-t • p + t • p) + f t
    rw [neg_smul, neg_add_cancel, zero_add]
  have hd' : HasDerivAt f (-(B w).uncurry z) (-(0 : ℝ)) := by rw [neg_zero]; exact hd
  simpa [f, slide, Function.comp_def] using!
    hd'.scomp 0 (hasDerivAt_id' (0 : ℝ)).neg

lemma slope {B : D →ₗ[ℝ] D}
    (hb : wave (coeff u) B w = (e.expand 0).aux .x u w) :
    Tendsto (fun t : ℝ => t⁻¹ • (force e u (t • w) - force e u ((0 : ℝ) • w)))
      (𝓝[>] 0) (𝓝 (B w)) := by
  refine tendsto_pi_nhds.mpr fun y => tendsto_pi_nhds.mpr fun x => ?_
  simpa only [zero_add, uncurry_tx] using!
    (h.force_deriv hs hg hb (tx y x)).tendsto_slope_zero_right

end Test

public theorem Station.slope [Reduced.ReducedAPI] [RegAPI] [ClipAPI]
    {m γ k j : ℕ} {r : ℝ} {B : D →ₗ[ℝ] D}
    (h : Station m γ P r e u) (hP : 0 < P) (n : Counts m k j)
    (hb : ∀ w : D, w.Class 2 univ → wave (coeff u) B w = (e.expand 0).aux .x u w)
    (w : D) (hw : w ∈ space P) (hm : (Tri k (j+2) univ).mem w) :
    Tendsto (fun t : ℝ => t⁻¹ • (force e u (t • w) - force e u ((0 : ℝ) • w)))
      (𝓝[>] 0) (𝓝 (B w)) ∧
    B w ∈ space P := by
  have hc := displacement_class n hm
  unfold Counts at n
  have ht : Test P u w := by
    refine ⟨hP, h.echo, hw.1, h.good, h.cd.of_le ?_, contDiff_iff_contDiffAt.mpr fun z => ?_⟩
    · exact_mod_cast (show 3 ≤ m by omega)
    · simpa using (hc (z 0) trivial (sp z)).of_le (m := 3) (by decide)
  have hs := ht.slope ((h.hall.studio.setup.shape 0).of_le
    (by exact_mod_cast (show 4 ≤ m by omega))) h.gauge (hb w (hc.of_le (by decide)))
  refine ⟨hs, (closed_space P).mem_of_tendsto hs ?_⟩
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_neg (x := (0:ℝ))).mono_left nhdsWithin_le_nhds
  filter_upwards [hn.eventually ht.compatible] with t hc
  rw [slide, neg_neg] at hc
  rw [zero_smul, force_zero h.good h.gauge, sub_zero]
  exact (space P).smul_mem _ (hc.force_mem ((space P).smul_mem _ hw)
    (h.wired (by omega)) h.echo (fun _ _ _ => rfl) h.gauge)

end Linearization

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
