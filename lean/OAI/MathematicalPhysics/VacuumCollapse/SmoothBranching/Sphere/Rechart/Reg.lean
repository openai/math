module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.RegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Haul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasTransfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Regularity under neck reparametrization

Xc1.1: proof of `Rechart.RegAPI`. See also `Rechart.API` (optical transfer).

* Pull conserved test stresses by the homogeneous Jacobian action with the
  cylinder normalization.
* Transport brightness. To avoid any issues with the trapped set, exploit
  uniqueness in a bounded class given launch data. The bounds persist since
  ratios of radii and the vertical momentum changes are scaling-invariant.
* Differentiate exact covariance to obtain infinitesimal covariance, even
  at nontrivial twists (use the renderer neighborhood **without** periodicity).
* Transfer the intrinsic range condition: pull the test stress backwards,
  solve in the original chart, then pull the solution forward.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart

set_option autoImplicit false
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cyl Render Matrix EAlg
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable (R : Rechart) {g : Fabric} {x : V 4}

local notation "T" => Ten ℝ

/-! ## Normalized contravariant densities -/

lemma fabric_eq (g : Tensor) :
    R.fabric g = fun x => pullMat (jacmat R.map x) *ᵥ g (R.map x) := by
  funext x
  rw [fabric_apply, pull, ten_pull_cov, met, ten_mat]

open Render.Haul

lemma chart : Haul.Chart R.map :=
  ⟨R.map_zero, fun h => R.map_ne_zero h, fun h => R.map_pos_smul h,
    fun h => R.cd_map h, fun h => R.det_map h, fun h => R.jac_map_pos_smul h⟩

/-! ## Transport and identification -/
section
open Render.Gas
variable {b : Launch} {U : Light} {p : V 3}

lemma cross_eq (hx : x ≠ 0) (M : Mat 4 4) (p : V 3) :
    cross M (jacmat R.map x) 1 p = R.momentum x p := by
  rw [cross, one_smul, ← R.momentum_sp hx, Bichar.wav, sp_tx]

def beam (U : Light) : Light :=
  fun x p => phys U (R.map x) (R.momentum x p)

lemma beam_homo (hx : x ≠ 0) (U : Light) : Homo (-4) (R.beam U x) := by
  intro c p hc hp
  rw [beam, beam, map_smul]
  exact promote_homo 2 U _ hc (R.momentum_ne hx hp)

lemma phys_demote_beam (hx : x ≠ 0) (U : Light) (p : V 3) :
    phys (demote 2 (R.beam U)) x p = R.beam U x p := by
  by_cases hp : p = 0
  · simp [beam, hp, phys]
  exact promote_demote (k := 2) hx (R.beam_homo hx U) hp

lemma beam_cd (hu : IsPhase 2 1 U) (hx : x ≠ 0) (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (R.beam U)) (x, p) := by
  have hy := R.map_ne_zero hx
  have cd := contDiffAt_promote (k := 2) hy (R.momentum_ne hx hp) (hu.contDiffAt hy)
  have hh := (((R.cd_map hx).comp (x,p) contDiffAt_fst).prodMk (R.cd_momentum hx p))
  exact cd.comp (x,p) (hh.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide))

lemma demote_beam_bounded (hu : (phaseGauge 2 1).mem U) :
    ∃ C : ℝ, ∀ x ∈ X, ∀ p, rad p = 1 → |demote 2 (R.beam U) x p| ≤ C := by
  let f := fun z : V 4 × V 3 => ratio R.map z.1 / rad (R.momentum z.1 z.2) ^ 4
  have hf : ContinuousOn f ({x | rad x = 1} ×ˢ {p | rad p = 1}) := by
    rintro ⟨x,p⟩ ⟨hx,hp⟩
    have hx' : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
    have hp' : p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
    exact (((R.chart.ratio_cd hx').continuousAt.comp continuous_fst.continuousAt).div
      ((continuous_rad.continuousAt.comp (R.cd_momentum hx' p).continuousAt).pow _)
      (pow_ne_zero _ (rad_eq_zero.not.mpr (R.momentum_ne hx' hp')))).continuousWithinAt
  obtain ⟨c,hc⟩ := ((isCompact_rad_eq 1).prod (isCompact_rad_eq 1)).exists_bound_of_continuousOn hf
  obtain ⟨r,hr⟩ := hu
  refine ⟨c * r, fun x hx p hp => ?_⟩
  have hb := hc (dir x, p) ⟨rad_dir hx, hp⟩
  have ha := inv_pos.mpr (rad_pos_iff.mpr hx)
  change ‖ratio R.map (dir x) / rad (R.momentum (dir x) p) ^ 4‖ ≤ c at hb
  rw [dir, R.chart.ratio_css ha, R.momentum_pos_smul ha, Real.norm_eq_abs] at hb
  have he : demote 2 (R.beam U) x p =
      ratio R.map x / rad (R.momentum x p) ^ 4 * U (R.map x) (dir (R.momentum x p)) := by
    rw [demote, dir_eq hp, hp, chi_one, one_pow, one_mul, beam, phys, ratio]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he, abs_mul]
  exact mul_le_mul hb (PhaseBall.abs_le hr) (abs_nonneg _) ((abs_nonneg _).trans hb)

lemma demote_beam_trace (hu : Sol g b U) {y : V 3} (hx : tx 0 y ≠ 0) :
    demote 2 (R.beam U) (tx 0 y) = b y := by
  have h := R.germ_map_left hx (by rw [lat, tx_zero, zero_div]; exact cut_pos _)
  rw [← hu.trace, ← demote_promote (k := 2) hx (by decide) (hu.phase.profile _)]
  funext p
  rw [demote, demote, beam, R.momentum_id h, h.self_of_nhds, id_eq, promote_two]

lemma phys_diff {U : Light} (hu : IsPhase 2 1 U) (hx : x ≠ 0) (hp : p ≠ 0) :
    DifferentiableAt ℝ (Function.uncurry (phys U)) (x, p) :=
  (contDiffAt_promote (k := 2) hx hp (hu.contDiffAt hx)).differentiableAt one_ne_zero

lemma demote_beam_diff (hu : IsPhase 2 1 U) (hx : x ≠ 0) (p : V 3) :
    DifferentiableAt ℝ (Function.uncurry (demote 2 (R.beam U))) (x, p) :=
  (contDiffAt_demote hx (show (1 : ℕ∞ω) ≤ ∞ by decide) (by decide) <|
    fun hp => R.beam_cd hu hx (dir_eq_zero.not.mpr hp)).differentiableAt one_ne_zero

lemma demote_beam_forced (hg : Good g) (hc : IsCd 2 g)
    (hu : Sol g b U) (hx : x ≠ 0) (hp : p ≠ 0) :
    transport (met (R.fabric g)) (demote 2 (R.beam U)) x p = 0 := by
  have hy := R.map_ne_zero hx
  have ht : TransferAt (met g) R.map 1 (met (R.fabric g)) (fun _ => 1) x := {
    smooth := (R.cd_map hx).of_le (by decide)
    factor := differentiableAt_const _
    metric := contDiffAt_met ((hc.contDiffAt hy).of_le (by decide))
    metric_chart := contDiffAt_met (((R.isCd hc).contDiffAt hx).of_le (by decide))
    sliced := (eventually_ne_nhds hy).mono hg
    change := (eventually_ne_nhds hx).mono (fun _ => R.transfer hg)
  }
  have h := (transport_zero_iff (ht.metric.differentiableAt one_ne_zero) ht.sliced hy
    (.of_forall hu.phase.profile)
    (fun _ _ => (hu.phase.contDiffAt hy).differentiableAt one_ne_zero)).mp
    (fun q => hu.forced _ q hy)
  refine (transport_zero_iff (ht.metric_chart.differentiableAt one_ne_zero)
    ((eventually_ne_nhds hx).mono (R.good hg)) hx (.of_forall (demote_profile 2 _))
    (fun _ _ => R.demote_beam_diff hu.phase hx _)).mpr ?_ p hp
  refine (ht.iff_zero (fun _ => phys_diff hu.phase hy) ?_).mpr h
  filter_upwards [eventually_ne_nhds hx] with z hz q _
  rw [R.phys_demote_beam hz, carry, R.cross_eq hz, beam]

lemma sound_cd (hg : Sound 8 g) : IsCd 2 g :=
  let ⟨_, h⟩ := hg.cd
  h.1.of_le (by decide)

lemma phys_light (hg : Sound 8 g) (hr : Sound 8 (R.fabric g))
    (hb : (phaseGauge 2 1).mem b) (hx : x ≠ 0) (p : V 3) :
    phys (Gas.light (R.fabric g) b) x p =
      phys (Gas.light g b) (R.map x) (cross (met (R.fabric g) x) (jacmat R.map x) 1 p) := by
  have hu := hg.sol hb
  have hs : SolOn (R.fabric g) X b 0 (demote 2 (R.beam (Gas.light g b))) := {
    diff z hz q _ := R.demote_beam_diff hu.phase hz q
    bounded := R.demote_beam_bounded hu.reg
    trace _ _ hy _ := congrFun (R.demote_beam_trace hu hy) _
    forced _ _ hz hq := R.demote_beam_forced hg.base.good (sound_cd hg) hu hz
      (rad_pos_iff.mp (hq.symm ▸ zero_lt_one))
  }
  rw [hr.unique_global hb hs (by funext p; simp [demote]) (demote_profile 2 _),
    R.phys_demote_beam hx, R.cross_eq hx]
  rfl

lemma stressTen_beam (hg : Good g) {V : Light} (hx : x ≠ 0)
    (hu : IsPhase 2 1 U) (hv : IsPhase 2 1 V)
    (he : ∀ p, phys V x p =
      phys U (R.map x) (cross (met (R.fabric g) x) (jacmat R.map x) 1 p)) :
    stressTen (R.fabric g x) (V x) = ply R.map x (stressTen (g (R.map x)) (U (R.map x))) := by
  have hy := R.map_ne_zero hx
  have hc (p : SmoothBranching.V 3) (hp : p ≠ 0) : ContinuousAt (phys U (R.map x)) p :=
    (phys_diff hu hy hp).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have ht := (R.transfer hg hx).tensor_cross hc (promote_homo 2 _ _)
  rw [← funext he, inv_one, one_smul] at ht
  apply dualMat_injective
  rw [ply_apply, map_smul, dualMat_weigh, dualMat_stressTen, dualMat_stressTen]
  unfold met at *
  rw [stress_eq (show Sliced (mat _) from R.good hg x hx) hx (hv.profile x),
    stress_eq (show Sliced (mat _) from hg _ hy) hy (hu.profile _), ← ht,
    R.fabric_eq, det_mat_pullMat, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    ← pull_mul, mul_inv_mat_pullMat (R.det_map hx), pull_mul]
  simp only [pull, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  unfold ratio
  field_simp [rad_eq_zero.not.mpr hy]

lemma stress_beam (hg : Sound 8 g) (hr : Sound 8 (R.fabric g))
    (hb : (phaseGauge 2 1).mem b) (hx : x ≠ 0) :
    stressField (R.fabric g) b x = ply R.map x (stressField g b (R.map x)) := by
  rw [stressField_apply _ _ hx, stressField_apply _ _ (R.map_ne_zero hx)]
  exact R.stressTen_beam hg.base.good hx (hg.sol hb).phase (hr.sol hb).phase
    (R.phys_light hg hr hb hx)

end

/-! ## Nonlinear covariance and differentiation -/

variable {a w : Seed}

structure Clear (a : Seed) : Prop where
  sound : Gas.Sound 8 a.1
  launch : (Gas.phaseGauge 1 8).mem a.2

lemma Clear.perturb (ha : Clear a) (hw : (Gas.srcG 1 8).mem w) :
    ∀ᶠ t : ℝ in 𝓝 0, Clear (a + t • w) := by
  obtain ⟨hg, ⟨r, hr⟩⟩ := Gas.srcG_mem.mp hw
  obtain ⟨_, hs⟩ := ha.launch
  refine (ha.sound.eventually_add_smul hg).mono fun t ht => ⟨ht, ?_⟩
  exact ⟨_, Gas.phaseGauge_valid.add hs (Gas.phaseGauge_valid.smul t hr)⟩

lemma Clear.stress_deriv (ha : Clear a) (hw : (Gas.srcG 1 8).mem w) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => stressOp (a + t • w) x) (stressLin a w x) 0 := by
  obtain ⟨_, h⟩ := (Gas.srcG_mem.mp hw).1
  have hd := rj2_linear.deriv_line (x := x) (z := 0) (sound_cd ha.sound) (h.1.of_le (by decide))
  have hz : a.1 + (0 : ℝ) • w.1 = a.1 := by simp
  have dg := grav_deriv hx (g := fun t => a.1 + t • w.1)
    (by simpa only [hz] using det_ne_of_good ha.sound.base.good hx) hd
  rw [hz] at dg
  unfold stressOp stressLin
  exact dg.sub (ha.sound.deriv_stressSeed ha.launch hw x)

section
variable [CovarianceAPI]

lemma stressOp_seed (ha : Clear a) (hb : Clear (R.seed a)) (hx : x ≠ 0) :
    stressOp (R.seed a) x = ply R.map x (stressOp a (R.map x)) := by
  rw [stressOp, stressOp, Pi.sub_apply, Pi.sub_apply, map_sub]
  refine congrArg₂ _ ?_ (R.stress_beam ha.sound hb.sound (phase_sq ha.launch) hx)
  change grav (R.fabric a.1) _ = _
  rw [R.chart.haul_grav (R.fabric_eq _) ha.sound.base.good (sound_cd ha.sound), haul_apply]

lemma stressLin_seed (ha : Clear a) (hb : Clear (R.seed a))
    (hw : (Gas.srcG 1 8).mem w) (hv : (Gas.srcG 1 8).mem (R.seed w)) (hx : x ≠ 0) :
    stressLin (R.seed a) (R.seed w) x = ply R.map x (stressLin a w (R.map x)) := by
  apply (hb.stress_deriv hv hx).unique
  refine ((ply R.map x).hasFDerivAt.comp_hasDerivAt _
    (ha.stress_deriv hw (R.map_ne_zero hx))).congr_of_eventuallyEq ?_
  filter_upwards [ha.perturb hw, hb.perturb hv] with t h h'
  rw [← seed_smul, ← seed_add] at h' ⊢
  exact R.stressOp_seed h h' hx

end

/-! ## Regularity -/
variable {k p : ℕ} {α : ℝ} {c : Mode}

lemma cd_seed (ha : (seedC c k).mem a) : IsCd k (R.seed a).1 :=
  let ⟨_, h⟩ := ha
  R.isCd h.1.1 (WithTop.coe_le_coe.mpr le_top)

lemma mem_seed (ha : (seedC c k).mem a) (hg : (cdGauge k).mem (R.seed a).1) :
    (seedC c k).mem (R.seed a) :=
  let ⟨_, h⟩ := ha
  let ⟨_, h'⟩ := hg
  ⟨_, (cdGauge_valid _).mono h' (le_max_left ..), launchC_valid.mono h.2 (le_max_right ..)⟩

lemma src_mem (ha : (seedC c k).mem a) (hk : 8 ≤ k) : (Gas.srcG 1 8).mem a :=
  let ⟨_, h⟩ := (seedC_drop hk).mem ha
  ⟨_, h.1, h.2.2⟩

lemma loopTwist_seed {u : Fin 2 → Seed} {z : Circle} (ht : LoopTwist p z u) :
    LoopTwist p z (fun i => R.seed (u i)) :=
  ht.map { toFun := R.seed, map_add' := R.seed_add, map_smul' := R.seed_smul }
    (fun _ => R.seed_scroll ..)

lemma den : 8 ≤ densityLevel := by rw [densityLevel_eq]; omega

lemma symm_fabric_fabric (hg : g 0 = 0) : R.symm.fabric (R.fabric g) = g := by
  funext x
  by_cases hx : x = 0
  · rw [hx, R.symm.fabric_at_zero (R.fabric_at_zero hg), hg]
  simpa only [symm_symm] using R.symm.fabric_fabric g hx

lemma intrinsic [CovarianceAPI] (hy : GasReg α p a)
    (ha : Clear a) (hb : Clear (R.seed a)) (hα : cut 0.205 ≤ α) :
    IntrinsicSeed (gasMode α) p (R.seed a) := by
  intro z T' ht hc he
  -- Transport test stress backwards
  have hc' (i) := R.symm.chart.haul_cd (hc i)
  have he' (i) : divert a.1 (haul R.symm.map (T' i)) = 0 := by
    rw [← R.symm_fabric_fabric hy.cd.at_zero]
    exact R.symm.chart.haul_conserved (R.symm.fabric_eq _) hb.sound.base.good
      ((sound_cd hb.sound).of_le (by decide))
      ((hc i).of_le (by exact_mod_cast show 1 ≤ densityLevel + 20 by omega)) (he i)
  -- Solve and pull back
  obtain ⟨u, hu, hm, heq⟩ := hy.intrinsic z _ (R.symm.chart.haul_twist ht) hc' he'
  have hu' := R.loopTwist_seed hu
  have hm' (i) : (seedC (gasMode α) densityLevel).mem (R.seed (u i)) :=
    R.mem_seed (hm i) <| Twists.cd_mem hu'.fst hy.hp (fun j => R.cd_seed (hm j)) i
  refine ⟨_, hu', hm', fun i x hx => ?_⟩
  have eq := sub_eq_zero.mp (heq i _ (R.map_region hα hx))
  rw [Pi.sub_apply, R.stressLin_seed ha hb (src_mem (hm i) den) (src_mem (hm' i) den) hx.1,
    eq, R.chart.ply_haul hx.1 (R.symm_map_map _) (R.jac_symm_map hx.1), sub_self]

lemma clear [Gas.CoreAPI] (hp : 0 < p) (hl : Loops p a) (hm : (seedC c coreLevel).mem a)
    (hg : Damping.Gentle (gasBudget coreLevel) a.1) : Clear a := by
  obtain ⟨⟨_, hc⟩, h⟩ := Gas.srcG_mem.mp (src_mem hm eight_le_core)
  exact ⟨Gas.sound_of_echo le_rfl hp hl.fst.echo (by exact_mod_cast hc.1)
    (hg.of_le (eight_le_core.trans (le_gasBudget _))), h⟩

public theorem makeRegAPI [Gas.CoreAPI] [CovarianceAPI] [Damping.TransferAPI] :
    RegAPI where
  light_echo R _ _ _ hn he hc hg hb hm _ hx q := by
    have gr := R.gentle hg (hc.of_le (by decide)) hb
    exact R.phys_light (Gas.sound_of_echo le_rfl hn he hc hg)
      (Gas.sound_of_echo le_rfl hn (R.echo he) (R.isCd hc) gr) hm hx q
  gasReg R _ _ _ hy hb hα := by
    have hl := R.seed_loops hy.loops
    have hm := R.mem_seed hy.mem (hl.fst.echo.cd_mem hy.hp (R.cd_seed hy.mem))
    have ha := clear hy.hp hy.loops hy.mem (hy.gentle rfl)
    have hg := R.gentle (hy.gentle rfl) (sound_cd ha.sound) hb
    have hr := clear hy.hp hl hm hg
    refine ⟨hy.hα, hy.hp, hl, hm, hg.damped.of_le (le_gasBudget _), fun _ => hg, ?_,
      Or.imp_left (R.witness hα) hy.witness, R.intrinsic hy ha hr hα⟩
    intro x hx
    rw [R.stressOp_seed ha hr hx.1, hy.exactSeed _ (R.map_region hα hx), _root_.map_zero]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Rechart.makeRegAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart
