module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SkyBasics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ScaleMeter.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ADMFlux
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Mark.Estimates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Reading ADM from the expansion near spatial infinity

This supplies `ScaleMeter.API` to the assembly. We use
to-first-order isotropic coordinates for a reference mass,
read the Cartesian chart metric in rescaled units, extract
its leading term, and apply linearized data and ADM flux
operators directly to this term. The resulting functional
inherits calibration and smooth dependence from the
corresponding properties of the given expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ScaleMeter

set_option autoImplicit false

noncomputable section
section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Kerr Pulse.ADM _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

section Coords

/-- Radius in units L. -/
def rho (L : ℝ) (z : V 4) := rad (sp z) / L

/-- From Cartesian coordinates to the compactified advanced cylinder.
On the unit annulus after rescaling, the same map suffices up to a
translation (represented here by the extra parameter `s`). -/
def lift (m L s : ℝ) (z : V 4) : V 4 :=
  polar (z 0 / L + bend m (rho L z) + s) (rho L z + m)⁻¹ (dir (sp z))

def ok (m L : ℝ) (z : V 4) : Prop :=
  0 < rho L z ∧ 1/2 < rho L z + m

variable {m L : ℝ} {z : V 4}

lemma liftEmb (m L : ℝ) : lift m L 0 ∘ tx 0 = emb m L := by
  funext y
  rw [Function.comp_apply, lift, rho, sp_tx, tx_zero, zero_div, zero_add, add_zero]; rfl

lemma continuous_rho (L : ℝ) : Continuous (rho L) :=
  (continuous_rad.comp continuous_sp).div_const _

lemma ok.ev (hz : ok m L z) : ∀ᶠ w in 𝓝 z, ok m L w :=
  ((continuous_rho L).continuousAt.eventually (lt_mem_nhds hz.1)).and
    (((continuous_rho L).add continuous_const).continuousAt.eventually (lt_mem_nhds hz.2))

lemma rho_nonzero (hz : 0 < rho L z) : sp z ≠ 0 := by
  intro he
  rw [rho, he, rad_zero, zero_div] at hz
  exact lt_irrefl _ hz

lemma ok.pos (hz : ok m L z) : 0 < rho L z + m :=
  lt_trans (by norm_num) hz.2

lemma ok.lt (hz : ok m L z) : (rho L z + m)⁻¹ < 2 := by
  rw [inv_lt_comm₀ hz.pos (by norm_num), ← one_div]
  exact hz.2

lemma ok.x (hz : ok m L z) (s : ℝ) : Kerr.x (lift m L s z) = (rho L z + m)⁻¹ :=
  x_polar _ hz.lt (rad_dir (rho_nonzero hz.1))

lemma ok.ang (hz : ok m L z) (s : ℝ) : Kerr.ang (lift m L s z) = dir (sp z) :=
  ang_polar _ hz.lt (rad_dir (rho_nonzero hz.1))

lemma lift_time (m L s : ℝ) (z : V 4) : lift m L s z 0 = z 0 / L + bend m (rho L z) + s :=
  rfl

lemma ok.radius (hz : ok m L z) : ScaleMeter.radius m (lift m L 0 z) = rho L z := by
  rw [ScaleMeter.radius, hz.x, inv_inv, add_sub_cancel_right]

lemma ok.rise (hz : ok m L z) : ScaleMeter.rise m (lift m L 0 z) = z 0 / L := by
  rw [ScaleMeter.rise, hz.radius, lift_time, add_zero, add_sub_cancel_right]

lemma ok.space (hz : ok m L z) (hL : 0 < L) : ScaleMeter.space m L (lift m L 0 z) = sp z := by
  rw [ScaleMeter.space, hz.radius, hz.ang, rho, mul_div_cancel₀ _ hL.ne', rad_smul_dir]

lemma cd_rho (hz : 0 < rho L z) : ContDiffAt ℝ ∞ (rho L) z :=
  ((contDiffAt_rad (rho_nonzero hz)).comp z contDiff_sp.contDiffAt).div_const _

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {a b : E → ℝ} {w : E → V 4}

lemma cd_bend (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hp : 0 < b p) :
    ContDiffAt ℝ ∞ (fun p => bend (a p) (b p)) p :=
  hb.add ((contDiffAt_const.mul ha).mul (hb.log hp.ne'))

lemma cd_lift (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hw : ContDiffAt ℝ ∞ w p) (hz : ok (a p) L (w p)) :
    ContDiffAt ℝ ∞ (fun p => lift (a p) L (b p) (w p)) p := by
  have hr := (cd_rho hz.1).comp p hw
  have ht := (contDiff_apply ℝ ℝ 0).contDiffAt.comp p hw
  exact contDiffAt_polar (((ht.div_const _).add (cd_bend ha hr hz.1)).add hb)
    ((hr.add ha).inv hz.pos.ne')
    ((contDiffAt_dir (rho_nonzero hz.1)).comp (w p) contDiff_sp.contDiffAt |>.comp p hw)
end

lemma ok.cd (hz : ok m L z) (s : ℝ) : ContDiffAt ℝ ∞ (lift m L s) z :=
  cd_lift contDiffAt_const contDiffAt_const contDiffAt_id hz

/-! ## Coordinates near the asymptotic end -/

lemma tail {I : Type*} {l : Filter I} {f : I → V 3}
    (h : Tendsto (fun i => rad (f i)) l atTop) : Tendsto f l (cocompact _) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := mem_cocompact.mp hs
  obtain ⟨M, hM⟩ := ht.bddAbove_image continuous_rad.continuousOn
  exact (h.eventually (eventually_gt_atTop M)).mono fun i hi =>
    hts (fun he => hi.not_ge (hM ⟨_, he, rfl⟩))

lemma rad_top : Tendsto rad (cocompact (V 3)) atTop :=
  tendsto_atTop_mono norm_le_rad tendsto_norm_cocompact_atTop

lemma rho_top (hL : 0 < L) : Tendsto (fun y => rho L (tx 0 y)) (cocompact _) atTop := by
  simp only [rho, sp_tx]
  exact rad_top.atTop_div_const hL

lemma ok_tx (m : ℝ) (hL : 0 < L) : ∀ᶠ y in cocompact _, ok m L (tx 0 y) :=
  ((rho_top hL).eventually (eventually_gt_atTop 0)).and
    ((tendsto_atTop_add_const_right _ m (rho_top hL)).eventually (eventually_gt_atTop _))

lemma bend_limit (m : ℝ) :
    Tendsto (fun r => bend m r * (r+m)⁻¹) atTop (𝓝 1) := by
  have hn : Tendsto (fun r => 1 + 2*m*(Real.log r / r)) atTop (𝓝 (1 + 2*m*0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
  have hd : Tendsto (fun r => 1 + m / r) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_id.const_div_atTop m)
  rw [mul_zero, add_zero] at hn
  rw [add_zero] at hd
  have ht := hn.div hd one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Pi.div_apply, ← mul_div_assoc, one_add_div hr.ne', one_add_div hr.ne',
    div_div_div_cancel_right₀ hr.ne', bend, div_eq_mul_inv]

abbrev endFilter := comap x (𝓝[>] 0)

lemma radius_top (m : ℝ) : Tendsto (radius m) endFilter atTop :=
  tendsto_atTop_add_const_right _ (-m)
    (show Tendsto x endFilter (𝓝[>] 0) from tendsto_comap).inv_tendsto_nhdsGT_zero

lemma deep : ∀ᶠ z in endFilter, x z ∈ Ioo 0 2 :=
  (show Tendsto x endFilter (𝓝[>] 0) from tendsto_comap).eventually
    (Ioo_mem_nhdsGT (by norm_num))

lemma coords (m : ℝ) (hL : 0 < L) : ChartFacts m L where
  limit := by
    have ht := tendsto_atTop_add_const_right _ m (rho_top hL)
    rw [← liftEmb]
    exact (tendsto_inv_atTop_nhdsGT_zero.comp ht).congr'
      ((ok_tx m hL).mono fun y hy => (hy.x 0).symm)
  product := by
    apply ((bend_limit m).comp (rho_top hL)).congr'
    filter_upwards [ok_tx m hL] with y hy
    rw [← liftEmb, Function.comp_apply, Function.comp_apply, hy.x,
      lift_time, add_zero, tx_zero, zero_div, zero_add]
  left := by
    rw [← liftEmb]
    filter_upwards [ok_tx m hL] with y hy
    refine ⟨(hy.cd 0).comp y (contDiffAt_const.tx contDiffAt_id), ?_⟩
    rw [Function.comp_apply, hy.rise, tx_zero, zero_div, hy.space hL, sp_tx]
    exact ⟨rfl, rfl⟩
  right := by
    filter_upwards [deep, (radius_top m).eventually (eventually_gt_atTop 0)] with z hz hr
    have hd : ContDiffAt ℝ ∞ (radius m) z :=
      ((contDiffAt_x hz.2).inv hz.1.ne').sub contDiffAt_const
    refine ⟨(contDiff_apply ℝ ℝ 0).contDiffAt.sub (cd_bend contDiffAt_const hd hr),
      (contDiffAt_const.mul hd).smul (contDiffAt_ang hz.2), ?_⟩
    intro he
    have hp := mul_pos hL hr
    rw [space, emb, rad_smul, abs_of_pos hp, rad_ang hz.2, mul_one,
      mul_div_cancel_left₀ _ hL.ne', ← sub_eq_zero.mp he, dir_smul hp,
      dir_eq (rad_ang hz.2), radius, sub_add_cancel, inv_inv, polar_repr]
  proper := by
    apply tail
    apply ((radius_top m).const_mul_atTop hL).congr'
    filter_upwards [deep, (radius_top m).eventually (eventually_gt_atTop 0)] with z hz hr
    rw [space, rad_smul, abs_of_pos (mul_pos hL hr), rad_ang hz.2, mul_one]

lemma deriv_bend (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (bend m) (1 + 2*m / r) r := by
  rw [div_eq_mul_inv]
  exact (hasDerivAt_id' r).add ((Real.hasDerivAt_log hr.ne').const_mul _)

lemma inward (m : ℝ) (hL : 0 < L) :
    ∀ᶠ y in cocompact _,
      let z := emb m L y
      DifferentiableAt ℝ (rise m) z ∧ 0 < fderiv ℝ (rise m) z (tx 0 (-ang z)) := by
  have hz : Tendsto (emb m L) (cocompact _) endFilter :=
    tendsto_comap_iff.mpr (coords m hL).limit
  suffices ∀ᶠ z in endFilter,
      DifferentiableAt ℝ (rise m) z ∧ 0 < fderiv ℝ (rise m) z (tx 0 (-ang z)) from hz.eventually this
  have ht : Tendsto (fun z => 1 + 2*m / radius m z) endFilter (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ((radius_top m).const_div_atTop _)
  filter_upwards [deep, (radius_top m).eventually (eventually_gt_atTop 0),
    ht.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0))] with z hz hr h
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd : HasFDerivAt (radius m) (-(x z ^ 2)⁻¹ • fderiv ℝ x z) z :=
    ((hasDerivAt_inv hz.1.ne').comp_hasFDerivAt z (differentiableAt_x hz.2).hasFDerivAt).sub_const m
  have hd' : HasFDerivAt (rise m) (π - (1 + 2*m / radius m z) •
      (-(x z ^ 2)⁻¹ • fderiv ℝ x z)) z :=
    π.hasFDerivAt.sub ((deriv_bend m hr).comp_hasFDerivAt z hd)
  refine ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.fderiv, sub_apply, show π (tx 0 (-ang z)) = 0 from rfl,
    smul_apply, smul_apply, fderiv_x hz.2, sp_tx,
    dotProduct_neg, neg_neg, ang_dot hz.2, smul_eq_mul, smul_eq_mul, mul_one, zero_sub,
    mul_neg, neg_neg]
  exact mul_pos h (inv_pos.mpr (pow_pos hz.1 _))

/-! ## Schwarzschild calibration

The compactified Schwarzschild metric is affine in the mass.
In the asymptotic isotropic chart it has a simple linear part,
with smooth quadratic remainder on the unit annulus.
-/

abbrev Tensor := V 4 → Mat 4 4

def ppMass : Tensor :=
  fun z => (2 * x z ^ 3) • Matrix.single 0 0 1

def isoMass : Tensor :=
  fun z => (2 / rho 1 z) • 1

def dress (g : Tensor) : Tensor :=
  fun z => (x z ^ 2)⁻¹ • g z

def change (m s : ℝ) (g : Tensor) : Tensor :=
  Coord.pullback (lift m 1 s) (dress g)

lemma bil_ppMass (z u v : V 4) : bil (ppMass z) u v = (2 * x z ^ 3) * (u 0 * v 0) := by
  rw [ppMass, smul_bil, bil, Matrix.single_mulVec, one_mul,
    show Function.update (0 : V 4) 0 (v 0) = (Pi.single 0 (v 0) : V 4) from rfl, dotProduct_single]

lemma cd_ppMass (hz : x z < 2) : ContDiffAt ℝ ∞ ppMass z :=
  (contDiffAt_const.mul ((contDiffAt_x hz).pow 3)).smul contDiffAt_const

lemma cd_isoMass (hz : 0 < rho 1 z) : ContDiffAt ℝ ∞ isoMass z :=
  (contDiffAt_const.div (cd_rho hz) hz.ne').smul contDiffAt_const

def run (z u : V 4) : ℝ := dir (sp z) ⬝ᵥ sp u

lemma slots (hz : ok m 1 z) (s : ℝ) (u : V 4) :
    let w := lift m 1 s z
    let v := fderiv ℝ (lift m 1 s) z u
    v 0 = u 0 + (1 + 2*m / rho 1 z) * run z u ∧
      fderiv ℝ x w v = -((rho 1 z + m)^2)⁻¹ * run z u ∧
      fderiv ℝ ang w v = fderiv ℝ dir (sp z) (sp u) := by
  have h := ((hz.cd s).differentiableAt (by simp)).hasFDerivAt
  have hz0 := rho_nonzero hz.1
  have hw : x (lift m 1 s z) < 2 := by rw [hz.x]; exact hz.lt
  have hr : HasFDerivAt (rho 1) ((fderiv ℝ rad (sp z)).comp (spCLM 3)) z := by
    rw [show rho 1 = rad ∘ sp by funext; rw [rho, div_one]; rfl]
    exact (differentiableAt_rad hz0).hasFDerivAt.comp z (spCLM 3).hasFDerivAt
  have e : ((fderiv ℝ rad (sp z)).comp (spCLM 3)) u = run z u := fderiv_rad hz0 _
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have ht := (π.hasFDerivAt.comp z h).unique
    (((π.hasFDerivAt.add ((deriv_bend m hz.1).comp_hasFDerivAt z hr)).add_const s
    ).congr_of_eventuallyEq (.of_forall fun a => by
      show lift m 1 s a 0 = _
      rw [lift_time, div_one]
      rfl))
  have hx := ((differentiableAt_x hw).hasFDerivAt.comp z h).unique
    (((hasDerivAt_inv hz.pos.ne').comp_hasFDerivAt z (hr.add_const m)).congr_of_eventuallyEq
      (hz.ev.mono fun _ h => h.x s))
  have ha := ((differentiableAt_ang hw).hasFDerivAt.comp z h).unique
    (((differentiableAt_dir hz0).hasFDerivAt.comp z (spCLM 3).hasFDerivAt).congr_of_eventuallyEq
      (hz.ev.mono fun _ h => h.ang s))
  rw [← e]
  exact ⟨DFunLike.congr_fun ht u, DFunLike.congr_fun hx u, DFunLike.congr_fun ha u⟩

lemma ang_square (hz : 0 < rho 1 z) (u v : V 4) :
    fderiv ℝ dir (sp z) (sp u) ⬝ᵥ fderiv ℝ dir (sp z) (sp v) =
      ((rho 1 z)^2)⁻¹ * (sp u ⬝ᵥ sp v - run z u * run z v) := by
  have h := rho_nonzero hz
  rw [fderiv_dir h, fderiv_dir h, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    smul_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (sp u) (dir _), rad_eq_one.mp (rad_dir h), rho, div_one, run, run]
  simp only [smul_eq_mul]
  ring

/-- Quadratic error in the transformed metric (coefficient after dividing by mass squared). -/
def errForm (m : ℝ) (z u v : V 4) : ℝ :=
  let r := rho 1 z
  (r^2)⁻¹ * (sp u ⬝ᵥ sp v - run z u * run z v +
    2 / (r + m) * (r * (-(u 0 * v 0) + u 0 * run z v + run z u * v 0) +
      (r + 2*m) * run z u * run z v))

def err (m : ℝ) (z : V 4) : Mat 4 4 :=
  Matrix.of fun i j => errForm m z (Pi.single i 1) (Pi.single j 1)

lemma sch_eq (hz : ok m 1 z) (s : ℝ) (u v : V 4) :
    bil (change m s (sky (-1) + m • ppMass) z) u v =
    bil (eta 4 + m • isoMass z) u v + m^2 * errForm m z u v := by
  obtain ⟨tu, xu, au⟩ := slots hz s u
  obtain ⟨tv, xv, av⟩ := slots hz s v
  have e : u ⬝ᵥ v = u 0 * v 0 + sp u ⬝ᵥ sp v := by
    rw [dotProduct, Fin.sum_univ_succ]
    rfl
  rw [change, Coord.bil_pullback, jacmat_mulVec, jacmat_mulVec, dress,
    Pi.add_apply, Pi.smul_apply, smul_bil, add_bil, bil_sky, smul_bil,
    bil_ppMass, tu, tv, xu, xv, au, av, ang_square hz.1, hz.x, isoMass,
    add_bil, bil_eta, smul_bil, smul_bil, bil_one, e, errForm]
  have hr := hz.1
  have hp := hz.pos
  field_simp
  ring

lemma change_sch (hz : ok m 1 z) (s : ℝ) :
    change m s (sky (-1) + m • ppMass) z =
      eta 4 + m • isoMass z + m^2 • err m z := by
  ext i j
  rw [← bil_single (change m s _ z) i j, sch_eq hz, bil_single]
  rfl

lemma cd_errForm (hz : ok m 1 z) (u v : V 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V 4 => errForm p.1 p.2 u v) (m,z) := by
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ × V 4 => rho 1 p.2) (m,z) :=
    (cd_rho hz.1).comp (m,z) contDiffAt_snd
  have hd := (contDiffAt_dir (k := ∞) (rho_nonzero hz.1)).comp z contDiff_sp.contDiffAt
  have hw (w : V 4) : ContDiffAt ℝ ∞ (fun p : ℝ × V 4 => run p.2 w) (m,z) :=
    (hd.comp (m,z) contDiffAt_snd).dotProduct contDiffAt_const
  exact ((hr.pow 2).inv (pow_ne_zero _ hz.1.ne')).mul
    ((contDiffAt_const.sub ((hw u).mul (hw v))).add
      ((contDiffAt_const.div (hr.add contDiffAt_fst) hz.pos.ne').mul
        ((hr.mul ((contDiffAt_const.add (contDiffAt_const.mul (hw v))).add
          ((hw u).mul contDiffAt_const))).add
          (((hr.add (contDiffAt_const.mul contDiffAt_fst)).mul (hw u)).mul (hw v)))))

lemma cd_err (hz : ok m 1 z) :
    ContDiffAt ℝ ∞ (Function.uncurry err) (m,z) :=
  contDiffAt_matrix.mpr fun _ _ => cd_errForm hz _ _

/-! ## Covariance under zoom -/

variable {r : ℝ}

/-- The logarithmic translation in the scoped chart. -/
def shift (m r : ℝ) : ℝ := 2 * m * (Real.log r / r)

lemma zoom_lift (hL : 0 < L) (hr : 0 < r) (hz : ok (m / r) 1 z) :
    zoom r (lift (m / r) 1 (shift m r) z) = lift m L 0 ((L*r) • z) := by
  have e : rho L ((L*r) • z) = r * rho 1 z := by
    rw [rho, sp_smul, rad_smul, abs_of_pos (mul_pos hL hr), rho, div_one,
      mul_assoc, mul_div_cancel_left₀ _ hL.ne']
  rw [zoom, lift_time, hz.x, hz.ang, lift, sp_smul, dir_smul (mul_pos hL hr), e]
  congr 1
  · rw [div_one, shift, bend, bend, Real.log_mul hr.ne' hz.1.ne', Pi.smul_apply,
      smul_eq_mul, add_zero, mul_assoc L, mul_div_cancel_left₀ _ hL.ne']
    field_simp
    ring
  · rw [← mul_inv, mul_add, mul_div_cancel₀ _ hr.ne']

/-- Cartesian chart metric. -/
def cart (m L : ℝ) (h : Lor (flat 4)) : Tensor :=
  Coord.pullback (lift m L 0) (physical L h).mat

lemma zoom_cart (hL : 0 < L) (hr1 : 1 ≤ r) (hz : ok (m / r) 1 z) (h : Lor (flat 4)) :
    cart m L h ((L*r) • z) =
      change (m / r) (shift m r) (Coord.pullback (zoom r) h.mat) z := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let f := lift (m / r) 1 (shift m r)
  let y := (L*r) • z
  have eq : zoom r ∘ f =ᶠ[𝓝 z] (fun z => lift m L 0 ((L*r) • z)) :=
    hz.ev.mono fun _ => zoom_lift hL hr
  have hx : x (f z) < 2 := (hz.x _).trans_lt hz.lt
  have hj : jacmat (zoom r) (f z) * jacmat f z = (L*r) • jacmat (lift m L 0) y := by
    rw [← jacmat_comp ((contDiffAt_zoom r hx).differentiableAt one_ne_zero)
      ((hz.cd _).differentiableAt (by simp)), eq.jacmat_eq]
    ext i j
    rw [jacmat, Matrix.of_apply, pd, fderiv_comp_smul]; rfl
  have hlt : r⁻¹ * x (f z) < 2 :=
    (mul_lt_mul_of_pos_left hx (inv_pos.mpr hr)).trans_le
      (mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ hr1))
  have coeff : ((x (f z)) ^ 2)⁻¹ * (L*r)^2 = (L / x (zoom r (f z)))^2 := by
    rw [x_zoom hx hlt, ← inv_pow, ← mul_pow, div_eq_mul_inv, mul_inv, inv_inv,
      ← mul_assoc L, mul_comm _ (L*r)]
  change pull ((L / x (lift m L 0 y))^2 • h.mat (lift m L 0 y)) _ =
    pull (((x (f z)) ^ 2)⁻¹ • pull (h.mat (zoom r (f z))) _) _
  rw [smul_pull, smul_pull, ← pull_mul, hj, pull_smul, smul_smul, coeff,
    show zoom r (f z) = lift m L 0 y from eq.eq_of_nhds]

end Coords

open SmoothBranching.NP SmoothBranching.NP.Alt.Mark SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances.Elementwise

/-! ## Scope the chart metric -/

section Profile
open SmoothBranching.Ultra.Extensions

-- Arbitrary choice; we need only that it reads mass
-- on the Sch line and is smooth in parameters.

def reference (c : Charge) := (c 1).2.re

lemma ref_sch {c : Charge} {m : ℝ} (hc : c.Sch m) : reference c = m := by
  rw [reference, hc 1 one_ne_zero]; rfl

def profile (E : Expansion) (c : Charge) : Tensor :=
  reference c • isoMass + change 0 0 (E.g c - reference c • ppMass)

lemma profile_ext (E : Expansion) {c c' : Charge} (h : ∀ q, q ≠ 0 → c q = c' q) :
    profile E c = profile E c' := by
  simp only [profile, reference, h 1 one_ne_zero, E.ext h]

variable (E : Expansion) {c : Charge} {n : V 3}

lemma rho_iota (n : V 3) : rho 1 (tx 0 n) = rad n := by
  rw [rho, sp_tx, div_one]

lemma ok_iota (hn : rad n = 1) : ok 0 1 (tx 0 n) := by
  rw [ok, rho_iota, hn]
  norm_num

lemma lift_x (hn : rad n = 1) : x (lift 0 1 0 (tx 0 n)) = 1 := by
  rw [(ok_iota hn).x, rho_iota, hn, add_zero, inv_one]

lemma lift_patch (hn : rad n = 1) : lift 0 1 0 (tx 0 n) ∈ patch := by
  unfold patch
  rw [mem_ofPred_eq, lift_x hn, lift_time, tx_zero, bend, rho_iota, hn]
  norm_num

lemma profile_sch {m : ℝ} (hc : c.Sch m) (hn : rad n = 1) :
    profile E c =ᶠ[𝓝 (tx 0 n)] m • isoMass := by
  filter_upwards [((ok_iota hn).cd 0).continuousAt.eventually
    (isOpen_patch.mem_nhds (lift_patch hn))] with z hz
  have he : E.g c (lift 0 1 0 z) = m • ppMass (lift 0 1 0 z) := by
    ext i j
    rw [← bil_single (E.g _ _) i j, ← bil_single (_ • ppMass _) i j, smul_bil,
      E.sch hc _ hz, bil_ppMass]
    ring
  rw [profile, ref_sch hc, Pi.add_apply, change, Coord.pullback, dress, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, he, sub_self, smul_zero, zero_pull, add_zero]

lemma profile_smooth {c : ℝ × ℝ → Charge} (hc : Charge.Joint c)
    (w : ℝ × ℝ) (hn : rad n = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (profile E ∘ c)) (w,tx 0 n) := by
  let p := (w,tx 0 n)
  have hr : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × V 4 => reference (c q.1)) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p
      (((hc w 1 one_ne_zero).comp p (contDiffAt_fst.prodMk contDiffAt_const)).snd)
  have hp := lift_patch hn
  have hx := lt_two hp
  have hf := ((ok_iota hn).cd 0).comp p contDiffAt_snd
  have hj := (((ok_iota hn).cd 0).jacmat (r := ∞) le_rfl).comp p contDiffAt_snd
  have hd := (((contDiffAt_x (k := ∞) hx).pow 2).inv
    (pow_ne_zero _ ((lift_x hn).trans_ne one_ne_zero))).comp p hf
  have hg := (E.smooth hc w _ hp).comp p (contDiffAt_fst.prodMk hf)
  exact (hr.smul ((cd_isoMass (ok_iota hn).1).comp p contDiffAt_snd)).add
    ((hj.matrix_transpose.matrix_mul
      (hd.smul (hg.sub (hr.smul ((cd_ppMass hx).comp p hf))))).matrix_mul hj)

lemma profile_cd (hc : c.Smooth) (hn : rad n = 1) :
    ContDiffAt ℝ ∞ (profile E c) (tx 0 n) :=
  (profile_smooth E hc.const 0 hn).comp (tx 0 n)
    (contDiffAt_const.prodMk contDiffAt_id)

/-! ## Symbol calculus

To scope the Cartesian metric at inverse length `d/L`:
after subtracting Schwarzschild
and dividing by `d`, the zoomed conformal metric differs from the
residual profile by `O(d^.875)` in each fixed jet. The chart
itself differs from the limiting chart by `O(d^.6)` (here we
absorb a logarithm). Pulling back and adding Schwarzschild back
therefore gives error `O(d^1.6)` relative to Minkowski plus `d`
times the profile.
-/

variable {d : Hy ℝ} {z : Hy (V 4)}

abbrev loss (d : ℝ) := d ^ (0.6 : ℝ)

lemma loss_tiny (hd : Scale d) : loss d ≺ 1 :=
  (hd.rpow (by norm_num)).tiny

lemma mcost (m : ℝ) (hd : Scale d) : m * d ≲ loss d :=
  (hd.rpow_gt (by norm_num)).bound.const_mul m

lemma near_right (hd : Scale d) : Near (𝓝[>] 0) d :=
  tendsto_nhdsWithin_iff.mpr ⟨hd.near, hd.pos⟩

lemma near_inv (hd : Scale d) : Near atTop d⁻¹ :=
  (near_right hd).tendsto.inv_tendsto_nhdsGT_zero

lemma shiftcost (m : ℝ) (hd : Scale d) : shift m d⁻¹ ≲ loss d := by
  have hlog := near_bnd ((near_right hd).map
    (tendsto_log_mul_rpow_nhdsGT_zero (r := 0.4) (by norm_num)))
  unfold shift
  apply Bound.const_mul
  calc
    _ ≐ -(Real.log d * d ^ (0.4 : ℝ) * loss d) := .of_ev_eq (hd.pos.mono fun h => by
      unfold loss
      rw [Real.log_inv, div_inv_eq_mul, neg_mul, mul_assoc, ← Real.rpow_add h]
      norm_num)
    _ ≲ 1 * loss d := (hlog.mul .rfl).neg
    _ ≐ _ := .of_ev_eq (.of_forall (one_mul _))

lemma close_scalar (hd : Scale d) {b : Hy ℝ} (hb : b ≲ loss d) :
    CloseJet (loss d) (fun _ => b) (fun _ => 0) z 0 where
  tiny := loss_tiny hd
  refJet := ⟨Near.const _, j_fixed _⟩
  diff := by
    change J (loss d) (fun _ => b - 0) z
    simp only [sub_zero]
    exact j_const hb.abs

lemma close_lift (m : ℝ) (hd : Scale d) (hn : rad n = 1) (hz : Near (𝓝 (tx 0 n)) z) :
    CloseJet (loss d) (lift (m*d) 1 (shift m d⁻¹)) (lift 0 1 0) z (lift 0 1 0 (tx 0 n)) := by
  have hid : CloseJet (loss d) id id z (tx 0 n) := .refl (loss_tiny hd) ⟨hz, j_id hz⟩
  have h := (close_scalar hd (mcost m hd)).prodMk ((close_scalar hd (shiftcost m hd)).prodMk hid)
  exact h.map (cd_lift contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd (ok_iota hn))

def residual (m d : ℝ) (g : Tensor) : Tensor :=
  d⁻¹ • (Coord.pullback (zoom d⁻¹) g - sky (-1)) - m • ppMass

variable {g : Tensor}

lemma residual_jet (m : ℝ) (hg : ∀ k, E.Fits k c g) (hd : Scale d)
    {w₀ : V 4} (hw₀ : w₀ ∈ patch) {w : Hy (V 4)} (hw : Near (𝓝 w₀) w) :
    J (loss d) (residual m d g - (E.g c - m • ppMass)) w := by
  have h : J (d⁻¹ ^ (-1.875 : ℝ))
      (Coord.pullback (zoom d⁻¹) g - sky (-1) - (d⁻¹)⁻¹ • E.g c) w :=
    fun k => hg k _ (near_inv hd) w₀ hw₀ w hw
  have hc : d⁻¹ * d⁻¹ ^ (-1.875 : ℝ) ≲ loss d := by
    calc
      _ ≐ d ^ (0.875 : ℝ) := .of_ev_eq (hd.pos.mono fun hp => by
        rw [Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv,
          ← Real.rpow_neg_one, ← Real.rpow_add hp]
        norm_num)
      _ ≲ _ := (hd.rpow_lt (by norm_num)).bound
  apply (loosen (h.const_smul (c := d⁻¹) .rfl) hc).congr
  filter_upwards [hd.nz] with i hi
  exact .of_forall fun y => by
    rw [residual, sub_sub_sub_cancel_right]
    simp only [Pi.sub_apply, Pi.smul_apply, inv_inv]
    symm
    rw [smul_sub, inv_smul_smul₀ hi]

lemma change_close {f : Hy Tensor} {f₀ : Tensor} {a s : Hy ℝ}
    {w : V 4} (hw : w ∈ patch) (hf₀ : ContDiffAt ℝ ∞ f₀ w)
    (hl : CloseJet (loss d) (lift a 1 s) (lift 0 1 0) z w)
    (hf : J (loss d) (f - f₀) (lift a 1 s z)) :
    J (loss d) (change a s f - change 0 0 f₀) z := by
  have base := hl.map hf₀
  have hm : CloseJet (loss d) (f ∘ lift a 1 s) (f₀ ∘ lift 0 1 0) z (f₀ w) := by
    refine ⟨base.tiny, base.refJet, ?_⟩
    apply ((hl.shadow.jet.comp_left hf).add base.diff).congr
    exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm)
  have hx : x w ≠ 0 := by
    have := (abs_lt.mp hw.2).1
    linarith
  have hx' := hl.map ((((contDiffAt_x (k := ∞) (lt_two hw)).pow 2).inv (pow_ne_zero _ hx)))
  have hg := (hx'.prodMk hm).map (contDiffAt_fst.smul contDiffAt_snd)
  obtain ⟨_, hj⟩ := hl.with_fderiv
  have hj' := hj.map (matCL 4 4).symm.contDiff.contDiffAt
  have h := (hj'.prodMk hg).map
    ((contDiffAt_fst.matrix_transpose.matrix_mul contDiffAt_snd).matrix_mul contDiffAt_fst)
  apply h.diff.congr
  refine .of_forall (.of_forall fun _ => ?_)
  rw [Pi.sub_apply, change, change, Coord.pullback, Coord.pullback, jac4, jac4]
  rfl

lemma err_jet (m : ℝ) (hd : Scale d) (hn : rad n = 1) (hz : Near (𝓝 (tx 0 n)) z) :
    J ((m*d)^2) (fun y => (m*d)^2 • err (m*d) y) z := by
  have hid : CloseJet (loss d) id id z (tx 0 n) := .refl (loss_tiny hd) ⟨hz, j_id hz⟩
  have h := ((close_scalar hd (mcost m hd)).prodMk hid).map (cd_err (ok_iota hn))
  exact cost_one (h.shadow.jet.const_smul .rfl)

lemma change_linear (m s d : ℝ) (a b : Tensor) (z : V 4) :
    change m s (a + d • b) z = change m s a z + d • change m s b z := by
  rw [change, Coord.pullback, dress, Pi.add_apply, Pi.smul_apply, smul_add, add_pull,
    smul_comm _ d, smul_pull d]
  rfl

lemma zoom_profile {d L : ℝ} (hd : 0 < d) (hr : 1 ≤ d⁻¹) (hL : 0 < L)
    {z : V 4} (hz : ok (reference c * d) 1 z) (h : Lor (flat 4)) :
    let m := reference c
    (scope (d/L) (cart m L h) - (flatG + d • profile E c)) z =
      (m*d)^2 • err (m*d) z + d •
        (change (m*d) (shift m d⁻¹) (residual m d h.mat) z -
          change 0 0 (E.g c - m • ppMass) z) := by
  intro m
  have eq : Coord.pullback (zoom d⁻¹) h.mat =
      sky (-1) + (m*d) • ppMass + d • residual m d h.mat := by
    rw [residual, smul_sub, smul_inv_smul₀ hd.ne', smul_smul, mul_comm d m,
      add_assoc, add_sub_cancel, add_sub_cancel]
  have hok : ok (m / d⁻¹) 1 z := by rw [div_inv_eq_mul]; exact hz
  rw [Pi.sub_apply, scope, inv_div, div_eq_mul_inv, zoom_cart hL hr hok,
    div_inv_eq_mul, eq, change_linear, change_sch hz,
    profile, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_add,
    smul_smul d, mul_comm d, smul_sub]
  rw [← add_assoc (flatG z), add_assoc (_ + _), add_sub_add_left_eq_sub, add_sub_assoc]

/-- Symbol expansion of the metric near spatial infinity. -/
structure MetricTail (g h : Tensor) : Prop where
  smooth {n : V 3} : rad n = 1 → ContDiffAt ℝ ∞ h (tx 0 n)
  remainder {d : Hy ℝ} (hd : Scale d) {n : V 3} (hn : rad n = 1)
      {z : Hy (V 4)} (hz : Near (𝓝 (tx 0 n)) z) :
    J (d ^ (1.6 : ℝ)) (scope d g - (flatG + d • h)) z

lemma tail_cart (hc : c.Smooth) {h : Lor (flat 4)} (hh : ∀ k, E.Fits k c h.mat)
    {L : ℝ} (hL : 0 < L) :
    MetricTail (cart (reference c) L h) (L • profile E c) where
  smooth hn := (profile_cd E hc hn).const_smul L
  remainder {e} he {n} hn {z} hz := by
    let m := reference c
    let d : Hy ℝ := L * e
    have de : d ≲ e := Bound.rfl.const_mul L
    have hd : Scale d := ⟨he.pos.mono fun hp => mul_pos hL hp, de.trans_strict he.tiny⟩
    suffices J (d ^ (1.6 : ℝ)) (scope (d/L) (cart m L h) - (flatG + d • profile E c)) z by
      apply (loosen this (hd.rpow_mono he de (by norm_num))).congr
      refine .of_forall (.of_forall fun _ => ?_)
      simp only [d, m, smul_smul, mul_div_cancel_left₀ _ hL.ne', mul_comm e L]
    have hl := close_lift m hd hn hz
    have hp := lift_patch hn
    have hf := (E.cd hc hp).sub ((cd_ppMass (lt_two hp)).const_smul m)
    have h₁ := change_close hp hf hl (residual_jet E m hh hd hp hl.near)
    have h₂ := err_jet m hd hn hz
    have k₁ : d * loss d ≲ d ^ (1.6 : ℝ) := .of_ev_eq (hd.pos.mono fun hp => by
      rw [loss, show (1.6 : ℝ) = 1 + 0.6 by norm_num, Real.rpow_add hp, Real.rpow_one])
    have k₂ : (m*d)^2 ≲ d ^ (1.6 : ℝ) := by
      simp only [mul_pow]
      simp only [sq]
      exact (Read.cost2 hd).const_mul _
    apply ((loosen h₂ k₂).add (loosen (h₁.const_smul (c := d) .rfl) k₁)).congr
    have hr := hz.map_nhds (continuous_rho 1).continuousAt
    have hm : Near (𝓝 0) (m*d) := near_zero_iff.mpr
      ((mcost m hd).trans_strict (loss_tiny hd))
    have hw := ok_iota hn
    have ho : Ev (ok (m*d) 1 z) :=
      (hr.ev (lt_mem_nhds hw.1)).and ((hr.add hm).ev (lt_mem_nhds hw.2))
    filter_upwards [hd.pos, (near_inv hd).ev (eventually_ge_atTop 1), ho] with i hi hk ho
    filter_upwards [ho.ev] with y hy using zoom_profile E hi hk hL hy h

/-! ## Sending a point to infinity -/

lemma inv_scale {r : Hy ℝ} (hr : Near atTop r) : Scale r⁻¹ where
  pos := (hr.ev (eventually_gt_atTop 0)).mono fun h => inv_pos.mpr h
  tiny := near_zero_iff.mp hr.tendsto.inv_tendsto_atTop

lemma zoom_tail (hd : Scale d) {n : V 3} (hn : rad n = 1)
    {y : Hy (V 3)} (hy : Near (𝓝 n) y) :
    Near (cocompact _) (d⁻¹ • y) := by
  have hr := hy.map_nhds continuous_rad.continuousAt
  apply tail
  apply ((near_inv hd).tendsto.atTop_mul_pos (by rw [hn]; exact zero_lt_one) hr.tendsto).congr'
  exact hd.pos.mono fun hp => by simp only [rad_smul, abs_of_pos (inv_pos.mpr hp)]

lemma shadow_dir {y : Hy (V 3)} (hy : Near (cocompact _) y) :
    ∃ n, rad n = 1 ∧ Near (𝓝 n) (dir y) :=
  (isCompact_rad_eq (n := 3) 1).exists_near
    (((hy.map rad_top).ev (eventually_gt_atTop 0)).mono fun hp =>
      rad_dir (rad_pos_iff.mp hp))

lemma cost_sub (hd : Scale d) : d ^ (1.6 : ℝ) ≲ d := by
  simpa only [Real.rpow_one] using (hd.rpow_lt (show (1 : ℝ) < 1.6 by norm_num)).bound

lemma coarse {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g h : Hy (X → Y)} {z : Hy X}
    (hd : Scale d) (he : J (d ^ (1.6 : ℝ)) (f - (g + d • h)) z) (hh : J 1 h z) :
    J d (f - g) z := by
  apply ((loosen he (cost_sub hd)).add (cost_one (hh.const_smul (c := d) .rfl))).congr
  exact .of_forall (.of_forall fun _ => by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ← sub_sub, sub_add_cancel])

lemma MetricTail.flat {g h : Tensor} (ht : MetricTail g h) (hd : Scale d)
    {n : V 3} (hn : rad n = 1) {z : Hy (V 4)} (hz : Near (𝓝 (tx 0 n)) z) :
    J d (scope d g - flatG) z :=
  coarse hd (ht.remainder hd hn hz) (.of_near (ht.smooth hn) hz)

lemma tail_eq : cocompact (V 3) = comap rad atTop :=
  le_antisymm (map_le_iff_le_comap.mp rad_top) (tail (f := id) tendsto_comap)

lemma tail_countable : (cocompact (V 3)).IsCountablyGenerated := by rw [tail_eq]; infer_instance

lemma MetricTail.limit {g h : Tensor} (ht : MetricTail g h) :
    Tendsto (g ∘ tx 0) (cocompact _) (𝓝 (eta 4)) := by
  have := tail_countable
  refine tendsto_iff_near.mpr fun y hy => ?_
  obtain ⟨n, hn, hz⟩ := shadow_dir hy
  have hd := inv_scale (hy.map rad_top)
  have he := ht.flat hd hn (hz.map_nhds cd_iota.continuous.continuousAt)
  have hv := j_val he
  have hl : Near (𝓝 (eta 4)) (scope (rad y)⁻¹ g (iota (dir y))) :=
    near_pert hd.tiny (.const _) hv
  exact hl.congr (.of_forall (by
    simp only [scope, inv_inv, ← iota_smul, rad_smul_dir]
    exact fun {_} => rfl))

end Profile

open ADMFlux

section Induce

/-! ## Choosing the sheet -/

variable {L : ℝ}

-- If the pullback metric is temporal in the Cartesian chart,
-- one causal vector detects which time orientation was given.

lemma align (hL : 0 < L) (c : Cone 4) (hc : c.Good) (A : Mat 4 4)
    (hs : Sliced (pull c.g A)) (dt : V 4 →L[ℝ] ℝ)
    (he : ∀ v, dt (A *ᵥ v) = v 0 / L) {w : V 4} (hw : c.causal w) (hp : 0 < dt w) :
    A.det ≠ 0 ∧ c.pull A = Cone.ofSlice (pull c.g A) ∧
      ∀ v, c.causal v → v ≠ 0 → 0 < dt v := by
  have hd : A.det ≠ 0 := by
    intro h
    exact hs.det_ne (by rw [det_pull, h, sq, zero_mul, zero_mul])
  let u := A⁻¹ *ᵥ w
  have e : A *ᵥ u = w := mulVec_inv_mulVec₀ hd _
  have hu : (c.pull A).causal u := Cone.causal_pull_of (e.symm ▸ hw)
  rw [← e, he] at hp
  have hpos : 0 < u 0 := (div_pos_iff_of_pos_right hL).mp hp
  have ha := (hc.pull hd).eq_of_causal hs.good rfl hu
    (hs.causal_iff.mpr ⟨hu.1, hpos.le⟩) (by intro h; exact hpos.ne' (by rw [h]; rfl))
  refine ⟨hd, ha, fun v hv hv0 => ?_⟩
  let a := A⁻¹ *ᵥ v
  have ev : A *ᵥ a = v := mulVec_inv_mulVec₀ hd _
  have hac : (c.pull A).causal a := Cone.causal_pull_of (ev.symm ▸ hv)
  rw [ha] at hac
  rw [← ev, he]
  exact div_pos (hs.causal_pos hac (by
    intro h
    exact hv0 (by rw [← ev, h, Matrix.mulVec_zero]))) hL

def back (g : Lor (flat 4)) (f : V 4 → V 4) : Lor (flat 4) :=
  ⟨fun z => (g.cone (f z)).pull (jacmat f z)⟩

lemma local_iso {g : Lor (flat 4)} {U : Set (V 4)} (hU : IsOpen U)
    {f : V 4 → V 4} {z : V 4} (hf : ContDiffAt ℝ 2 f z) (hd : (jacmat f z).det ≠ 0)
    (hz : f z ∈ U) :
    ∃ B, z ∈ B ∧ (back g f).LocalIso g 1 B U f := by
  have hj : ContDiffAt ℝ 1 (jacmat f) z := hf.jacmat le_rfl
  obtain ⟨B, hB, ho, hm⟩ := mem_nhds_iff.mp
    ((hf.continuousAt.eventually (hU.mem_nhds hz)).and
      ((hf.eventually (by norm_num)).and (hj.continuousAt.matrix_det.eventually_ne hd)))
  refine ⟨B, hm, ho, fun _ ha => (hB ha).1, fun _ ha =>
    (cdAt_flat_iff.mpr (hB ha).2.1).cdWithinAt, fun _ _ => ?_, fun _ ha => ?_⟩
  · rw [← jacmat_eq_jac]; rfl
  · rw [← jacmat_eq_jac]
    exact (hB ha).2.2

lemma data_slice [SecondAPI] [SurfaceAPI] {g : Lor (flat 4)} {y : V 3}
    (hs : Sliced (g.mat (iota y)))
    (he : g.cone (iota y) = Cone.ofSlice (g.mat (iota y))) :
    ((g.data iota).h y).PosDef ∧ g.data iota y = Read.data g.mat y := by
  have hd : g.data iota y = Read.data g.mat y := by
    rw [← Read.data_lor hs, Lor.data, Lor.data, Lor.dataK, Lor.dataK, Lor.normal, he]
    rfl
  refine ⟨?_, hd⟩
  change (g.data iota y).1.PosDef
  rw [hd]
  exact hs.sliceMetric_posDef

lemma induce [SecondAPI] [SurfaceAPI] (hL : 0 < L) {m : ℝ} {g : Lor (flat 4)}
    {y : V 3} (hy : ok m L (iota y)) {U : Set (V 4)}
    (hm : emb m L y ∈ U) (hg : g.Regular 1 U)
    (hs : Sliced (Coord.pullback (lift m L 0) g.mat (iota y)))
    (hd : DifferentiableAt ℝ (rise m) (emb m L y))
    {v : V 4} (hv : g.causal (emb m L y) v) (hp : 0 < fderiv ℝ (rise m) (emb m L y) v) :
    ((g.data (emb m L)).h y).PosDef ∧
    g.data (emb m L) y = Read.data (Coord.pullback (lift m L 0) g.mat) y ∧
    ∀ w, g.causal (emb m L y) w → w ≠ 0 → 0 < fderiv ℝ (rise m) (emb m L y) w := by
  let f := lift m L 0
  have ee : emb m L = f ∘ iota := (liftEmb ..).symm
  rw [ee] at hm hd hv hp ⊢
  have hf : ContDiffAt ℝ 2 f (iota y) := (hy.cd _).of_le (WithTop.coe_le_coe.mpr le_top)
  have he (u : V 4) : fderiv ℝ (rise m) ((f ∘ iota) y) (jacmat f (iota y) *ᵥ u) = u 0 / L := by
    let π : V 4 →L[ℝ] ℝ := L⁻¹ • ContinuousLinearMap.proj 0
    have hπ (u : V 4) : π u = u 0 / L := (div_eq_inv_mul ..).symm
    have hr := hd.hasFDerivAt.comp (iota y) (hf.differentiableAt (by norm_num)).hasFDerivAt
    have eq := hr.unique (π.hasFDerivAt.congr_of_eventuallyEq
      (hy.ev.mono fun z hz => hz.rise.trans (hπ z).symm))
    rw [jacmat_mulVec]
    exact (DFunLike.congr_fun eq u).trans (hπ u)
  obtain ⟨hj, hc, ht⟩ := align hL _ (hg.good _ hm) _ hs _ he hv hp
  obtain ⟨_, hi, hloc⟩ := local_iso (g := g) hg.isOpen hf hj hm
  obtain ⟨hsp, hdata⟩ := data_slice (g := back g f) hs hc
  have hiot : ∀ k : ℕ∞ω, k ≤ ∞ → CdAt (flat 3) (flat 4) k iota y :=
    fun _ hk => cdAt_flat_iff.mpr (cd_iota.contDiffAt.of_le hk)
  have heq : g.data (f ∘ iota) y = (back g f).data iota y := Prod.ext
    (hloc.first_comp (hiot 1 (by simp)) hi)
    (hloc.dataK_comp hg (hiot 2 (WithTop.coe_le_coe.mpr le_top)) hi hsp)
  exact ⟨show (g.data _ y).1.PosDef from heq.symm ▸ hsp, heq.trans hdata, ht⟩

lemma induce_end [SecondAPI] [SurfaceAPI] (hL : 0 < L) {m : ℝ} {g : Lor (flat 4)}
    (hg : ∀ᶠ y in cocompact _,
      let z := emb m L y
      g.causal z (tx 0 (-ang z)) ∧ ∃ U, z ∈ U ∧ g.Regular 1 U)
    {h : Tensor} (ht : MetricTail (Coord.pullback (lift m L 0) g.mat) h) :
    ∀ᶠ y in cocompact _, ((g.data (emb m L)).h y).PosDef ∧
      g.data (emb m L) y = Read.data (Coord.pullback (lift m L 0) g.mat) y ∧
      ∀ w, g.causal (emb m L y) w → w ≠ 0 → 0 < fderiv ℝ (rise m) (emb m L y) w := by
  have hs := ht.limit.eventually_sliced (sliced_eta _) (hg.mono fun y hy => by
    obtain ⟨U, hm, hu⟩ := hy.2
    rw [← liftEmb] at hm
    exact (hu.good _ hm).isSymm.pull _)
  filter_upwards [hg, ok_tx m hL, hs, inward m hL] with y hy ho hs hi
  obtain ⟨hc, U, hm, hu⟩ := hy
  exact induce hL ho hm hu hs hi.1 hc hi.2

/-! ## Reading out the data expansion -/

lemma lin_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {h : P → Tensor} {y : P → V 3}
    (hy : ContDiffAt ℝ ∞ y p)
    (hh : ContDiffAt ℝ ∞ (Function.uncurry h) (p, iota (y p))) :
    ContDiffAt ℝ ∞ (fun p => Read.lin (h p) (y p)) p := by
  have hz := cd_iota.contDiffAt.comp p hy
  exact (Read.tang.contDiff.contDiffAt.comp p (hh.comp p (contDiffAt_id.prodMk hz))).prodMk
    ((Read.kMap _).contDiff.contDiffAt.comp p (hh.fderiv hz le_rfl))

lemma lin_cd {h : Tensor} {y : V 3} (hc : ContDiffAt ℝ ∞ h (iota y)) :
    ContDiffAt ℝ ∞ (Read.lin h) y :=
  lin_smooth (h := fun _ => h) contDiffAt_id (hc.comp (y, iota y) contDiffAt_snd)

lemma lin_smul (c : ℝ) (h : Tensor) : Read.lin (c • h) = c • Read.lin h := by
  funext y
  rw [Read.lin, Read.face, Pi.smul_apply, map_smul, fderiv_const_smul_field,
    Pi.smul_apply, map_smul]
  rfl

lemma lin_flat_add (h : Tensor) : Read.lin (flatG + h) = Data.euclidean + Read.lin h := by
  funext y
  rw [Read.lin, Read.face, Pi.add_apply, map_add, show Read.tang (flatG _) = 1 from sliceMetric_eta _]
  refine Prod.ext rfl ?_
  change Read.kMap _ (fderiv ℝ (fun z => eta 4 + h z) _) = 0 + _
  rw [fderiv_const_add, zero_add]
  rfl

/-- Data expansion on large shells, with estimates in all orders.
`scan d` reads on the shell of radius d⁻¹, multiplying the
second fundamental form by radius. -/
structure Tail (D H : Data) : Prop where
  smooth {n : V 3} : rad n = 1 → ContDiffAt ℝ ∞ H n
  remainder {d : Hy ℝ} (hd : Scale d) {n : V 3} (hn : rad n = 1)
      {y : Hy (V 3)} (hy : Near (𝓝 n) y) :
    J (d ^ (1.6 : ℝ)) (scan d D - (Data.euclidean + d • H)) y

-- Apply the quadratic estimate for linearized data
-- at Minkowski: quadratic errors cost less than the
-- initial remainder.

lemma MetricTail.induce {g h : Tensor} (ht : MetricTail g h) {D : Data}
    (he : D =ᶠ[cocompact _] Read.data g) :
    Tail D (Read.lin h) where
  smooth hn := lin_cd (ht.smooth hn)
  remainder {d} hd {n} hn {y} hy := by
    have hz := hy.map_nhds cd_iota.continuous.continuousAt
    apply (Read.quadratic hd.tiny (Read.cost2 hd) hy (ht.flat hd hn hz)
      (ht.remainder hd hn hz)).congr
    refine near_germ hy (fun w hw => ?_)
    filter_upwards [(zoom_tail hd hn hw).ev he] with i hi
    rw [← Read.scan_data, lin_flat_add, lin_smul, Pi.sub_apply, Pi.sub_apply, scan, hi]

lemma Tail.basic {D H : Data} (ht : Tail D H)
    {d : Hy ℝ} (hd : Scale d) {n : V 3} (hn : rad n = 1)
    {y : Hy (V 3)} (hy : Near (𝓝 n) y) :
    J d (scan d D - Data.euclidean) y :=
  coarse hd (ht.remainder hd hn hy) (.of_near (ht.smooth hn) hy)

lemma rest_smul {D : Data} {m : ℝ} (h : IsRest D m) (L : ℝ) :
    IsRest (L • D) (L*m) := by
  intro n hn
  filter_upwards [h n hn] with y hy
  rw [Pi.smul_apply, hy, rest, rest, Prod.smul_mk, smul_zero, smul_smul,
    ← mul_div_assoc, mul_left_comm L]

lemma rest_unit {y : V 3} (hy : 0 < rad y) : Read.lin isoMass y = rest 1 y := by
  have hd := (cd_isoMass (z := tx 0 y) (by rw [rho_iota]; exact hy)).differentiableAt (by simp)
  have ht : pd 0 isoMass (tx 0 y) = 0 := by
    rw [← (hasDerivAt_tx_left hd).deriv]
    simp only [isoMass, rho, sp_tx, deriv_const']
  have hz (i : Fin 4) (j : Fin 3) : pd i isoMass (tx 0 y) j.succ 0 = 0 := by
    rw [← pd_matrix_elem hd]
    simp only [isoMass, Matrix.smul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero _),
      smul_zero, pd_const]
  have he : Read.tang 1 = 1 := by
    change (1 : Mat 4 4).submatrix Fin.succ Fin.succ = _
    ext i j
    simp [Matrix.one_apply]
  unfold Read.lin Read.face rest iota
  congr 1
  · rw [isoMass, rho_iota, map_smul, he, mul_one]
  · ext i j
    rw [Read.kMap_val, Read.unitV, single_one_dotProduct]
    change -(2⁻¹ * (pd i.succ isoMass (tx 0 y) j.succ 0 +
      pd j.succ isoMass (tx 0 y) i.succ 0 - pd 0 isoMass (tx 0 y) i.succ j.succ)) = 0
    simp only [hz, ht, Matrix.zero_apply, add_zero, sub_zero, mul_zero, neg_zero]

lemma lin_congr {f g : Tensor} {y : V 3} (he : f =ᶠ[𝓝 (tx 0 y)] g) :
    Read.lin f =ᶠ[𝓝 y] Read.lin g := by
  filter_upwards [cd_iota.continuous.continuousAt.eventually
    (eventually_eventually_nhds.mpr he)] with z hz
  have eq : f =ᶠ[𝓝 (iota z)] g := hz
  simp only [Read.lin, Read.face, eq.eq_of_nhds, eq.fderiv_eq]

lemma profile_rest (E : Expansion) {c : Charge} {m : ℝ} (hc : c.Sch m) :
    IsRest (Read.lin (profile E c)) m := by
  have hi : IsRest (Read.lin isoMass) 1 := by
    intro n hn
    filter_upwards [continuous_rad.continuousAt.eventually
      (lt_mem_nhds (by rw [hn]; exact zero_lt_one))] with y hy using rest_unit hy
  intro n hn
  apply (lin_congr (profile_sch E hc hn)).trans
  simpa only [lin_smul, mul_one] using rest_smul hi m n hn

/-! ## Returning to decay estimates in asymptotic coordinates -/

lemma iter_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) {r : ℝ} (hr : r ≠ 0) (f : E → F) (y : E) :
    iteratedFDeriv ℝ j (fun y => f (r • y)) y = r^j • iteratedFDeriv ℝ j f (r • y) := by
  let g := Units.mk0 r hr • ContinuousLinearEquiv.refl ℝ E
  have h := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := y) (mem_univ _) j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  refine h.trans ?_
  ext1 m
  simpa using! (iteratedFDeriv ℝ j f (r • y)).map_smul_univ (fun _ => r) m

lemma uniform (u v : V 3 → ℝ)
    (h : ∀ y : Hy (V 3), Near (cocompact _) y →
      ∃ C : ℝ, Ev (u y ≤ C ∧ v y ≤ C)) :
    ∃ C R : ℝ, ∀ y, R ≤ rad y → u y ≤ C ∧ v y ≤ C := by
  by_contra! hh
  choose w hw using fun r => hh r r
  obtain ⟨r, hr⟩ := exists_near (atTop : Filter ℝ)
  obtain ⟨C, hc⟩ := h (w r) (tail (tendsto_atTop_mono (fun _ => (hw _).1) hr.tendsto))
  obtain ⟨i, ⟨hi, hj⟩, he⟩ := (hc.and (hr.ev (eventually_ge_atTop C))).exists
  exact ((hw _).2 (hi.trans he)).not_ge (hj.trans he)

lemma decay_one (j : ℕ) (p : ℝ) (f : V 3 → Mat 3 3)
    {y : Hy (V 3)} (hp : Ev (0 < rad y))
    (h : J ((rad y)⁻¹ ^ p) (fun z => f (rad y • z)) (dir y)) :
    ∃ C : ℝ, Ev (rad y ^ (p + (j : ℝ)) * ‖iteratedFDeriv ℝ j f y‖ ≤ C) := by
  obtain ⟨C, -, hc⟩ := Budget.bound_base.mp ((h j).iter (.of_forall le_rfl))
  refine ⟨C, ?_⟩
  filter_upwards [hp, hc] with i hi he
  rw [abs_norm, iter_smul j hi.ne', rad_smul_dir, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hi.le _), abs_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hi) _),
    Real.inv_rpow hi.le, ← div_eq_mul_inv] at he
  rw [Real.rpow_add hi, Real.rpow_natCast, mul_assoc]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hi _)).mp he

lemma decay (D : Data) (j : ℕ) (p : ℝ)
    (h : ∀ {d : Hy ℝ}, Scale d → ∀ {n}, rad n = 1 →
      ∀ {y : Hy (V 3)}, Near (𝓝 n) y → J (d ^ p) (scan d D) y) :
    ∃ C R : ℝ, ∀ y, R ≤ rad y →
      rad y ^ (p + (j : ℝ)) * ‖iteratedFDeriv ℝ j D.h y‖ ≤ C ∧
      rad y ^ ((p+1) + (j : ℝ)) * ‖iteratedFDeriv ℝ j D.k y‖ ≤ C := by
  refine uniform _ _ fun y hy => ?_
  have hr := hy.map rad_top
  have hp := hr.ev (eventually_gt_atTop 0)
  have hd := inv_scale hr
  obtain ⟨n, hn, hz⟩ := shadow_dir hy
  have hq := h hd hn hz
  unfold scan at hq
  simp only [inv_inv] at hq
  obtain ⟨C, hC⟩ := decay_one j p D.h hp hq.fst
  suffices J ((rad y)⁻¹ ^ (p+1)) (fun z => D.k (rad y • z)) (dir y) by
    obtain ⟨C', hC'⟩ := decay_one j (p+1) D.k hp this
    exact ⟨max C C', (hC.and hC').mono fun a => ⟨le_max_of_le_left a.1, le_max_of_le_right a.2⟩⟩
  have hc : (rad y)⁻¹ * (rad y)⁻¹ ^ p ≲ (rad y)⁻¹ ^ (p+1) :=
    .of_ev_eq (hd.pos.mono fun hv => by rw [Real.rpow_add hv, Real.rpow_one, mul_comm])
  apply (loosen (hq.snd.const_smul (c := (rad y)⁻¹) .rfl) hc).congr
  exact hp.mono fun hv => .of_forall fun _ => (inv_smul_smul₀ hv.ne' _).symm

variable {D H : Data}

lemma Tail.asymp (ht : Tail D H) : Asymp D := by
  intro j
  let F : Data := fun y => (D.h y - 1, D.k y)
  have h := decay F j 1 (by
    intro d hd n hn y hy
    simp only [Real.rpow_one]
    apply (ht.basic hd hn hy).congr
    exact .of_forall (.of_forall fun _ => Prod.ext rfl (sub_zero _).symm))
  exact_mod_cast h

lemma Tail.fine {m : ℝ} (ht : Tail D H) (hr : IsRest H m) : D.Fine m := by
  unfold Data.Fine
  intro f j
  let F : Data := fun y => (f y, D.k y)
  have h := decay F j 1.6 (by
    intro d hd n hn y hy
    apply (ht.remainder hd hn hy).congr
    filter_upwards [hd.pos, hy.ev (eventually_eventually_nhds.mpr (hr n hn))] with i hi he
    filter_upwards [he] with w hw
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hw, rest, Prod.smul_mk, smul_zero]
    refine Prod.ext ?_ (by change _ = _ - (0+0); rw [add_zero, sub_zero])
    change f _ = _ - (1 + _)
    unfold f
    rw [rad_smul, abs_of_pos (inv_pos.mpr hi), div_mul_eq_div_div_swap, div_inv_eq_mul,
      add_smul, one_smul, mul_comm _ d, mul_smul])
  rw [show (1.6 : ℝ) + 1 = 2.6 by norm_num] at h
  exact h

end Induce

/-! ## Flux profile -/

lemma extract_scan (D : Data) (r : ℝ) : extract D r = r • (scan r⁻¹ D - Data.euclidean) := by
  funext y
  simp [extract, scan, Data.euclidean, Data.h, Data.k, sq, smul_smul]

lemma Tail.hasProfile {D H : Data} (ht : Tail D H) : HasProfile D H := by
  intro n hn
  have hh : ContDiffAt ℝ 1 H n := (ht.smooth hn).of_le (by simp)
  suffices TendsCAt 1 atTop (fun r => extract D r - H) 0 n by
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add] using this.add hh.tendsCAt
  refine .of_near contDiffAt_const fun r hr => .of_near_jet contDiffAt_const fun y hy => ?_
  let d : Hy ℝ := r⁻¹
  have hd : Scale d := inv_scale hr
  have hc : d⁻¹ * d ^ (1.6 : ℝ) ≲ d ^ (0.6 : ℝ) := .of_ev_eq
    (hd.pos.mono fun h => by rw [← Real.rpow_neg_one, ← Real.rpow_add h]; norm_num)
  have he : J (d ^ (0.6 : ℝ)) (extract D r - H) y := by
    apply (loosen ((ht.remainder hd hn hy).const_smul (c := d⁻¹) .rfl) hc).congr
    filter_upwards [hd.nz] with i hi
    refine .of_forall fun _ => ?_
    simp only [extract_scan, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    symm
    rw [← sub_sub, smul_sub, inv_smul_smul₀ hi]
    simp only [d, inv_inv]
  refine ⟨(he 1).cd, fun k _ => ?_⟩
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr
    ((Budget.bound_base.mp ((he k).iter (.of_forall le_rfl))).trans_strict (hd.rpow (by norm_num)).tiny))

/-! ## Assembly -/

-- Keep only the linear data readout's radius-one flux.

def meter (E : Expansion) : Voltmeter where
  read c := (Read.lin (profile E c)).admFlux 1
  ext h := by rw [profile_ext E h]
  sch hc := (profile_rest E hc).flux_eq
  smooth {c} hc := by
    refine contDiff_iff_contDiffAt.mpr fun w =>
      (cd_flux (f := Read.lin ∘ profile E ∘ c) ?_).of_le (by simp)
    intro n hn
    refine lin_smooth (p := (w,n)) (y := Prod.snd)
      (h := fun q => profile E (c q.1)) contDiffAt_snd ?_
    exact without_expected_type
      (profile_smooth E hc w hn).comp ((w,n), iota n) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma compatible [SecondAPI] [SurfaceAPI] (E : Expansion) : Compatible E (meter E) := by
  intro c hc
  refine ⟨reference c, ?_⟩
  intro L hL h hh g hg
  have hcart := tail_cart E hc hh hL
  have hdata := induce_end hL hg hcart
  refine ⟨hdata.mono fun _ h => h.1, hdata.mono fun _ h => h.2.2, fun D he => ?_⟩
  have ht := hcart.induce (he.trans (hdata.mono fun _ h => h.2.1))
  rw [lin_smul] at ht
  have ha := ht.hasProfile.adm
  rw [flux_smul] at ha
  refine ⟨ht.asymp, ha, ?_⟩
  rintro ⟨m, hm⟩
  rw [(meter E).sch hm, Pi.smul_apply, tx_zero]
  exact ht.fine (rest_smul (profile_rest E hm) L)

public theorem api [SecondAPI] [SurfaceAPI] : API where
  coords m := coords m
  voltage E := ⟨_, compatible E⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.ScaleMeter.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ScaleMeter
