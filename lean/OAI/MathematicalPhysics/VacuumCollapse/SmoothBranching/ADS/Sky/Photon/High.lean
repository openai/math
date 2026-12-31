module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Engine

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.REndCaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Photon ring: peak linearization and high inclination

We do the high-energy branch of the crossing argument. This uses
Schwarzschild computations at the peak and a chord-wise limit of the flow.
We then put the pieces together and obtain the photon ring stability
contract in the diagonalized setting.


## Linearization at the peak

In polar coordinates with time first, take the Schwarzschild flow at
radius three, zero radial momentum and unit round angular momentum.
The energy there is `ℓ`; the radial linearization decouples in *both*
directions by stationarity of the potential and evenness in radial momentum,
giving the two rates `±ℓ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

section

open Ultra Coord Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise

open Ax hiding polar
open Kerr (BLTheory bl)

/-- Symplectic contraction in space variables. -/
def rotor : (Pt →L[ℝ] ℝ) →L[ℝ] Pt := LinearMap.toContinuousLinearMap {
  toFun := fun L =>
    (tx 0 (fun i => L (0, Pi.single i 1)), fun i => -L (Pi.single i.succ 1, 0))
  map_add' := by
    intro l m
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · cases i using Fin.cases
      · exact (zero_add _).symm
      · rfl
    · exact neg_add _ _
  map_smul' := by
    intro a l
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · cases i using Fin.cases
      · exact (mul_zero _).symm
      · rfl
    · exact (mul_neg _ _).symm
}

lemma flow_eq (g : Field4) :
    flow g = fun z => ((dt, 0) : Pt) + rotor (fderiv ℝ (H g) z) := by
  funext z
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change _ = dt i + _
    rw [dt_eq]
    cases i using Fin.cases
    · exact (add_zero _).symm
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _), zero_add]
    rfl
  exact (zero_add _).symm

lemma rotor_zero (L : Pt →L[ℝ] ℝ) : L (rotor L) = 0 := by
  let x (i : Fin 3) : Pt := (Pi.single i.succ 1, 0)
  let y (i : Fin 3) : Pt := (0, Pi.single i 1)
  have e : rotor L = ∑ i, (L (y i) • x i - L (x i) • y i) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change tx 0 (fun i => L (y i)) i = _
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_sub, Prod.smul_fst, x, y,
        smul_zero, sub_zero]
      cases i using Fin.cases <;> simp [Pi.single_apply, (Fin.succ_ne_zero _).symm]
    · change -L (x i) = _
      simp [x, y, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

def stem : (ℝ × ℝ) →L[ℝ] Pt := LinearMap.toContinuousLinearMap {
  toFun := fun v => (Pi.single 2 v.1, Pi.single 1 v.2)
  map_add' := fun _ _ => Prod.ext (Pi.single_add ..) (Pi.single_add ..)
  map_smul' := fun _ _ => Prod.ext (Pi.single_smul ..) (Pi.single_smul ..)
}

lemma rotor_stem {L : Pt →L[ℝ] ℝ} {a b : ℝ}
    (h : ∀ p : Pt, L p = a * p.2 1 - b * p.1 2) :
    rotor L = stem (a, b) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change tx 0 (fun i => L (0, Pi.single i 1)) i = (Pi.single 2 a : V 4) i
    cases i using Fin.cases
    · rfl
    rw [tx_succ, h]
    rename_i i
    fin_cases i <;> simp
  · change -L _ = (Pi.single 1 b : V 3) i
    rw [h]
    fin_cases i <;> simp

lemma J_over (z : Pt) (r p : ℝ) : J (over z r p) = J z := rfl

lemma J_trim (z : Pt) (c) (hc : 0 < c) : J (trim z c) = c * J z := by
  unfold J
  conv => rhs; lhs; rw [← Real.sqrt_sq hc.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  dsimp [trim]
  ring

lemma J_ne {z : Pt} (h : 0 < J z) : z.2 ≠ 0 := by
  intro e
  simp [J, e] at h

lemma J_sq (z : Pt) : J z ^ 2 = (z.2 0 / Real.cos (z.1 3)) ^ 2 + z.2 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma J_cd {z : Pt} (hy : z.1 ∈ polarDom) (h : 0 < J z) :
    ContDiffAt ℝ 2 J z := by
  have h1 : ContDiffAt ℝ 2 (fun p : Pt => Real.cos (p.1 3)) z :=
    (contDiffAt_pi.mp contDiffAt_fst 3).cos
  exact ((((contDiffAt_pi.mp contDiffAt_snd 0).div h1 (cos_pos hy).ne').pow 2).add
    ((contDiffAt_pi.mp contDiffAt_snd 2).pow 2)).sqrt (by dsimp; rw [← J_sq]; positivity)

lemma dJ_zero {z p : Pt} (hd : DifferentiableAt ℝ J z)
    (hy : p.1 3 = 0) (ha : p.2 0 = 0) (hb : p.2 2 = 0) :
    fderiv ℝ J z p = 0 := by
  have he : J ∘ (fun t : ℝ => z + t • p) = fun _ => J z := by
    funext t; simp [J, hy, ha, hb]
  have h0 : HasDerivAt (fun t : ℝ => z + t • p) p 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const p).const_add z
  rw [show z = z + (0:ℝ) • p by simp] at hd ⊢
  have d := hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t • p) 0 h0
  rw [he] at d
  exact d.unique (hasDerivAt_const ..)

lemma pol_time (p v) : (polarJac p *ᵥ v) 0 = v 0 := by
  simp [polarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma Healthy.polar {G : Mat 4 4} {p} (h : Healthy G) (hp : p ∈ polarDom) :
    Healthy (pull G (polarJac p)) := by
  have det := det_polar_ne hp
  rw [jacmat_polar] at det
  refine ⟨h.toSliced.pull_of_zero det (fun _ e => (pol_time ..).trans e), ?_⟩
  have e : polarJac p *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [polarJac]
  have he (M : Mat 4 4) : M 0 0 = bil M (Pi.single 0 1) (Pi.single 0 1) := by
    rw [bil_single_left]
    exact ((dotProduct_single ..).trans (mul_one _)).symm
  rw [he (pull G (polarJac p)), bil_pull, e, ← he]; exact h.neg

/-- Polar Schwarzschild. -/
def schwarz := polar (bl 0)
def f (r : ℝ) := (r - 2) / r
def ℓ := (Real.sqrt 27)⁻¹

lemma ℓ_pos : 0 < ℓ := by unfold ℓ; positivity
lemma ℓ_sq : ℓ ^ 2 = (1:ℝ)/27 := by rw [ℓ, inv_pow, Real.sq_sqrt (by norm_num), one_div]

section
variable [BLTheory] {p : V 4}

lemma healthy_schwarz (hp : p ∈ polarDom) (hr : 2 < p 2) : Healthy (schwarz p) :=
  Healthy.polar (healthy_bl (by rwa [srad_polar hp])) hp

lemma cd_schwarz (hp : p ∈ polarDom) (hr : 2 < p 2) :
    ContDiffAt ℝ 2 schwarz p := by
  have hm := Kerr.metric_bl mzero (p := Ax.polar p) (outer (by rwa [srad_polar hp]))
  rw [schwarz, polar_eq_pullback]
  exact ((hm.of_le (by decide)).pullback contDiff_polar.contDiffAt
    (det_polar_ne hp)).contDiffAt

lemma inv_schwarz (hp : p ∈ polarDom) (hr : 2 < p 2) :
    (schwarz p)⁻¹ = Kerr.polarMatrix (-(f (p 2))⁻¹) 0 ((Real.cos (p 3))⁻¹^2 / (p 2)^2)
      (f (p 2)) ((p 2)⁻¹^2) := by
  have h : Kerr.rplus 0 < p 2 := Kerr.rplus_zero.trans_lt hr
  rw [schwarz, polar_eq_pullback, Kerr.pullback_bl mzero hp h, Kerr.inv_polarBL mzero hp h,
    Kerr.polarInvBL]
  simp only [Kerr.delta, Kerr.sigmaPolar, f,
    show (p 2)^2 - 2 * p 2 = p 2 * (p 2 - 2) by ring]
  have hp0 := hp.1
  have hc := cos_pos hp
  have h2 := sub_pos.mpr hr
  norm_num
  congr 1 <;> field_simp

end

lemma H_cov (g : Field4) (z : Pt) :
    rootCov (g z.1) .pos z.2 = tx (-H g z) z.2 := by
  rw [rootCov, H, root_eq, Sense.val, one_mul, WGeo.Ray.vecT_eq_tx]

section
open scoped TangentTactic
variable [BLTheory] {z : Pt}

lemma schwarz_H_sq (hp : z.1 ∈ polarDom) (hr : 2 < z.1 2) :
    H schwarz z ^ 2 = f (z.1 2)^2 * (z.2 1)^2 + f (z.1 2)/(z.1 2)^2 * J z^2 := by
  have e := (healthy_schwarz hp hr).reg.null .pos z.2
  rw [WGeo.Ray.rootVec, H_cov, inv_schwarz hp hr] at e
  simp [Kerr.polarMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e
  rw [show tx (-H schwarz z) z.2 1 = z.2 0 from rfl,
      show tx (-H schwarz z) z.2 2 = z.2 1 from rfl,
      show tx (-H schwarz z) z.2 3 = z.2 2 from rfl] at e
  have hf : 0 < f (z.1 2) := div_pos (sub_pos.mpr hr) hp.1
  rw [J_sq, div_pow]
  linear_combination
    - (f (z.1 2)) * e - (H schwarz z)^2 * mul_inv_cancel₀ hf.ne'

lemma schwarz_H_pos (hp : z.1 ∈ polarDom) (hr : 2 < z.1 2) (hj : 0 < J z) :
    0 < H schwarz z := by
  rw [H, root_eq]
  exact (healthy_schwarz hp hr).reg.base.hroot_pos _ (J_ne hj)

lemma schwarz_H_cd (hp : z.1 ∈ polarDom) (hr : 2 < z.1 2) (hj : 0 < J z) :
    ContDiffAt ℝ 2 (H schwarz) z := by
  unfold H
  simp only [root_eq]
  exact WGeo.Ray.RootOpen.cd_hroot (x := z) (A := schwarz ∘ Prod.fst)
    (healthy_schwarz hp hr).reg.base _
    ((cd_schwarz hp hr).comp z contDiffAt_fst) contDiffAt_snd (J_ne hj)

omit [BLTheory] in
lemma tan_r (z v : Pt) : HasTan z v (fun z => z.1 2) (v.1 2) := by tangent_deriv; rfl

omit [BLTheory] in
lemma tan_p (z v : Pt) : HasTan z v (fun z => z.2 1) (v.2 1) := by tangent_deriv; rfl

omit [BLTheory] in
lemma tan_f (r : z.1 2 ≠ 0) (v : Pt) :
    HasTan z v (fun z => f (z.1 2)) (2/(z.1 2)^2 * v.1 2) := by
  unfold f
  convert ((tan_r z v).sub (.const z v 2)).div (tan_r z v) r using 1
  field_simp
  ring

omit [BLTheory] in
lemma tan_potential (r : z.1 2 ≠ 0) (v : Pt) :
    HasTan z v (fun z => f (z.1 2)/(z.1 2)^2)
      (-2*(z.1 2 - 3)/(z.1 2)^4 * v.1 2) := by
  convert (tan_f r v).div ((tan_r z v).pow 2) (pow_ne_zero _ r) using 1
  norm_num [f]
  field_simp
  ring

lemma schwarz_dH (hp : z.1 ∈ polarDom) (hr : 2 < z.1 2) (hj : 0 < J z) (v : Pt) :
    H schwarz z * fderiv ℝ (H schwarz) z v =
      f (z.1 2)^2 * z.2 1 * v.2 1 +
      (f (z.1 2) * (2/(z.1 2)^2) * (z.2 1)^2 -
       (z.1 2 - 3)/(z.1 2)^4 * J z^2) * v.1 2 +
      f (z.1 2)/(z.1 2)^2 * J z * fderiv ℝ J z v := by
  have d := (schwarz_H_cd hp hr hj).differentiableAt (by decide)
  have j := (J_cd hp hj).differentiableAt (by decide)
  have e := WGeo.Ray.tan_eq ((HasTan.of_diff d).pow 2)
    ((((tan_f hp.1.ne' v).pow 2).mul ((tan_p z v).pow 2)).add
     ((tan_potential hp.1.ne' v).mul ((HasTan.of_diff j).pow 2))) (by
       filter_upwards [continuousAt_fst (isOpen_polarDom.mem_nhds hp),
         (tan_r z v).diff.continuousAt (lt_mem_nhds hr)] with _ hp hr
       exact schwarz_H_sq hp hr)
  linear_combination e/2

lemma schwarz_stem (hp : z.1 ∈ polarDom) (hr : 2 < z.1 2) (hj : 0 < J z) (d : ℝ × ℝ) :
    H schwarz z * fderiv ℝ (H schwarz) z (stem d) =
      f (z.1 2)^2 * z.2 1 * d.2 +
      (f (z.1 2) * (2/(z.1 2)^2) * (z.2 1)^2 -
       (z.1 2 - 3)/(z.1 2)^4 * J z^2) * d.1 := by
  rw [schwarz_dH hp hr hj, dJ_zero ((J_cd hp hj).differentiableAt (by decide)) rfl rfl rfl,
    mul_zero, add_zero]
  rfl

structure Peak (z : Pt) : Prop where
  dom : z.1 ∈ polarDom
  radius : z.1 2 = 3
  radial : z.2 1 = 0
  unit : J z = 1

namespace Peak
variable (h : Peak z)
include h

omit [BLTheory] in
lemma outer : 2 < z.1 2 := by rw [h.radius]; norm_num

omit [BLTheory] in
lemma pos : 0 < J z := by rw [h.unit]; norm_num

lemma H_cd : ContDiffAt ℝ 2 (H schwarz) z := schwarz_H_cd h.dom h.outer h.pos

lemma H_eq : H schwarz z = ℓ := by
  apply (sq_eq_sq₀ (schwarz_H_pos h.dom h.outer h.pos).le ℓ_pos.le).mp
  rw [schwarz_H_sq h.dom h.outer, h.radius, h.radial, h.unit, ℓ_sq, f]
  norm_num

lemma dH (p : Pt) : fderiv ℝ (H schwarz) z p = ℓ * fderiv ℝ J z p := by
  apply mul_left_cancel₀ ℓ_pos.ne'
  rw [← mul_assoc, ← sq, ℓ_sq, ← h.H_eq, schwarz_dH h.dom h.outer h.pos, h.radius, h.radial,
    h.unit, f]
  ring

lemma drift_zero : fderiv ℝ J z (flow schwarz z) = 0 := by
  apply mul_left_cancel₀ ℓ_pos.ne'
  rw [← h.dH, flow_eq, map_add, rotor_zero, add_zero, h.dH,
    dJ_zero ((J_cd h.dom h.pos).differentiableAt (by decide)) rfl rfl rfl]

lemma d2H (v : Pt) (d : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (H schwarz)) z (stem d) v =
      (3*ℓ*d.2) * v.2 1 - (ℓ/3*d.1) * v.1 2 := by
  rw [(h.H_cd.isSymmSndFDerivAt (by simp)).eq]
  have j := (J_cd h.dom h.pos).differentiableAt (by decide)
  have r := tan_r z v
  have p := tan_p z v
  have c := fun (a : ℝ) => HasTan.const z v a
  have g := tan_f h.dom.1.ne' v
  have tan := (h.H_cd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have e := WGeo.Ray.tan_eq
    ((HasTan.of_diff (h.H_cd.differentiableAt (by decide))).mul
      ((HasTan.of_diff tan).clm_apply (HasTan.const z v (stem d))))
    ((((g.pow 2).mul p).mul (c d.2)).add
      ((((g.mul ((c 2).div (r.pow 2) (pow_ne_zero _ h.dom.1.ne'))).mul (p.pow 2)).sub
        (((r.sub (c 3)).div (r.pow 4) (pow_ne_zero _ h.dom.1.ne')).mul
          ((HasTan.of_diff j).pow 2))).mul (c d.1))) (by
            filter_upwards [continuousAt_fst (isOpen_polarDom.mem_nhds h.dom),
              r.diff.continuousAt (lt_mem_nhds h.outer), j.continuousAt (lt_mem_nhds h.pos)]
                with _ hp hr hj using schwarz_stem hp hr hj d)
  rw [h.dH (stem d), dJ_zero j rfl rfl rfl, h.H_eq, h.radius, h.radial, h.unit, map_zero] at e
  apply mul_left_cancel₀ ℓ_pos.ne'
  norm_num [f] at e
  linear_combination e - (3*d.2*v.2 1 - d.1/3*v.1 2)*ℓ_sq

lemma lin (d : ℝ × ℝ) :
    fderiv ℝ (flow schwarz) z (stem d) = stem (3*ℓ*d.2, ℓ/3*d.1) := by
  have tan := (h.H_cd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [flow_eq, ((HasTan.const ..).add ((HasTan.of_diff tan).clm rotor)).eq, zero_add]
  exact rotor_stem (fun p => h.d2H p d)

end Peak
end

/-! ### Recentring polar phases -/

section
structure Slide where
  τ : ℝ
  n : ℤ

namespace Slide
variable (a : Slide)

def angle := a.n * (2 * π)
def step : V 4 := vec4 a.τ a.angle 0 0
def lift : Pt := (a.step, 0)

lemma step_add (y : V 4) : y + a.step = shiftT a.τ (shiftZ a.angle y) := by
  rw [shiftT_eq_add_smul, dt_eq]
  ext i; fin_cases i <;> simp [step, shiftZ]

lemma maps (y : V 4) : Ax.polar (y + a.step) = shiftT a.τ (Ax.polar y) := by
  rw [step_add, polar_shiftT, angle, polar_shiftZ_period]

lemma jac (y : V 4) : polarJac (y + a.step) = polarJac y := by
  simp [polarJac, step, angle]

lemma undoes_J (z : Pt) : J (z + a.lift) = J z := by
  simp [J, lift, step]

lemma undoes_round (z : Pt) : roundGraph (z + a.lift) = roundGraph z := by
  rw [roundGraph, undoes_J]
  rfl

end Slide
end

lemma near_round {z : Hy Pt} {a : Hy Slide} {z₀ : Pt}
    (hz : Near (𝓝 z₀) (z - a.lift)) (hp : Peak z₀) :
    ‖fderiv ℝ roundGraph z‖ ≲ 1 := by
  have hd : ContDiffAt ℝ 2 roundGraph z₀ := by
    unfold roundGraph
    exact contDiffAt_pi.mpr (by
      intro i; fin_cases i
      · exact contDiffAt_const
      · exact contDiffAt_const
      · exact J_cd hp.dom hp.pos)
  refine limited ((hz.map_nhds (hd.continuousAt_fderiv (by decide))).congr ?_)
  apply Ev.of_forall; intro
  conv => rhs; rw [← sub_add_cancel z a.lift, ← fderiv_comp_add_right]
  simp only [Slide.undoes_round]

def strip (w : Window) (z : Pt) := ((z.1 2 - 3)/w.s ∈ Icc 0.09 2)

structure OnPeak (w : Hy Window) (z : Hy Pt) (a : Hy Slide) (z₀ : Pt) : Prop
    extends Experiment w where
  center : Peak z₀
  near : Near (𝓝 z₀) (z - a.lift)
  mem : Ev (strip w z)

namespace OnPeak
open SmoothBranching.Extensions Ultra.NearJet.Extensions
variable {w : Hy Window} {z : Hy Pt} {a : Hy Slide} {z₀ : Pt}
    (h : OnPeak w z a z₀)
include h

lemma near_fst : Near (𝓝 z₀.1) (z.1 - a.step) := h.near.fst
lemma near_snd : Near (𝓝 z₀.2) z.2 := h.near.snd.congr (.of_forall (sub_zero _))

lemma near_dJ : Near (𝓝 (fderiv ℝ J z₀)) (fderiv ℝ J z) := by
  have hd := J_cd h.center.dom h.center.pos
  refine (h.near.map_nhds (hd.continuousAt_fderiv (by decide))).congr ?_
  apply Ev.of_forall; intro
  conv => rhs; rw [← sub_add_cancel z a.lift, ← fderiv_comp_add_right]
  simp only [Slide.undoes_J]

lemma near_cart : Near (𝓝 (Ax.polar z₀.1)) (Ax.polar (z.1 - a.step)) :=
  h.near_fst.map_nhds ((contDiff_polar (k := 0)).continuous.continuousAt)

variable [BLTheory]

lemma cart_jet : NearJet 2 (fun x => w.g (shiftT a.τ x)) (bl 0)
    (Ax.polar (z.1 - a.step)) (Ax.polar z₀.1) := by
  let p : Hy (V 4) := z.1 - a.step
  let q : Hy (V 4) := Ax.polar p
  have hm : Ev (p ∈ polarDom) := h.near_fst.open isOpen_polarDom h.center.dom
  have e : Ev (srad (shiftT a.τ q) = z.1 2) := by
    filter_upwards [hm] with _ hp
    dsimp only [q]
    rw [srad_shiftT, srad_polar hp]
    simp [p, Slide.step]
  have hs : Near (𝓝 3) (srad (shiftT a.τ q)) := by
    rw [← h.center.radius, ← srad_polar h.center.dom]
    simp only [srad_shiftT]
    exact h.near_cart.map_nhds (continuous_rad.comp continuous_sp).continuousAt
  have qb : Ev (shiftT a.τ q ∈ Band) :=
    hs.mem (s := {x | |x - 3| ≤ 0.1}) (by simpa [Metric.closedBall, Real.dist_eq] using
      (Metric.closedBall_mem_nhds (3:ℝ) (show 0 < (0.1:ℝ) by norm_num)))
  refine NearJet.of_jnorm_sub h.near_cart ?_ ?_ ?_
  · filter_upwards [h.setting.world, qb] with _ hw hb
    exact (hw.cd hb).comp _ (contDiff_shiftT _).contDiffAt
  · exact (Kerr.metric_bl mzero (outer
      ((srad_polar h.center.dom).symm ▸ h.center.outer))).contDiffAt.of_le (by decide)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (near_zero_iff.mpr h.tiny)
    · exact .of_forall fun _ => jnorm_nonneg ..
    · filter_upwards [h.setting.world, qb, e, h.mem] with _ hw hb e hm
      have e' : R w.s (shiftT a.τ q) ∈ Icc 0.09 2 := by rw [R, ← srad, e]; exact hm
      have low : (fun x => w.g (shiftT a.τ x)) - bl 0 =
          fun x => (w.g - bl 0) (x + a.τ • dt) := by
        funext x
        rw [← shiftT_eq_add_smul, Pi.sub_apply, Pi.sub_apply, (Kerr.toric_bl _ _).time]
      rw [low, jnorm_comp_add_right, ← shiftT_eq_add_smul]
      exact hw.far hb e'.1 e'.2

omit [BLTheory] h in
private lemma post_two
    {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {f : Hy (A → B)} {f₀ : A → B} {g : Hy (A → C)} {g₀ : A → C}
    {x : Hy A} {x₀ : A} (p : B × C → D)
    (hf : NearJet n f f₀ x x₀) (hg : NearJet n g g₀ x x₀)
    (d : ContDiffAt ℝ n p (f₀ x₀, g₀ x₀)) :
    NearJet n (fun y => p (f y, g y)) (fun y => p (f₀ y, g₀ y)) x x₀ :=
  (hf.prodMk hg).post d

lemma polar_jet : NearJet 2 (fun x => polar w.g (x + a.step)) schwarz
    (z.1 - a.step) z₀.1 := by
  have h1 := ((contDiff_polar (k := (2:ℕ))).contDiffAt.nearJet h.near_fst).andThen h.cart_jet
  have j : ContDiffAt ℝ (2:ℕ) polarJac z₀.1 := by
    rw [← funext jacmat_polar]
    exact (contDiff_polar (k := 3)).contDiffAt.jacmat (by decide)
  unfold schwarz polar
  simp only [Slide.maps, Slide.jac]
  exact post_two (fun p => pull p.1 p.2) h1 (j.nearJet h.near_fst)
    ((contDiffAt_snd.matrix_transpose.matrix_mul contDiffAt_fst).matrix_mul contDiffAt_snd)

lemma near_field : Near (𝓝 (schwarz z₀.1)) (polar w.g z.1) := by
  simpa only [sub_add_cancel] using h.polar_jet.near

lemma near_field_deriv : Near (𝓝 (fderiv ℝ schwarz z₀.1)) (fderiv ℝ (polar w.g) z.1) := by
  simpa only [fderiv_comp_add_right, sub_add_cancel] using h.polar_jet.near_fderiv (by decide)

lemma H_jet : NearJet 2 (fun x => H (polar w.g) (x + a.lift)) (H schwarz)
    (z - a.lift) z₀ := by
  have h0 := NearJet.id (n := 2) h.near
  have h1 := h0.fst.andThen h.polar_jet
  unfold H
  simp only [Slide.lift, Prod.fst_add, Prod.snd_add, add_zero, root_eq]
  exact post_two (fun p => hroot p.1 .pos p.2) h1 h0.snd (WGeo.Ray.RootOpen.cd_hroot
    (A := Prod.fst) (x := (schwarz z₀.1, z₀.2))
    (healthy_schwarz h.center.dom h.center.outer).reg.base _
    contDiffAt_fst contDiffAt_snd (J_ne h.center.pos))

lemma flow_jet : NearJet 1 (fun x => flow (polar w.g) (x + a.lift)) (flow schwarz)
    (z - a.lift) z₀ := by
  simp only [flow_eq]
  have e := h.H_jet.fderiv_right (m := 1) (by decide)
  have eq (f : Pt → ℝ) (a : Pt) : fderiv ℝ (fun x => f (x + a)) =
      fun x => fderiv ℝ f (x + a) := funext fun _ => fderiv_comp_add_right _
  simp only [eq] at e
  exact (NearJet.fixed h.near).add (e.clm rotor)

lemma near_flow : Near (𝓝 (flow schwarz z₀)) (flow (polar w.g) z) := by
  simpa only [sub_add_cancel] using h.flow_jet.near

lemma near_dflow : Near (𝓝 (fderiv ℝ (flow schwarz) z₀)) (fderiv ℝ (flow (polar w.g)) z) := by
  simpa only [fderiv_comp_add_right, sub_add_cancel] using h.flow_jet.near_fderiv le_rfl

lemma diff : Ev (DifferentiableAt ℝ (flow (polar w.g)) z) := by
  filter_upwards [h.flow_jet.cd] with _ d
  have hd := (d.differentiableAt (by norm_num)).comp z
    (differentiableAt_id.sub_const a.lift)
  simpa only [Function.comp_def, id_eq, sub_add_cancel] using hd

omit [BLTheory] in
lemma on_segment {p q : Hy Pt} (k : OnPeak w p a z₀)
    (e : Ev (q ∈ segment ℝ z p)) : OnPeak w q a z₀ := by
  refine ⟨h.toExperiment, h.center, ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [e, h.near.mem (Metric.ball_mem_nhds _ hε),
      k.near.mem (Metric.ball_mem_nhds _ hε)] with _ e hz hp
    have dist_sub_eq_add (x : Pt) : dist (x - a.lift) z₀ = dist x (z₀ + a.lift) := by
      rw [← dist_add_right (x - a.lift) z₀ a.lift, sub_add_cancel]
    rw [Metric.mem_ball, dist_sub_eq_add] at hz hp
    rw [dist_sub_eq_add]
    exact (convex_ball ..).segment_subset hz hp e
  · filter_upwards [e, h.mem, k.mem] with _ e hz hp
    obtain ⟨b, c, hb, hc, he, eq⟩ := e
    rw [← eq, strip]
    have f : (b * z.1 2 + c * p.1 2 - 3)/w.s =
        b • ((z.1 2 - 3)/w.s) + c • ((p.1 2 - 3)/w.s) := by
      simp only [smul_eq_mul]; linear_combination (3/w.s)*he
    dsimp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [f]
    exact (convex_Icc ..) hz hp hb hc he

omit [BLTheory] h in
private lemma mv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x y : E} {L : E →L[ℝ] E} {ε : ℝ}
    (q : ∀ p ∈ segment ℝ y x,
      DifferentiableAt ℝ F p ∧ ‖fderiv ℝ F p - L‖ ≤ ε) :
    ‖F x - F y - L (x - y)‖ ≤ ε * ‖x - y‖ := by
  have e : F x - F y - L (x - y) = (F-L) x - (F-L) y := by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    abel
  rw [e]
  exact (convex_segment ..).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p hp => ((q p hp).1.hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt)
    (fun p hp => (q p hp).2) (left_mem_segment ..) (right_mem_segment ..)

/-- The linearization also approximates differences between arbitrary
nearby phases in this strip, with no additive loss. -/
lemma chord {p : Hy Pt} (k : OnPeak w p a z₀) :
    ‖flow (polar w.g) z - flow (polar w.g) p - fderiv ℝ (flow schwarz) z₀ (z - p)‖
      ≺₀ ‖z - p‖ := by
  intro ε hε
  have q : Ev (∀ y ∈ segment ℝ p z, DifferentiableAt ℝ (flow (polar w.g)) y ∧
      ‖fderiv ℝ (flow (polar w.g)) y - fderiv ℝ (flow schwarz) z₀‖ ≤ ε) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have s := k.on_segment h hy
    exact ev_and.mpr ⟨s.diff, (s.near_dflow.mem (Metric.closedBall_mem_nhds _ hε)).mono
      (fun e => by rw [← dist_eq_norm]; exact e)⟩
  filter_upwards [q] with _ q
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  exact mv q

end OnPeak

end

/-!
## High branch with a decaying correction

Normalize momentum by round angular action D. Take D times the graph action,
an approximate invariant on the graph. Charge positively for displacements
from the graph in the stable direction, negatively for unstable. This lets
the branch work for an arbitrary number of visits: we don't need a ray to
be trapped on the graph.

Here X, Y are weighted displacements (configuration and normalized momentum
respectively), with weight D. We obtain an upper derivative bound for

    I + soft(X−3Y) − soft(X+3Y)

at speed comparable to the barrier [soft = smoothed absolute value].
-/

section
open scoped Ultra.Grow

open Ultra Coord Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise

open Ax hiding polar
open Kerr (BLTheory)

/-! ### Recovering round angular action -/

lemma polar_split {y : V 4} (hy : y ∈ polarDom) (u : V 4) :
    let r := y 2
    let x := Ax.polar y
    let ξ := sp u
    let η := sp ((polarJac y)ᵀ *ᵥ u)
    η 0 = pPhi (x, ξ) ∧
    r * η 1 = sp x ⬝ᵥ ξ ∧
    J (y, η)^2 + (r * η 1)^2 = (r * rad ξ)^2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [pPhi, sp, polarJac, Ax.polar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change _ = y 2 * (Real.cos (y 3) * Real.cos (y 1)) * u 2 -
      y 2 * (Real.cos (y 3) * Real.sin (y 1)) * u 1
    ring
  · rw [Ax.polar, sp_tx]
    simp [sp, polarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, unit]
    ring
  rw [J_sq, mul_pow, mul_pow, rad_sq]
  have hc := cos_pos hy
  simp [sp, polarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  field_simp
  congr 1
  linear_combination
    (u 1 ^ 2 + u 2 ^ 2) * Real.sin_sq_add_cos_sq (y 1) +
    ((u 1 * Real.cos (y 1) + Real.sin (y 1) * u 2)^2 + u 3 ^ 2) *
      Real.sin_sq_add_cos_sq (y 3)

namespace Window

variable (w : Window) (t : ℝ)

def D := J (w.p.phase t)
/-- Normalized polar phase. -/
def Z := w.p.tip t (w.D t)
/-- Its projection to the Schwarzschild peak. -/
def flat := over (w.Z t) 3 0

lemma time (h : LiftAt w.x w.y t) : (w.Z t).1 0 = w.x t 0 :=
  congrFun h.eq 0

lemma radius (h : LiftAt w.x w.y t) : (w.Z t).1 2 = srad (w.x t) := by
  rw [← h.eq, srad_polar h.mem]; rfl

lemma unit (d : 0 < w.D t) : J (w.Z t) = 1 := by
  rw [Z, Track.tip, J_trim _ _ (inv_pos.mpr d)]
  exact inv_mul_cancel₀ d.ne'

lemma split (h : LiftAt w.x w.y t) (hp : 0 < w.P t) :
    w.p.ξ t 0 = pPhi (w.c.phase t) ∧
    w.p.ξ t 1 / w.P t = radial (w.c.phase t) ∧
    (w.D t / w.P t)^2 = (srad (w.x t))^2 - (srad (w.x t) * radial (w.c.phase t))^2 := by
  have e := polar_split h.mem (lower w.g w.x w.v t)
  rw [← h.lower_eq, h.eq] at e
  have er := w.radius t h
  change w.y t 2 = _ at er
  dsimp only at e
  rw [er] at e
  obtain ⟨e0, e1, e2⟩ := e
  change _ * w.p.ξ t 1 = _ at e1
  change (w.D t)^2 + (_ * w.p.ξ t 1)^2 = (_ * w.P t)^2 at e2
  have r : 0 < srad (w.x t) := er ▸ h.mem.1
  have ee : w.p.ξ t 1 / w.P t = radial (w.c.phase t) := by
    change _ = _ / (srad (w.x t) * w.P t)
    field_simp
    exact (mul_comm ..).trans e1
  refine ⟨e0, ee, ?_⟩
  rw [← ee]
  field_simp
  linear_combination e2

end Window

structure SkySpot (w : Hy Window) (t : Hy ℝ) : Prop extends Spot w t where
  high : Ev (0.099 ≤ w.Rval t)

variable {w : Hy Window} {t : Hy ℝ}

namespace SkySpot
variable [BLTheory] [CurvatureAPI] (h : SkySpot w t)
include h

lemma tight : Ev (2.99 < srad (w.x t) ∧ srad (w.x t) < 3.01) :=
  h.radius.mem (Ioo_mem_nhds (by norm_num) (by norm_num))

lemma pitched : Ev (0.295 ≤ pitch (w.c.phase t) * srad (w.x t)) := by
  filter_upwards [h.loc, h.high, h.tight] with _ l e q
  have f := (abs_le.mp (l.fine (.inr e))).2
  change w.Rval t - _ ≤ _ at f
  have p : 0.0989 ≤ pitch (w.c.phase t) := by linarith only [e, f]
  exact (mul_le_mul p q.1.le (by norm_num) (p.trans' (by norm_num))).trans' (by norm_num)

lemma cyl : Ev (0.295 ≤ cylrad (w.x t)) := by
  filter_upwards [h.loc, h.pitched, h.rpos] with _ l p r
  exact p.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) r.le).trans l.cyl)

lemma meridian : Ev (LiftAt w.x w.y t ∧ |w.y t 1| ≤ w.L) := by
  filter_upwards [h.good, h.mem, h.cyl] with _ hw ht c
  exact hw.lift t ht (c.trans' (by norm_num))

lemma lift : Ev (LiftAt w.x w.y t) := (ev_and.mp h.meridian).1

lemma dom : Ev ((w.Z t).1 ∈ polarDom) := h.lift.mono fun q => q.mem

lemma cos : Ev (0.09 ≤ Real.cos ((w.Z t).1 3)) := by
  filter_upwards [h.lift, h.tight, h.cyl] with _ l q c
  rw [← l.eq, srad_polar l.mem] at q
  rw [← l.eq, cylrad_polar l.mem] at c
  change _ ≤ Real.cos (w.y t 3)
  linarith only [c, mul_lt_mul_of_pos_right q.2 (cos_pos l.mem)]

lemma nearR : Near (𝓝 3) ((w.Z t).1 2) :=
  h.radius.congr (h.lift.mono fun l => (w.radius t l).symm)

lemma stripZ : Ev (strip w (w.Z t)) := by
  filter_upwards [h.lift, h.high, h.Rbound] with _ l e q
  rw [strip, w.radius t l]
  exact ⟨e.trans' (by norm_num), (abs_le.mp q).2⟩

lemma nearD : Near (𝓝 3) (w.D t / w.P t) := by
  have hh := (h.radius.pow 2).sub ((h.radius.mul h.tangent).pow 2)
  have q := hh.map_nhds Real.continuous_sqrt.continuousAt
  rw [mul_zero, zero_pow (by decide), sub_zero, Real.sqrt_sq (by norm_num)] at q
  refine q.congr ?_
  filter_upwards [h.lift, h.Ppos] with _ l p
  rw [← (w.split t l p).2.2]
  exact Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) p.le)

lemma tightD : Ev (2.99 < w.D t / w.P t ∧ w.D t / w.P t < 3.01) :=
  h.nearD.mem (Ioo_mem_nhds (by norm_num) (by norm_num))

lemma scale : w.D t ≐ w.U t := by ugrow [h.tightD, h.Psize]

lemma pos : Ev (0 < w.D t) := by ugrow [h.tightD, h.Ppos]

lemma unit : Ev (J (w.Z t) = 1) := h.pos.mono fun q => w.unit t q

lemma nearP : Near (𝓝 0) ((w.Z t).2 1) := by
  have q := h.tangent.div h.nearD (by norm_num)
  rw [zero_div] at q
  refine q.congr ?_
  filter_upwards [h.lift, h.Ppos, h.pos] with _ l p d
  change _ = (w.D t)⁻¹ * w.p.ξ t 1
  rw [← (w.split t l p).2.1]
  field_simp

lemma near_phi : Ev ((w.Z t).2 0 ≤ -0.097) := by
  filter_upwards [h.lift, h.Ppos, h.pos, h.loc, h.pitched, h.tightD] with _ l p d k a q
  change (w.D t)⁻¹ * w.p.ξ t 0 ≤ _
  rw [(w.split t l p).1, ← div_eq_inv_mul, div_le_iff₀ d]
  have e : 0.295 ≤ -pPhi (w.c.phase t) / w.P t := k.phi.symm ▸ a
  linarith only [(le_div_iff₀ p).mp e, (div_lt_iff₀ p).mp q.2, p]

lemma peak_flat : Ev (Peak (w.flat t)) := by
  filter_upwards [h.dom, h.unit] with _ d u
  exact ⟨⟨show (0:ℝ) < 3 by norm_num, d.2⟩, rfl, rfl, u⟩

lemma highAt : Ev (HighAt w.ε w.s w.L w.g w.G (w.flat t)) := by
  filter_upwards [h.good, h.meridian, h.time, h.peak_flat, h.near_phi] with _ hw l ht p e
  refine hw.high _ p.dom p.radius p.radial p.unit e ?_ l.2
  change |(w.Z t).1 0| ≤ _
  rw [w.time t l.1, ht.1]
  exact ht.2.trans hw.L

end SkySpot

/-! ### Finding the peak -/

lemma Slide.exists_short {z : Pt} (hd : z.1 ∈ polarDom) (hr : z.1 2 < 4)
    (hp : |z.2 1| ≤ 1) (hu : J z = 1) :
    ∃ a : Slide, ‖z - a.lift‖ ≤ 8 := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (z.1 1) 0
  rw [zsmul_eq_mul, zero_add] at hn
  have hJ := J_sq z
  rw [hu] at hJ
  have e : |z.2 0 / Real.cos (z.1 3)| ≤ 1 ∧ |z.2 2| ≤ 1 := by
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith only [hJ,
      sq_nonneg (z.2 0 / Real.cos (z.1 3)), sq_nonneg (z.2 2)]
  rw [abs_div, abs_of_pos (cos_pos hd), div_le_iff₀ (cos_pos hd), one_mul] at e
  refine ⟨⟨z.1 0, n⟩, ?_⟩
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (by norm_num),
    pi_norm_le_iff_of_nonneg (by norm_num)]
  constructor
  · intro i; fin_cases i <;> simp [lift, step, angle]
    · rw [abs_of_nonneg hn.1]; linarith only [hn.2, Real.pi_le_four]
    · rw [abs_of_pos hd.1]; linarith only [hr]
    · linarith only [hd.2, Real.pi_le_four]
  intro i; fin_cases i <;> simp [lift]
  · exact e.1.trans ((Real.cos_le_one _).trans (by norm_num))
  · exact hp.trans (by norm_num)
  · exact e.2.trans (by norm_num)

lemma SkySpot.peak [BLTheory] [CurvatureAPI] (h : SkySpot w t) :
    ∃ a : Hy Slide, ∃ z₀ : Pt, OnPeak w (w.Z t) a z₀ := by
  have e : Ev (∃ a : Slide, ‖w.Z t - a.lift‖ ≤ 8) := by
    have ep : Ev (|(w.Z t).2 1| ≤ 1) :=
      (h.nearP.map_nhds continuous_abs.continuousAt).mem (ge_mem_nhds (by norm_num))
    filter_upwards [h.dom, h.nearR.mem (gt_mem_nhds (show (3:ℝ) < 4 by norm_num)),
      ep, h.unit] with _ d r p u using Slide.exists_short d r p u
  have : Nonempty Slide := ⟨⟨0, 0⟩⟩
  obtain ⟨a, ha⟩ := ev_exists.mp e
  obtain ⟨z, hz⟩ := part (x := w.Z t - a.lift) (by ugrow [ha])
  refine ⟨a, z, h.toExperiment, ?_, hz, h.stripZ⟩
  have nr := hz.fst.apply 2
  have ny := hz.fst.apply 3
  have np := hz.snd
  simp [Slide.lift, Slide.step] at nr ny np
  have hr := nr.unique h.nearR
  have c := ny.map_nhds Real.continuous_cos.continuousAt
  have cp : 0 < Real.cos (z.1 3) :=
    lt_of_lt_of_le (by norm_num) ((Near.const _).le c h.cos)
  have hy : |z.1 3| ≤ π / 2 :=
    (ny.map_nhds continuous_abs.continuousAt).le (.const _) (h.dom.mono fun d => d.2.le)
  refine ⟨⟨by rw [hr]; norm_num, hy.lt_of_ne ?_⟩, hr, (np.apply 1).unique h.nearP, ?_⟩
  · intro he; rw [← Real.cos_abs, he, Real.cos_pi_div_two] at cp; exact lt_irrefl _ cp
  exact (((((np.apply 0).div c cp.ne').pow 2).add ((np.apply 2).pow 2)).map_nhds
    Real.continuous_sqrt.continuousAt).eq_of_const h.unit

/-! ### The high quantities and their derivatives -/

def leaf : Pt →L[ℝ] Pt := LinearMap.toContinuousLinearMap {
  toFun := fun z => over z 0 0
  map_add' := by
    intro z p
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      fin_cases i <;> first | rfl | exact (zero_add _).symm
  map_smul' := by
    intro a z
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      fin_cases i <;> first | rfl | exact (mul_zero _).symm
}

lemma leaf_stem (d : ℝ × ℝ) : leaf (stem d) = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    fin_cases i <;> rfl

lemma over_eq (z : Pt) (r p) : over z r p = leaf z + stem (r, p) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    fin_cases i <;> first | exact (add_zero _).symm | exact (zero_add _).symm

lemma over_sub (z : Pt) (r p) : z - over z r p = stem (z.1 2 - r, z.2 1 - p) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    fin_cases i <;> first | rfl | exact sub_self _

lemma leaf_radial (z : Pt) :
    leaf (Track.radialVec z) = Track.radialVec (over z 3 0) := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

namespace Window
variable (w : Window) (t : ℝ)

def graph := w.G (w.flat t)
def foot := over (w.Z t) (w.graph t 0) (w.graph t 1)

-- Scaled missing radial data, and the graph action at angular data of Z.

def X := w.D t * ((w.Z t).1 2 - w.graph t 0)
def Yd := w.D t * ((w.Z t).2 1 - w.graph t 1)
def I := w.D t * w.graph t 2

lemma lift_gap : w.D t • (w.Z t - w.foot t) = stem (w.X t, w.Yd t) := by
  rw [foot, over_sub, ← map_smul]; rfl

def kick := w.p.kick t (w.D t)
def β := fderiv ℝ J (w.Z t) (w.kick t)
def dZ := w.kick t - w.β t • Track.radialVec (w.Z t)
def dg := fderiv ℝ w.G (w.flat t)

-- Raw derivative of the graph.

def graphV := w.dg t (leaf (w.dZ t))
def fiber := vec3 0 (w.graph t 1) (w.graph t 2)

-- Effective: includes product-rule correction for the momentum-like components.

def applied := w.graphV t + w.β t • w.fiber t

def dX := w.β t * w.X t + w.D t * ((w.kick t).1 2 - w.applied t 0)
def dY := w.D t * ((w.kick t).2 1 - w.applied t 1)
def dI := w.D t * w.applied t 2

lemma derivs (hp : 0 < w.D t)
    (dv : HasDerivAt w.p.phase (w.p.velocity t) t)
    (hj : DifferentiableAt ℝ J (w.Z t)) (hg : DifferentiableAt ℝ w.G (w.flat t)) :
    HasDerivAt w.X (w.dX t) t ∧ HasDerivAt w.Yd (w.dY t) t ∧ HasDerivAt w.I (w.dI t) t := by
  obtain ⟨d, z⟩ := w.p.log_view t dv J J_trim hp hj
  change HasDerivAt w.D (w.D t * w.β t) t at d
  change HasDerivAt w.Z (w.dZ t) t at z
  have df : HasDerivAt w.flat (leaf (w.dZ t)) t := by
    unfold flat
    simp only [over_eq]
    exact (leaf.hasFDerivAt.comp_hasDerivAt t z).add_const _
  have g : HasDerivAt w.graph (w.graphV t) t := hg.hasFDerivAt.comp_hasDerivAt t df
  replace g := hasDerivAt_pi.mp g
  refine ⟨?_, ?_, ?_⟩
  · convert d.mul ((hasDerivAt_pi.mp z.fst 2).sub (g 0)) using 1 <;> try rfl
    simp [dX, applied, fiber, X, dZ, Track.radialVec]
    ring
  · convert d.mul ((hasDerivAt_pi.mp z.snd 1).sub (g 1)) using 1 <;> try rfl
    simp [dY, applied, fiber, dZ, Track.radialVec]
    ring
  convert d.mul (g 2) using 1 <;> try rfl
  simp [dI, applied, fiber]
  ring

-- At the foot.

def vf := flow (polar w.g) (w.foot t)
def vfRad := vec3 ((w.vf t).1 2) ((w.vf t).2 1) 0
def drift := w.dg t (leaf (w.vf t)) - w.vfRad t
def euler := w.dg t (Track.radialVec (w.flat t)) - w.fiber t

def lin := stem (3*ℓ*w.Yd t, ℓ/3*w.X t)

-- Weighted errors: in approximating normalized phase velocity at Z
-- by massless flow at foot plus the linearization; and in following
-- the missing components of the graph "as if invariant".

def miss := w.D t • (w.kick t - w.vf t) - w.lin t
def loss := w.D t • (w.applied t - w.vfRad t)

lemma loss_eq :
    w.loss t = w.dg t (leaf (w.miss t)) +
      w.D t • (w.drift t - w.β t • w.euler t) := by
  simp only [loss, miss, lin, applied, graphV, dZ, euler, drift, flat, map_sub, map_smul,
    leaf_stem, sub_zero, leaf_radial, smul_sub, smul_add]
  abel

lemma dX_eq : w.dX t - 3*ℓ*w.Yd t =
    w.β t * w.X t + (w.miss t).1 2 - w.loss t 0 := by
  have e : (w.lin t).1 2 = 3*ℓ*w.Yd t := rfl
  simp [dX, miss, loss, e, vfRad]
  ring

lemma dY_eq : w.dY t - ℓ/3*w.X t = (w.miss t).2 1 - w.loss t 1 := by
  have e : (w.lin t).2 1 = ℓ/3*w.X t := rfl
  simp [dY, miss, loss, e, vfRad]
  ring

lemma dI_eq : w.dI t = w.loss t 2 := by simp [dI, loss, vfRad]

def S := 1 + |w.X t| + |w.Yd t|

end Window

/-! ### Apply the comparison -/

namespace SkySpot
variable [BLTheory] [CurvatureAPI] (h : SkySpot w t)
include h

lemma fast : Fast w.p t w.μ w.B := by
  obtain ⟨a, z, o⟩ := h.peak
  have hc := h.cartesian
  refine ⟨hc.Bpos, hc.Upos, hc.mass, hc.small, ?_, ?_, ?_,
    ⟨_, o.near_field, healthy_schwarz o.center.dom o.center.outer⟩, ?_⟩
  · filter_upwards [h.lift] with _ l
    change polVel w.y w.v t 0 = w.v t 0
    rw [← pol_time (w.y t) (polVel _ _ _), l.vel_eq]
  · filter_upwards [hc.metric, hc.runs, h.lift] with _ m v l using l.motion m v
  · filter_upwards [hc.metric, h.lift] with _ m l using l.metric m
  · change ‖fderiv ℝ (polar w.g) (w.Z t).1‖ ≲ _
    ugrow [limited o.near_field_deriv, h.big]

lemma derivs :
    Ev (HasDerivAt w.X (w.dX t) t ∧ HasDerivAt w.Yd (w.dY t) t ∧ HasDerivAt w.I (w.dI t) t) := by
  filter_upwards [h.pos, h.fast.phase_deriv, h.dom, h.unit, h.highAt] with _ p d m u g
  exact w.derivs t p d ((J_cd m (by rw [u]; norm_num)).differentiableAt (by decide)) g.diff

lemma kick_gap :
    w.D t * ‖w.kick t - flow (polar w.g) (w.Z t)‖ ≺ 1 := by
  have e : ‖w.kick t - flow (polar w.g) (w.Z t)‖ ≲ w.μ * w.B / (w.U t)^2 :=
    h.fast.kick_gap h.pos h.scale
  ugrow [e, h.mass, h.fastU, h.big, h.scale]

lemma huge : 1 ≺ w.D t := by ugrow [h.fastU, h.big, h.scale]

lemma beta : w.β t ≺ 1 := by
  obtain ⟨a, z, o⟩ := h.peak
  have k : Near (𝓝 (flow schwarz z)) (w.kick t) :=
    shadow o.near_flow (by ugrow [h.kick_gap, h.huge])
  have n := o.near_dJ.clm_apply k
  rw [o.center.drift_zero] at n
  exact near_zero_iff.mp n

lemma graph : Near (𝓝 (vec3 3 0 1)) (w.graph t) := by
  apply shadow (.const _)
  have e : Ev (‖w.graph t - vec3 3 0 1‖ ≤ w.ε) := by
    filter_upwards [h.peak_flat, h.highAt] with _ p g
    rw [← p.unit]; exact g.close
  ugrow [e, h.tiny]

lemma dx : (w.Z t).1 2 - w.graph t 0 ≺ 1 :=
  near_zero_iff.mp (by
    have q := h.nearR.sub (h.graph.apply 0)
    rwa [vec3_0, sub_self] at q)

lemma dy : (w.Z t).2 1 - w.graph t 1 ≺ 1 :=
  near_zero_iff.mp (by
    have q := h.nearP.sub (h.graph.apply 1)
    rwa [vec3_1, sub_self] at q)

lemma X : w.X t ≺ w.D t := by unfold Window.X; ugrow [h.dx, h.huge]
lemma Y : w.Yd t ≺ w.D t := by unfold Window.Yd; ugrow [h.dy, h.huge]

lemma foot {a : Hy Slide} {z : Pt} (o : OnPeak w (w.Z t) a z) :
    OnPeak w (w.foot t) a z := by
  refine ⟨o.toExperiment, o.center, shadow o.near ?_, h.highAt.mono fun q => q.position⟩
  simp only [sub_sub_sub_cancel_right]
  conv => enter [1, _]; rw [norm_sub_rev, Window.foot, over_sub]
  vgrow [h.dx, h.dy]

lemma dg : ‖w.dg t‖ ≲ 1 := by
  obtain ⟨a, z, o⟩ := h.peak
  have q : Near (𝓝 z) (w.flat t - a.lift) := by
    apply shadow o.near
    simp only [sub_sub_sub_cancel_right]
    conv => enter [1, _]; rw [norm_sub_rev, Window.flat, over_sub]
    have e := h.nearR.sub (.const 3)
    rw [sub_self] at e
    vgrow [near_zero_iff.mp e, near_zero_iff.mp h.nearP]
  unfold Window.dg
  vgrow! [near_round q o.center, h.highAt.mono (fun q => q.first), h.tiny]

lemma drift : ‖w.drift t‖ ≲ w.L⁻¹ := by
  have e : Ev (‖w.drift t‖ ≤ w.L⁻¹) := h.highAt.mono fun q => q.drift
  ugrow [e]

lemma euler : ‖w.euler t‖ ≲ w.L⁻¹ := by
  have e : Ev (‖w.euler t‖ ≤ w.L⁻¹) := h.highAt.mono fun q => q.euler
  ugrow [e]

omit h [BLTheory] [CurvatureAPI] in
lemma gap : w.D t * ‖w.Z t - w.foot t‖ ≲ w.S t := by
  have e : Ev (w.D t • (w.Z t - w.foot t) = stem (w.X t, w.Yd t)) :=
    .of_forall (w.lift_gap t)
  unfold Window.S
  vgrow [e]

lemma miss : ‖w.miss t‖ ≺ w.S t := by
  obtain ⟨a, z, o⟩ := h.peak
  have e : Ev (w.miss t =
      w.D t • (w.kick t - flow (polar w.g) (w.Z t)) +
      w.D t • (flow (polar w.g) (w.Z t) - flow (polar w.g) (w.foot t) -
        fderiv ℝ (flow schwarz) z (w.Z t - w.foot t))) := by
    apply Ev.of_forall; intro
    rw [← smul_add, ← add_sub_assoc, sub_add_sub_cancel, smul_sub, ← map_smul,
      Window.lift_gap, o.center.lin]
    rfl
  have hs : Ev (1 ≤ w.S t) := by unfold Window.S; ugrow []
  vgrow [e, h.kick_gap, o.chord (h.foot o), gap (w := w) (t := t), hs]

variable (hu : w.U t ≐ w.bar)
include hu

lemma room : w.D t * w.L⁻¹ ≺ 1 := by
  ugrow [h.scale, hu, h.bar_stop, h.stop, h.good.mono fun g => g.L]

lemma loss : ‖w.loss t‖ ≺ w.S t := by
  have hs : Ev (1 ≤ w.S t) := by unfold Window.S; ugrow []
  simp only [Window.loss_eq]
  vgrow [h.dg, h.miss, h.room hu, h.drift, h.euler, h.beta, hs]

lemma rateX : w.dX t - 3*ℓ*w.Yd t ≺ w.S t := by
  have hx : w.X t ≲ w.S t := by unfold Window.S; ugrow []
  simp only [Window.dX_eq]
  vgrow [h.beta, hx, h.miss, h.loss hu]

lemma rateY : w.dY t - ℓ/3*w.X t ≺ w.S t := by
  simp only [Window.dY_eq]
  vgrow [h.miss, h.loss hu]

lemma rateI : w.dI t ≺ w.S t := by
  simp only [Window.dI_eq]
  vgrow [h.loss hu]

end SkySpot

/-! ### Decay -/

def soft (x : ℝ) := Real.sqrt (1 + x^2)

lemma d_soft {f : ℝ → ℝ} {a t} (h : HasDerivAt f a t) :
    HasDerivAt (fun t => soft (f t)) (f t / soft (f t) * a) t := by
  convert ((h.pow 2).const_add 1).sqrt (by dsimp; positivity) using 1
  <;> try rfl
  simp [soft]
  ring

namespace Window
variable (w : Window) (t : ℝ)

def stable := w.X t - 3 * w.Yd t
def unstable := w.X t + 3 * w.Yd t
def ds := w.dX t - 3 * w.dY t
def du := w.dX t + 3 * w.dY t

/-- The high energy branch. -/
def sky := 0.1 * (w.I t + soft (w.stable t) - soft (w.unstable t))

def rate := 0.1 * (w.dI t +
  (w.stable t / soft (w.stable t)) * w.ds t -
  (w.unstable t / soft (w.unstable t)) * w.du t)

def dissip := 0.1 * ℓ *
  (w.stable t ^ 2 / soft (w.stable t) + w.unstable t ^ 2 / soft (w.unstable t))

end Window

lemma dissip_nonneg : Ev (0 ≤ w.dissip t) := by
  unfold Window.dissip soft
  ugrow [ℓ_pos]

lemma dissip_control : w.S t ≲ 1 + w.dissip t := by
  unfold Window.S Window.dissip Window.stable Window.unstable soft
  ugrow [ℓ_pos]

namespace SkySpot
variable [BLTheory] [CurvatureAPI] (h : SkySpot w t)
include h

lemma sky_near : Near (𝓝 0.3) (w.sky t / w.P t) := by
  have hi : w.I t - w.D t ≺ w.D t := by
    have n := (h.graph.apply 2).sub (.const 1)
    rw [vec3_2, sub_self] at n
    unfold Window.I
    conv => enter [1, _]; rw [← mul_sub_one]
    ugrow [near_zero_iff.mp n, h.huge]
  have e : w.sky t - 0.1 * w.D t ≺ w.D t := by
    unfold Window.sky Window.stable Window.unstable soft
    conv => enter [1, _]; rw [← mul_sub, sub_right_comm, add_sub_right_comm]
    ugrow [hi, h.X, h.Y, h.huge]
  rw [show (0.3:ℝ) = 0.1 * 3 by norm_num]
  refine shadow ((Near.const _).mul h.nearD) ?_
  simp only [Real.norm_eq_abs]
  simp only [← mul_div_assoc, ← sub_div]
  ugrow [e, h.scale, h.Psize]

lemma sky_value : Ev (0.299 < w.sky t / w.P t ∧ w.sky t / w.P t < 0.301) :=
  h.sky_near.mem (Ioo_mem_nhds (by norm_num) (by norm_num))

lemma sky_deriv : Ev (HasDerivAt w.sky (w.rate t) t) := by
  filter_upwards [h.derivs] with _ d
  obtain ⟨x, y, i⟩ := d
  exact ((i.add (d_soft (x.sub (y.const_mul 3)))).sub
    (d_soft (x.add (y.const_mul 3)))).const_mul _

lemma decay (hu : w.U t ≐ w.bar) : w.rate t + w.dissip t ≺ w.S t := by
  have s : w.ds t + ℓ * w.stable t ≺ w.S t := by
    have e : Ev (w.ds t + ℓ * w.stable t =
        (w.dX t - 3*ℓ*w.Yd t) - 3 * (w.dY t - ℓ/3*w.X t)) :=
      by apply Ev.of_forall; intro; rw [Window.ds, Window.stable]; ring
    ugrow [e, h.rateX hu, h.rateY hu]
  have u : w.du t - ℓ * w.unstable t ≺ w.S t := by
    have e : Ev (w.du t - ℓ * w.unstable t =
        (w.dX t - 3*ℓ*w.Yd t) + 3 * (w.dY t - ℓ/3*w.X t)) :=
      by apply Ev.of_forall; intro; rw [Window.du, Window.unstable]; ring
    ugrow [e, h.rateX hu, h.rateY hu]
  have e : Ev (w.rate t + w.dissip t = 0.1 * (w.dI t +
      (w.stable t / soft (w.stable t)) * (w.ds t + ℓ * w.stable t) -
      (w.unstable t / soft (w.unstable t)) * (w.du t - ℓ * w.unstable t))) :=
    by apply Ev.of_forall; intro; rw [Window.rate, Window.dissip]; ring
  unfold soft at e
  ugrow [e, h.rateI hu, s, u]

lemma ok : Ev (w.HighOK t w.sky) := by
  refine ev_and.mpr ⟨h.fenceP (by norm_num) h.sky_value h.sky_deriv (fun hu => ?_),
    h.sky_value⟩
  ugrow [hu, h.upos, h.bar, h.decay hu, dissip_nonneg (w := w) (t := t),
    dissip_control (w := w) (t := t)]

end SkySpot

theorem no_experiment [BLTheory] [CurvatureAPI] (h : Experiment w) : False :=
  h.refute w.sky (fun _ p hi => SkySpot.ok ⟨p, hi⟩)

/-! ### Return to real tolerances -/

def Sure (g : Field4) :=
  (∀ x ∈ RingSet, IsMetricAt 1 g x) ∧ NoCapture g RingSet (fun x => x 0)

theorem criterion [BLTheory] [CurvatureAPI] :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ s η g, Whirls ε s η g → Sure g := by
  refine eventually_iff_near.mpr fun ε he => ev_forall.mpr fun s => ev_forall.mpr fun η =>
    ev_forall.mpr fun g => ev_imp.mpr fun h => ?_
  have setup : Setting ε s g :=
    ⟨h.mono fun q => q.size.1.trans_le q.size.2.1, near_zero_iff.mp he,
      h.mono fun q => q.world⟩
  refine ev_and.mpr ⟨ev_forall.mpr fun x => ev_imp.mpr fun hx => setup.metric hx, ?_⟩
  by_contra hc
  have k : Ev (∃ w : Window, w.Good ∧ w.ε = ε) := by
    filter_upwards [h, setup.clock, ev_not.mpr hc] with _ h k hc using h.window k hc
  obtain ⟨w, hw⟩ := ev_exists.mp k
  obtain ⟨h1, h2⟩ := ev_and.mp hw
  exact no_experiment ⟨h1, by ugrow [setup.tiny, h2]⟩

theorem sure_pre [Request] [Design] [Block] [Ext.Cask] [WhirlsAPI] [BLTheory] [CurvatureAPI] :
    Ev (Sure Ext.Cask.g) := by
  obtain ⟨ε, hε, e⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (criterion.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [WhirlsAPI.whirls ε hε] with _ ⟨_, _, q⟩ using e _ _ _ q

end

/-!
# Photon ring stability: transfer to the arena

A diagonal gate keeps the no-capture conclusion itself; in particular
no transfer of hypotheses like stationarity or of an invariant graph
is necessary here. Then change from the cask chart to the macroscopic
arena chart.
-/

section
open Ultra Coord Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Ax hiding polar
open Align
open Ext (Cask PortraitCaskAPI HarborClock)

variable [Request] [Design]

class Guiding [Scene] [Cask] : Prop where
  sure : Ev (Sure Cask.g)

section
open scoped DiagGate
attribute [local instance] Cask.diag

@[diag_gate]
theorem guiding_gate [Blocks] [∀ [ADS.Track], Cask] [∀ [ADS.Track], WhirlsAPI]
    [CurvatureAPI] [Kerr.BLTheory] :
    DiagGate Guiding :=
  (DiagGate.transfer (F := Sure Cask.g) sure_pre).mono fun h => ⟨h⟩

end

section
variable [Moment]

def zoom (p : V 4) := m⁻¹ • p
def macroRing := {p : V 4 | |srad p / m - 3| ≤ 0.09}

lemma zoom_radius (p : V 4) : srad (zoom p) = srad p / m := by
  rw [zoom, srad, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr m_pos), srad, div_eq_inv_mul]

lemma zoom_ring {p : V 4} (hp : p ∈ macroRing) : zoom p ∈ RingSet := by
  change |srad (zoom p) - 3| ≤ _
  rw [zoom_radius]
  exact hp

lemma zoom_core (g : Field4) (p : V 4) :
    corePhysical g (zoom p) = Canvas.phys 1 g p := by
  have e := Canvas.phys_dilate 1 m_pos g
  rw [one_mul] at e
  rw [corePhysical, e, Canvas.dilate, zoom, smul_inv_smul₀ m_pos.ne']

lemma zoom_cd : ContDiff ℝ 2 zoom := contDiff_id.const_smul _

lemma zoom_jac (p : V 4) : jacmat zoom p = m⁻¹ • 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have d : HasFDerivAt zoom (m⁻¹ • ContinuousLinearMap.id ℝ (V 4)) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).const_smul m⁻¹
  rw [jacmat_mulVec, d.fderiv, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

def port (f : HarborClock) (τ : ℝ) : V 4 → V 4 := f.cap ∘ shiftT τ
def belt := Icc (2.75:ℝ) 3.25

variable {f : HarborClock} (τ : ℝ)

omit [Request] [Design] [Moment] in
lemma port_ring {p : V 4} (hp : p ∈ RingSet) : port f τ p ∈ RingSet := by
  change |srad (f.cap (shiftT τ p)) - 3| ≤ _
  rw [f.srad_cap, srad_shiftT]
  exact hp

omit [Request] [Design] [Moment] in
lemma belt_interior {p : V 4} (hp : p ∈ RingSet) : belt ∈ 𝓝 (srad p) := by
  change |srad p - 3| ≤ _ at hp
  obtain ⟨l, u⟩ := abs_le.mp hp
  exact Icc_mem_nhds (by linarith) (by linarith)

variable (ha : 0 < f.a) (hm : 2*f.mass < 2.75)
include ha hm

omit [Request] [Design] [Moment] in
lemma port_cd {p : V 4} (hp : srad p ∈ belt) :
    ContDiffAt ℝ 2 (port f τ) p ∧ (jacmat (port f τ) p).det ≠ 0 := by
  have e : 2*f.mass < srad (shiftT τ p) := by
    rw [srad_shiftT]; exact hm.trans_le hp.1
  have r : 0 < srad (shiftT τ p) := by
    rw [srad_shiftT]; exact lt_of_lt_of_le (by norm_num) hp.1
  have d := (f.cap_cd e r).of_le (m := 2) (by decide)
  have s : ContDiffAt ℝ 2 (shiftT τ) p := (contDiff_shiftT τ).contDiffAt
  refine ⟨d.comp p s, ?_⟩
  rw [port, jacmat_comp (d.differentiableAt (by decide)) (s.differentiableAt (by decide)),
    jacmat_shiftT, mul_one]
  exact HarborClock.det_cap ha.ne' e r

lemma port_time (D : ℝ) :
    ∃ C : ℝ, ∀ p ∈ macroRing, C ≤ -p 0 → D ≤ port f τ (zoom p) 0 := by
  have hc : ContinuousOn (efLog f.mass) belt := fun r hr =>
    ((efLog_cd (hm.trans_le hr.1)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨m * (D / f.a + B + τ), fun p hp he => ?_⟩
  have e := hB (mem_image_of_mem _ (mem_of_mem_nhds (belt_interior (zoom_ring hp))))
  rw [port, Function.comp_apply, f.cap_time, srad_shiftT, ← div_le_iff₀' ha]
  change _ ≤ -(m⁻¹ * p 0 + τ) - _
  rw [← le_div_iff₀' m_pos, div_eq_inv_mul (-p 0)] at he
  linarith only [e, he]

lemma through_port [CurvatureAPI] {g : Field4} (h : Sure g) {g' : Field4}
    (e : ∀ p, srad p ∈ belt → corePhysical g' p = pullback (port f τ) g p) :
    NoCapture (Canvas.phys 1 g') macroRing (fun p => -p 0) := by
  have m0 : 0 < m⁻¹ := inv_pos.mpr m_pos
  have dz := zoom_cd.differentiable (by decide)
  refine h.2.transfer h.1 (port f τ ∘ zoom) (pow_pos m0 2) ?_ (port_time τ ha hm)
  intro p hp
  have nb := belt_interior (zoom_ring hp)
  obtain ⟨dc, dn⟩ := port_cd τ ha hm (mem_of_mem_nhds nb)
  refine ⟨port_ring τ (zoom_ring hp), dc.comp p zoom_cd.contDiffAt, ?_, ?_⟩
  · rw [jacmat_comp (dc.differentiableAt (by decide)) (dz p), Matrix.det_mul,
      zoom_jac, Matrix.det_smul, Matrix.det_one, mul_one]
    exact mul_ne_zero dn (pow_ne_zero _ m0.ne')
  · have hn : ContinuousAt (fun p => srad (zoom p)) p :=
      ((continuous_rad.comp continuous_sp).comp zoom_cd.continuous).continuousAt
    filter_upwards [hn nb] with q hq
    rw [pullback_comp ((port_cd τ ha hm hq).1.differentiableAt (by decide)) (dz q),
      pullback, ← e _ hq, zoom_core, zoom_jac, pull_smul, pull_one]
    rfl

end

theorem stableAPI [Scene] [Portraits] [Arenas] [Cask] [Guiding]
    [ArenaPortraitAPI] [PortraitCaskAPI] [CurvatureAPI] :
    StableAPI := by
  have e : Ev (h ^ 2 * d ^ (-(S 330 : ℝ)) ≤ 0.1) := by price []
  constructor
  filter_upwards [Guiding.sure, PortraitCaskAPI.overlap, ArenaPortraitAPI.near, e]
    with _ hs ⟨f, τ, hf, overlap⟩ same he
  have hm := (abs_le.mp (hf.mass.trans he)).2
  refine through_port τ hf.a_pos (by linarith only [hm]) hs (fun p hp => ?_)
  have h10 := hp.2.trans (by norm_num : (3.25:ℝ) ≤ 10)
  exact (same _ h10).self_of_nhds.trans (overlap _ hp.1 hp.2)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sky.Photon.stableAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon
