module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Lib.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Kruskal continuation

The normal coordinates in the bolt tube are u and v. To continue,
use the null coordinates
```
  α = v + i u,  ρ/α = v − i u
```
with α a fixed small positive number. In the EF-type coframe,
the tangent components of u and v are regular right through ρ=0.
No choice of branch is involved; analytically vary α from its value
on the real tube to verify agreement with the exterior metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Horizon

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Lib
open scoped ComplexConjugate
open Complex (I)

variable {a : ℝ} {p y : V 4}

def d (p : V 4) := srad p - 2
def u (z : ℂ) (p : V 4) := (z - d p / z) / (2*I)
def v (z : ℂ) (p : V 4) := (z + d p / z) / 2

def pair (s : ℂ) (x : Z 3) : Z 4 := Fin.cons s x
def pt (z : ℂ) (p : V 4) :=
  pair (u z p) ((1 + v z p) • emb (unitDir p))

def den (p w : V 4) (z : ℂ) := (dr p ⬝ᵥ w : ℝ)/(2*z)
def offset (A : ℝ) (w : V 4) := I * (A * w 0 : ℝ) / 4
def dnB (B : ℝ) (p w : V 4) := dn p w + (B * w 0) • b p

def tangent (z : ℂ) (A B : ℝ) (p w : V 4) :=
  pair (I * den p w z - v z p * offset A w)
    ((den p w z + u z p * offset A w) • emb (unitDir p) +
      (1 + v z p) • emb (dnB B p w))

def jac (z : ℂ) (A B : ℝ) (p : V 4) : CM₄ :=
  .of fun i j => tangent z A B p (Pi.single j 1) i

def plane (A B : ℝ) (p : V 4) := coframe A B p (-2 / d p) 0

/-! ## Independence of time -/

lemma d_shift (p : V 4) (t : ℝ) : d (shiftT t p) = d p := by simp [d, srad_shiftT]

lemma udir_shift (p : V 4) (t : ℝ) :
    unitDir (shiftT t p) = unitDir p := by simp [unitDir, shiftT]

lemma pt_shift (z : ℂ) (p : V 4) (t : ℝ) : pt z (shiftT t p) = pt z p := by
  simp only [pt, u, v, d_shift, udir_shift]

lemma dr_shift (p : V 4) (t : ℝ) : dr (shiftT t p) = dr p := by
  simp [dr, srad_shiftT]

lemma dn_shift (hp : 0 < srad p) (w : V 4) (t : ℝ) :
    dn (shiftT t p) w = dn p w := by
  rw [dn_eq (by rwa [srad_shiftT]), dn_eq hp, srad_shiftT, dr_shift, udir_shift]

lemma jac_shift (z : ℂ) (A B : ℝ) (hp : 0 < srad p) (t : ℝ) :
    jac z A B (shiftT t p) = jac z A B p := by
  simp only [jac, tangent, u, v, d_shift, dnB, dn_shift hp, b, udir_shift, den, dr_shift]

lemma plane_shift (A B : ℝ) (p : V 4) (t : ℝ) : plane A B (shiftT t p) = plane A B p := by
  rw [plane, d_shift, coframe_shift]; rfl

/-! ## On the real tube -/

def path (p : V 4) (z : ℂ) := √(d p) * Complex.exp (z * I)
def node (p : V 4) := path p (p 0 / 4 : ℝ)

lemma d_pos (hp : p ∈ overlap) : 0 < d p := sub_pos.mpr hp.1

lemma path_ne (hp : p ∈ overlap) (z : ℂ) : path p z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (d_pos hp)).ne')
    (Complex.exp_ne_zero _)

lemma node_ne (hp : p ∈ overlap) : node p ≠ 0 := path_ne hp _

lemma node_eq (hp : p ∈ overlap) :
    node p = height (whirl p) + I * whirl p 0 := by
  rw [node, path, Complex.exp_mul_I, height_whirl hp]
  rw [whirl_eq, point, tx_zero, d, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

lemma node_star (hp : p ∈ overlap) :
    d p / node p = height (whirl p) - I * whirl p 0 := by
  rw [div_eq_iff (node_ne hp), node_eq hp, d, ← rho_whirl hp, rho_eq]
  push_cast
  rw [mul_comm (_ - _) _, ← sq_sub_sq, mul_pow, Complex.I_sq]; ring

lemma u_node (hp : p ∈ overlap) : u (node p) p = whirl p 0 := by
  rw [u, node_star hp, node_eq hp, div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  ring

lemma v_node (hp : p ∈ overlap) : v (node p) p = height (whirl p) := by
  rw [v, node_star hp, node_eq hp]; ring

lemma emb_tx (s : ℝ) (x : V 3) : emb (tx s x) = pair s (emb x) := by
  funext i; fin_cases i <;> rfl

lemma pt_node (hp : p ∈ overlap) : pt (node p) p = emb (whirl p) := by
  conv_rhs =>
    rw [← point_self (whirl p), unitDir_whirl hp, point, emb_tx, map_smul]
  rw [pt, u_node hp, v_node hp, ← Complex.coe_smul, Complex.ofReal_add, Complex.ofReal_one]

lemma jac_duv (hp : p ∈ overlap) (t : V 4) :
    let x := jacmat whirl p *ᵥ t
    let y := whirl p
    let r := (dr p ⬝ᵥ t) / (2*d p)
    x 0 = y 0 * r + height y * (t 0 / 4) ∧
      dr y ⬝ᵥ x = height y * r - y 0 * (t 0 / 4) := by
  have hr := (plane_link hp t).radial
  have ha := (plane_link hp t).angular
  simp only [radialForm, angularForm, add_dotProduct, sub_dotProduct,
    smul_dotProduct, dt_dotProduct, smul_eq_mul] at hr ha
  have hn : whirl p 0 ^ 2 + height (whirl p) ^ 2 = d p := rho_whirl hp
  rw [show srad p - 2 = d p from rfl] at ha
  have := (d_pos hp).ne'
  dsimp only
  constructor
  · field_simp
    rarith [hn * ((jacmat whirl p *ᵥ t) 0), hr * (whirl p 0), ha * (height (whirl p))]
  · field_simp
    rarith [hn * (dr (whirl p) ⬝ᵥ (jacmat whirl p *ᵥ t)), hr * (height (whirl p)),
      ha * (whirl p 0)]

lemma recon (hp : 0 < srad p) (t : V 4) :
    emb t = pair (t 0) (((dr p ⬝ᵥ t : ℝ) : ℂ) • emb (unitDir p) +
      (1 + (height p : ℂ)) • emb (dn p t)) := by
  rw [height, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel,
    Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add,
    dn_eq hp, smul_inv_smul₀ hp.ne', add_sub_cancel, ← emb_tx, tx_sp]

lemma recon2 (hp : 0 < srad p) (t t' : V 4) (c : ℂ) (ht' : dn p t' = 0) :
    emb t + c • emb t' = pair (t 0 + c * t' 0)
      (((dr p ⬝ᵥ t : ℝ) + c * (dr p ⬝ᵥ t' : ℝ)) • emb (unitDir p) +
        (1 + (height p : ℂ)) • emb (dn p t)) := by
  rw [recon hp t, recon hp t', ht', map_zero, smul_zero, add_zero, add_smul _ (c * _),
    mul_smul, add_right_comm]
  funext i
  fin_cases i <;> rfl

private lemma calc_uv (u v R T : ℂ) :
    let t := T - 4*R
    let c := (-I-1)*t
    let D := R * (v - I*u)
    let F := I*T/4
    u*R + v*(t/4) + c*(v*(1/4)) = I*D - v*F ∧
      v*R - u*(t/4) + c*(-(u*(1/4))) = D + u*F := by
  dsimp only
  constructor
  · ring_nf; rw [Complex.I_sq]; ring
  · ring

lemma jac_tangent (hp : p ∈ overlap) (A B : ℝ) (w : V 4) :
    let t := plane A B p *ᵥ w
    emb (jacmat whirl p *ᵥ t) +
      ((-I-1)*t 0) • emb (jacmat whirl p *ᵥ dt) = tangent (node p) A B p w := by
  intro t
  have tx : dr p ⬝ᵥ t = dr p ⬝ᵥ w := coframe_radial ..
  have dn_t : dn p t = dnB B p w := by
    unfold t plane
    rw [dn_coframe (srad_pos (overlap_sub hp)), zero_mul, add_zero]; rfl
  let R := (dr p ⬝ᵥ w) / (2*d p)
  have t₀ : t 0 = A*w 0 - 4*R := by unfold t plane R; rw [coframe_time]; field_simp; rarith
  have D : den p w (node p) = R * (height (whirl p) - I * whirl p 0) := by
    rw [den, ← node_star hp]
    unfold R; push_cast
    rw [mul_div_assoc', div_mul_eq_mul_div]
    have : (d p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (d_pos hp).ne'
    field_simp
  rw [recon2 (wick_srad (whirl_mem hp)) _ _ _ (by
      rw [(plane_link hp dt).sphere, dn_dt (srad_pos (overlap_sub hp))]),
    tangent, (plane_link hp t).sphere, dn_t, unitDir_whirl hp,
    (jac_duv hp t).1, (jac_duv hp t).2, (jac_duv hp dt).1, (jac_duv hp dt).2, tx,
    dr_dt, zero_div, mul_zero, zero_add, mul_zero, zero_sub, show dt 0 = 1 from rfl,
    D, u_node hp, v_node hp, t₀, offset, show (dr p ⬝ᵥ w) / (2*d p) = R from rfl]
  push_cast
  rw [(calc_uv ..).1, (calc_uv ..).2]

lemma scale_emb (z : ℂ) (w : V 4) :
    scaleD z *ᵥ emb w = emb w + ((z-1)*w 0) • emb dt := by
  funext i
  rw [scaleD, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [emb_apply, dt]
  ring

lemma jac_node (hp : p ∈ overlap) (A B : ℝ) :
    jac (node p) A B p =
      Rank.m.cast (jacmat whirl p) * (scaleD (-I) * Rank.m.cast (plane A B p)) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have e : jac (node p) A B p *ᵥ Pi.single j 1 = tangent (node p) A B p (Pi.single j 1) :=
    funext fun i => by rw [Matrix.mulVec, dotProduct_single, mul_one]; rfl
  rw [e, ← emb_single, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, emb_mv, scale_emb,
    Matrix.mulVec_add, Matrix.mulVec_smul, emb_mv, emb_mv, jac_tangent hp]

lemma imag_scale : imag * scaleD (-I) = 1 := by
  rw [imag, scaleD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

/-! ## Continuation -/

abbrev Tube := Z 4 → CM₄

def expr (W : Tube) (z : ℂ) (A B : ℝ) (p : V 4) : CM₄ :=
  Rank.m.pull (jac z A B p) (W (pt z p))

lemma expr_shift (W : Tube) (z : ℂ) (A B : ℝ) (hp : 0 < srad p) (t : ℝ) :
    expr W z A B (shiftT t p) = expr W z A B p := by
  rw [expr, jac_shift _ _ _ hp, pt_shift]; rfl

lemma cd_pair {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}
    {s : E → ℂ} {f : E → Z 3} (hs : ContDiffAt 𝕜 ω s x) (hf : ContDiffAt 𝕜 ω f x) :
    ContDiffAt 𝕜 ω (fun x => pair (s x) (f x)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact hs
  | succ i => exact contDiffAt_pi.mp hf i

variable {W : Tube}

lemma an_expr {z : ℂ} (hz : z ≠ 0) (hw : ContDiffAt ℂ ω W (pt z p)) (A B : ℝ) :
    AnalyticAt ℂ (fun z => expr W z A B p) z := by
  have hu : ContDiffAt ℂ ω (fun z => u z p) z :=
    (contDiffAt_id.sub (contDiffAt_const.div contDiffAt_id hz)).div_const _
  have hv : ContDiffAt ℂ ω (fun z => v z p) z :=
    (contDiffAt_id.add (contDiffAt_const.div contDiffAt_id hz)).div_const _
  have hj : ContDiffAt ℂ ω (fun z => jac z A B p) z := by
    have ht (w : V 4) : ContDiffAt ℂ ω (fun z => tangent z A B p w) z := by
      have hd : ContDiffAt ℂ ω (den p w) z :=
        contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
          (mul_ne_zero (by norm_num) hz)
      exact cd_pair ((contDiffAt_const.mul hd).sub (hv.mul contDiffAt_const))
        (((hd.add (hu.mul contDiffAt_const)).smul contDiffAt_const).add
          ((contDiffAt_const.add hv).smul contDiffAt_const))
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mp (ht (Pi.single j 1)) i
  have hp : ContDiffAt ℂ ω (fun z => pt z p) z :=
    cd_pair hu ((contDiffAt_const.add hv).smul contDiffAt_const)
  exact (Rank.m.contDiff_pull.contDiffAt.comp
    (f := fun z => (jac z A B p, W (pt z p))) z
    (hj.prodMk (hw.comp (f := fun z => pt z p) z hp))).analyticAt

variable {α : ℝ}

def Small (α : ℝ) := α ∈ Set.Ioc (0:ℝ) 0.1

def collar (α : ℝ) : Set (V 4) := {p | |d p| < α^2}

lemma open_collar : IsOpen (collar α) :=
  isOpen_lt (continuous_srad.sub continuous_const).abs continuous_const

lemma Small.bound (h : Small α) : α^2 ≤ 0.01 := by
  nlinarith [h.1, h.2]

lemma collar_bounds (h : Small α) (hp : p ∈ collar α) :
    srad p ∈ Set.Ioo (1.99:ℝ) 2.01 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (show |d p| < α^2 from hp)
  unfold d at *
  constructor <;> linarith [h.bound]

lemma collar_pos (h : Small α) (hp : p ∈ collar α) : 0 < srad p :=
  lt_trans (by norm_num) (collar_bounds h hp).1

def Fits (α : ℝ) (w : V 4 → CM₄) (W : Tube) : Prop :=
  (∀ y, rho y ≤ α^2 → W (emb y) = w y) ∧
  ∀ p ∈ collar α, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ α → |d p| ≤ α * ‖z‖ →
    ContDiffAt ℂ ω W (pt z p)

lemma Fits.pt_cd {w : V 4 → CM₄} (h : Small α) (hw : Fits α w W)
    (hp : p ∈ collar α) :
    ContDiffAt ℂ ω W (pt α p) := by
  have e : ‖(α : ℂ)‖ = α := by simp [abs_of_pos h.1]
  exact hw.2 p hp _ (Complex.ofReal_ne_zero.mpr h.1.ne') e.le
    (by rw [e, ← sq]; exact le_of_lt hp)

variable {f : Pair .m}

lemma expr_node (hl : Linked f) (hw : Fits α f.2 W)
    (hp : p ∈ overlap) (hd : d p < α^2) (A B : ℝ) :
    expr W (node p) A B p =
      Rank.m.cast (Rank.m.pull (plane A B p) (f.1 p)) := by
  rw [expr, jac_node hp, pt_node hp, hw.1 _ (by rw [rho_whirl hp]; exact hd.le),
    Rank.pull_mul]
  rw [show Rank.m.pull (Rank.m.cast (jacmat whirl p)) (f.2 (whirl p)) = _
      from hl p hp, ← Rank.pull_mul, ← mul_assoc, imag_scale, one_mul, Rank.cast_pull]
  rfl

lemma expr_path (hl : Linked f) (hw : Fits α f.2 W)
    (hp : p ∈ overlap) (hd : d p < α^2) (hs : StationaryAt f.1 p)
    (A B t : ℝ) :
    expr W (path p t) A B p =
      Rank.m.cast (Rank.m.pull (plane A B p) (f.1 p)) := by
  let b := 4*t - p 0
  have e : (shiftT b p) 0 / 4 = t := by rw [shiftT, tx_zero]; unfold b; rarith
  have hb : shiftT b p ∈ overlap := by
    change _ ∈ Set.Ioo _ _
    rw [srad_shiftT]; exact hp
  have h := expr_node hl hw hb (by rwa [d_shift]) A B
  rw [expr_shift _ _ _ _ (srad_pos (overlap_sub hp)), node, e, path, d_shift, plane_shift, hs] at h
  exact h

lemma expr_matches (h : Small α) (hl : Linked f) (hw : Fits α f.2 W)
    (hp : p ∈ overlap) (hc : p ∈ collar α) (hs : StationaryAt f.1 p)
    (A B : ℝ) :
    expr W α A B p = Rank.m.cast (Rank.m.pull (plane A B p) (f.1 p)) := by
  have hd : d p < α^2 := lt_of_le_of_lt (le_abs_self _) hc
  let m := √(d p)
  have m0 : 0 < m := Real.sqrt_pos_of_pos (d_pos hp)
  have sq : m^2 = d p := Real.sq_sqrt (d_pos hp).le
  have mle : m ≤ α := (Real.sqrt_lt' h.1 |>.mpr hd).le
  let t := Real.log (α/m)
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div m0).mpr mle)
  have he : m * Real.exp t = α := by
    rw [Real.exp_log (div_pos h.1 m0), mul_div_cancel₀ _ m0.ne']
  let U := Complex.im ⁻¹' Set.Icc (-t) 0
  have han : AnalyticOnNhd ℂ (fun z => expr W (path p z) A B p) U := by
    rintro z ⟨h₁, h₂⟩
    have nm : ‖path p z‖ = m * Real.exp (-z.im) := by
      change ‖(m : ℂ) * _‖ = _
      simp [Complex.norm_exp, abs_of_pos m0]
    have hpath : ContDiffAt ℂ ω (path p) z :=
      contDiffAt_const.mul (contDiffAt_id.mul contDiffAt_const).cexp
    refine (an_expr (path_ne hp z)
      (hw.2 p hc _ (path_ne hp z) ?_ ?_) A B).comp hpath.analyticAt
    · rw [nm, ← he]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le.mp h₁)) m0.le
    · rw [abs_of_pos (d_pos hp), ← sq, nm, pow_two]
      exact mul_le_mul mle
        (le_mul_of_one_le_right m0.le (Real.one_le_exp (neg_nonneg.mpr h₂)))
        m0.le h.1.le
  have hv : Convex ℝ U := (convex_Icc ..).linear_preimage Complex.imCLM.toLinearMap
  have hz : -(t:ℂ) * I ∈ U := by simp [U, ht]
  have e : path p (-(t:ℂ) * I) = α := by
    rw [path, mul_assoc, Complex.I_mul_I, neg_mul_neg, mul_one, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal he
  rw [← e]
  exact along_real han analyticOnNhd_const hv.isPreconnected
    ⟨neg_nonpos.mpr ht, le_rfl⟩ (Filter.Eventually.of_forall (expr_path hl hw hp hd hs A B)) hz

/-! ## Real analytic expression -/

lemma cd_uv (hp : 0 < srad p) (z : ℂ) :
    ContDiffAt ℝ ω (u z) p ∧ ContDiffAt ℝ ω (v z) p := by
  have c : ContDiffAt ℝ ω d p := (contDiffAt_srad hp).sub contDiffAt_const
  have e := (Complex.ofRealCLM.contDiff.contDiffAt.comp p c).div_const z
  exact ⟨(contDiffAt_const.sub e).div_const _, (contDiffAt_const.add e).div_const _⟩

lemma cd_pt (hp : 0 < srad p) (z : ℂ) :
    ContDiffAt ℝ ω (pt z) p :=
  cd_pair (cd_uv hp z).1
    ((contDiffAt_const.add (cd_uv hp z).2).smul
      (emb.contDiff.contDiffAt.comp p (cd_unitDir hp)))

lemma cd_b (hp : 0 < srad p) : ContDiffAt ℝ ω b p := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiffAt_pi.mp (cd_unitDir hp) 1).neg
  · exact contDiffAt_pi.mp (cd_unitDir hp) 0
  · exact contDiffAt_const (c := 0)

lemma cd_den (hp : 0 < srad p) (w : V 4) (z : ℂ) :
    ContDiffAt ℝ ω (fun p => den p w z) p :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp (f := fun p => dr p ⬝ᵥ w) p
    (ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp (contDiffAt_dr hp) i).mul contDiffAt_const)).div_const _

lemma cd_jac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A B : E → ℝ} {p : E → V 4}
    (ha : ContDiffAt ℝ ω A x) (hb : ContDiffAt ℝ ω B x) (hp : ContDiffAt ℝ ω p x)
    (hr : 0 < srad (p x)) (z : ℂ) :
    ContDiffAt ℝ ω (fun x => jac z (A x) (B x) (p x)) x := by
  have ht (w : V 4) : ContDiffAt ℝ ω (fun x => tangent z (A x) (B x) (p x) w) x := by
    have hn := emb.contDiff.contDiffAt.comp x ((cd_unitDir hr).comp x hp)
    have hd := (cd_den hr w z).comp x hp
    have hv := (cd_uv hr z).2.comp x hp
    have hA : ContDiffAt ℝ ω (fun x => offset (A x) w) x :=
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (ha.mul contDiffAt_const))).div_const _
    have hB : ContDiffAt ℝ ω (fun x => dnB (B x) (p x) w) x :=
      ((((cd_unitDir hr).fderiv_right le_top).comp x hp).clm_apply contDiffAt_const).add
        ((hb.mul contDiffAt_const).smul ((cd_b hr).comp x hp))
    exact cd_pair ((contDiffAt_const.mul hd).sub (hv.mul hA))
      (((hd.add (((cd_uv hr z).1.comp x hp).mul hA)).smul hn).add
        ((contDiffAt_const.add hv).smul (emb.contDiff.contDiffAt.comp x hB)))
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mp (ht (Pi.single j 1)) i

lemma cd_expr {w : V 4 → CM₄} (h : Small α) (hw : Fits α w W)
    (hc : p ∈ collar α) (A B : ℝ) :
    ContDiffAt ℝ ω (expr W α A B) p :=
  Rank.m.contDiffAt_pull
    (cd_jac contDiffAt_const contDiffAt_const contDiffAt_id (collar_pos h hc) α)
    (((hw.pt_cd h hc).restrict_scalars ℝ).comp p (cd_pt (collar_pos h hc) α))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Horizon
