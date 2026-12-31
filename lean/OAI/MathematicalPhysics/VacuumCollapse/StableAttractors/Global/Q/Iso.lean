module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Schwarz.FarSchwarzState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Match
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.GeomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalDataJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Isotropic coordinates on Schwarzschild

Reference slice for [V] Q5.
Isotropic coordinates `x = (t, rθ)`; `radius x = r`.

In units of zoom D, use a pair of parameters `p=(m,ℓ)`:
twice mass M scales to `m=M/D` and tortoise picks up
`ℓ=m log D`. Formulas regular through the limit `p=(0,0)`.

We build the coordinate change to exterior coordinates with
these parameters (`iso`) and compute its pullback of the Schwarzschild
metric (`Good.pull`). We don't need to establish a diffeo;
the pointwise pullback identity suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Iso

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

abbrev Params := ℝ × ℝ

variable (p : Params)

def μ (r : ℝ) := p.1 / (4 * r)
def B (r : ℝ) := 1 + μ p r
def C (r : ℝ) := 1 - μ p r
def lapse (r : ℝ) := C p r / B p r
def slope (r : ℝ) := (B p r) ^ 2 / lapse p r
def areal (r : ℝ) := r * (B p r) ^ 2
/-- Tortoise at isotropic radius r, including shift. On slice `t=0`
this gives the exterior coordinate `−u`. -/
def T (r : ℝ) := Schwarz.tort p.1 (areal p r) + p.2
/-- Optical coordinate y as a function of advanced time s. -/
def V (s : ℝ) := (Schwarz.invTort p.1 (s / 2 - p.2))⁻¹

def radius (x : X 4) := len (X.tail x)
def u (x : X 4) := x 0 - T p (radius x)
def adv (x : X 4) := x 0 + T p (radius x)
def y (x : X 4) := V p (adv p x)
/-- Isotropic → exterior coordinates, including scaling of the parameters
when `p = params M D`. -/
def iso (x : X 4) := projectBasic (u p x) (y p x) (Opt.dir x)
def spatial (r : ℝ) := B p r ^ 4 • Mat.one 3
/-- Static metric. -/
def G (x : X 4) := Mat.adm (lapse p (radius x)) 0 (spatial p (radius x))

structure Rad (r : ℝ) : Prop where
  r_pos : 0 < r
  B_pos : 0 < B p r
  C_pos : 0 < C p r

def Valid (s : ℝ) : Prop := Schwarz.Valid p.1 (s / 2 - p.2)

/-- Regular domain for our chart. When `p=(0,0)` this includes
`t=0` at all positive radii (`good_zero`). -/
structure Good (x : X 4) : Prop extends Rad p (radius x) where
  u_neg : u p x < 0
  valid : Valid p (adv p x)

variable {p} {r s : ℝ} {x : X 4}

/-! ## Regularity -/

namespace Rad

variable (h : Rad p r)
include h

lemma lapse_pos : 0 < lapse p r := div_pos h.C_pos h.B_pos

lemma areal_pos : 0 < areal p r := mul_pos h.r_pos (pow_pos h.B_pos _)

lemma areal_sub : areal p r - p.1 = r * (C p r) ^ 2 := by
  unfold areal B C μ
  field_simp [h.r_pos.ne']
  ring

lemma areal_gt : p.1 < areal p r :=
  sub_pos.mp (h.areal_sub.symm ▸ mul_pos h.r_pos (pow_pos h.C_pos _))

lemma areal_lapse : 1 - p.1 / areal p r = lapse p r ^ 2 := by
  rw [sub_div' h.areal_pos.ne', one_mul, h.areal_sub]
  unfold areal lapse
  field_simp [h.r_pos.ne', h.B_pos.ne']

lemma deriv_T : HasDerivAt (T p) (slope p r) r := by
  have d := hasDerivAt_id' r
  have dm := (hasDerivAt_const r p.1).div (d.const_mul 4)
    (mul_ne_zero (by norm_num) h.r_pos.ne')
  have da : HasDerivAt (areal p) (B p r * C p r) r := by
    refine (d.mul ((dm.const_add 1).pow 2)).congr_deriv ?_
    unfold B C μ
    dsimp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one]
    field_simp [h.r_pos.ne']
    ring
  refine (((Schwarz.tort_deriv h.areal_gt).comp r da).add_const p.2).congr_deriv ?_
  rw [h.areal_sub]
  unfold areal slope lapse
  field_simp [h.r_pos.ne', h.B_pos.ne', h.C_pos.ne']

lemma reg_m : CAt ⊤ (fun q => μ q.1 q.2) (p, r) :=
  contDiffAt_fst.fst.div (contDiffAt_const.mul contDiffAt_snd)
    (mul_ne_zero (by norm_num) h.r_pos.ne')

lemma reg_B : CAt ⊤ (fun q => B q.1 q.2) (p, r) :=
  contDiffAt_const.add h.reg_m

lemma reg_C : CAt ⊤ (fun q => C q.1 q.2) (p, r) :=
  contDiffAt_const.sub h.reg_m

lemma reg_lapse : CAt ⊤ (fun q => lapse q.1 q.2) (p, r) :=
  h.reg_C.div h.reg_B h.B_pos.ne'

lemma reg_T : CAt ⊤ (fun q => T q.1 q.2) (p, r) :=
  (CAt.thenPost (contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul (h.reg_B.pow 2)))
    (Schwarz.tort_reg h.areal_gt)).add contDiffAt_fst.snd

lemma local_rad : ∀ᶠ q in 𝓝 (p, r), Rad q.1 q.2 := by
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds h.r_pos),
    h.reg_B.continuousAt.eventually (lt_mem_nhds h.B_pos),
    h.reg_C.continuousAt.eventually (lt_mem_nhds h.C_pos)]
  exact fun _ => Rad.mk

lemma reg_spatial : CAt ⊤ (fun q => spatial q.1 q.2) (p, r) :=
  (h.reg_B.pow 4).smul contDiffAt_const

lemma spatial_pos : (spatial p r).PosDef :=
  Mat.PosDef.one.smul (pow_pos h.B_pos _)

end Rad

namespace Valid

variable (h : Valid p s)
include h

lemma spec : 0 < V p s ∧ p.1 < (V p s)⁻¹ ∧ Schwarz.tort p.1 (V p s)⁻¹ = s / 2 - p.2 := by
  rw [V, inv_pos, inv_inv]
  exact Schwarz.Valid.spec h

lemma deriv_V : HasDerivAt (V p) (- (V p s) ^ 2 * (1 - p.1 * V p s) / 2) s := by
  have hp := (Schwarz.Valid.spec h).1.ne'
  have d := ((hasDerivAt_id' s).div_const 2).sub_const p.2
  have di := (Schwarz.Valid.deriv h).comp s d
  refine (di.inv hp).congr_deriv ?_
  unfold V
  simp only [Function.comp_apply]
  generalize Schwarz.invTort .. = z at hp ⊢
  field_simp

omit h in
private lemma reg_in : CAt ⊤ (fun q => (q.1.1, q.2 / 2 - q.1.2)) (p, s) :=
  contDiffAt_fst.fst.prodMk ((contDiffAt_snd.div_const 2).sub contDiffAt_fst.snd)

lemma reg_V : CAt ⊤ (fun q => V q.1 q.2) (p, s) := by
  have hi := CAt.thenPost (x := (p, s)) reg_in (Schwarz.Valid.local_inv h).1
  exact hi.inv (Schwarz.Valid.spec h).1.ne'

lemma local_valid : ∀ᶠ q in 𝓝 (p, s), Valid q.1 q.2 :=
  reg_in.continuousAt.eventually (Schwarz.Valid.local_inv h).2

end Valid

lemma radius_eq : radius = -ret := by ext; simp [ret, radius]

lemma ret_neg_of_pos (hr : 0 < radius x) : ret x < 0 := neg_lt_zero.mpr hr

lemma reg_radius (hr : 0 < radius x) : CAt ⊤ radius x := by
  rw [radius_eq]
  exact (Opt.contDiffAt_ret (ret_neg_of_pos hr)).neg

namespace Good

variable (h : Good p x)
include h

lemma y_pos : 0 < y p x := h.valid.spec.1

lemma ret_neg : ret x < 0 := ret_neg_of_pos h.r_pos

lemma ret_iso : ret (iso p x) = u p x :=
  Opt.ret_projectBasic h.u_neg (Opt.len_dir h.ret_neg)

lemma uncY_iso : uncY (iso p x) = y p x :=
  Opt.uncY_projectBasic h.u_neg (Opt.len_dir h.ret_neg)

lemma dir_iso : Opt.dir (iso p x) = Opt.dir x :=
  Opt.dir_projectBasic h.u_neg (Opt.len_dir h.ret_neg)

lemma G_temporal : Temporal (G p x) :=
  Mat.temporal_adm h.toRad.lapse_pos 0 h.toRad.spatial_pos

lemma reg_rad : CAt ⊤ (fun q => (q.1, radius q.2)) (p, x) :=
  contDiffAt_fst.prodMk ((reg_radius h.r_pos).comp (f := Prod.snd) (p, x) contDiffAt_snd)

lemma reg_u : CAt ⊤ (fun q => u q.1 q.2) (p, x) :=
  (contDiffAt_pi.mp contDiffAt_snd 0).sub (CAt.thenPost h.reg_rad h.toRad.reg_T)

lemma reg_adv : CAt ⊤ (fun q => (q.1, adv q.1 q.2)) (p, x) :=
  contDiffAt_fst.prodMk
    ((contDiffAt_pi.mp contDiffAt_snd 0).add (CAt.thenPost h.reg_rad h.toRad.reg_T))

lemma reg_y : CAt ⊤ (fun q => y q.1 q.2) (p, x) :=
  CAt.thenPost h.reg_adv h.valid.reg_V

lemma reg_iso : CAt ⊤ (fun q => iso q.1 q.2) (p, x) := by
  have hd := CAt.thenPost (x := (p, x)) (k := ⊤) contDiffAt_snd (Opt.contDiffAt_dir h.ret_neg)
  exact CAt.thenPost (h.reg_u.prodMk (h.reg_y.prodMk hd)) Opt.contDiff_projectBasic.contDiffAt

lemma reg_G : CAt ⊤ (fun q => G q.1 q.2) (p, x) := by
  have hl := CAt.thenPost h.reg_rad h.toRad.reg_lapse
  have hs := CAt.thenPost h.reg_rad h.toRad.reg_spatial
  exact CAt.thenPost (hl.prodMk ((contDiffAt_const (c := 0)).prodMk hs)) (Mat.adm_reg _)

lemma local_good : ∀ᶠ q in 𝓝 (p, x), Good q.1 q.2 := by
  filter_upwards [h.reg_rad.continuousAt.eventually h.toRad.local_rad,
    h.reg_u.continuousAt.eventually (gt_mem_nhds h.u_neg),
    h.reg_adv.continuousAt.eventually h.valid.local_valid]
  exact fun _ => Good.mk

end Good

/-! ## Zero parameter and scaling -/

lemma B_zero (r) : B 0 r = 1 := by simp [B, μ]
lemma C_zero (r) : C 0 r = 1 := by simp [C, μ]
lemma T_zero (r) : T 0 r = r := by simp [T, areal, B_zero]
lemma V_zero (hs : 0 < s) : V 0 s = 2 / s := by
  simp [V, Schwarz.invTort_zero (half_pos hs)]

lemma G_zero (x) : G 0 x = mink 3 := by
  simp [G, mink_eq_adm, lapse, B_zero, C_zero, spatial]

lemma rad_zero (hr : 0 < r) : Rad 0 r := ⟨hr, by simp [B_zero], by simp [C_zero]⟩

lemma valid_zero (hs : 0 < s) : Valid 0 s := by
  simpa [Valid] using Schwarz.valid_zero (half_pos hs)

@[simp] lemma radius_cons (t : ℝ) (x : X 3) : radius (X.cons t x) = len x := by simp [radius]

lemma good_zero {x : X 3} (hx : 0 < len x) : Good 0 (X.cons 0 x) :=
  ⟨rad_zero (by simpa), by simpa [u, T_zero], valid_zero (by simpa [adv, T_zero])⟩

def params (M D : ℝ) : Params := (M / D, M / D * Real.log D)

lemma params_mul {D : ℝ} (hd : D ≠ 0) (M : ℝ) : D * (params M D).1 = M :=
  mul_div_cancel₀ M hd

lemma T_mul {D : ℝ} (hd : 0 < D) (M : ℝ) (hr : Rad (params M D) r) :
    T (M, 0) (D * r) = D * T (params M D) r := by
  have b : B (M, 0) (D * r) = B (params M D) r := by
    simp only [B, μ, params]
    rw [← div_mul_eq_div_div, mul_left_comm 4 D]
  have e : areal (M, 0) (D * r) = D * areal (params M D) r := by rw [areal, areal, b, mul_assoc]
  have t := Schwarz.tort_scale hd hr.areal_gt
  rw [params_mul hd.ne'] at t
  simp only [T, e, t, add_zero]
  rfl

lemma V_mul {D : ℝ} (hd : 0 < D) (M : ℝ) (hv : Valid (params M D) s) :
    D * V (M, 0) (D * s) = V (params M D) s := by
  have t := (Schwarz.Valid.scale hv hd).2
  rw [params_mul hd.ne', show s / 2 - (params M D).2 + (params M D).1 * Real.log D = s / 2
    from sub_add_cancel .., ← mul_div_assoc] at t
  simp only [V, sub_zero, t]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

namespace Good
variable (h : Good p x)
include h

/-! ## Relation with conformal radius -/

lemma tort_eq :
    Schwarz.tort p.1 (areal p (radius x)) =
      Schwarz.tort p.1 (y p x)⁻¹ - u p x / 2 := by
  rw [y, h.valid.spec.2.2]
  unfold u adv T
  ring

lemma R_eq :
    Schwarz.Ok (p.1, u p x, y p x) ∧
    Schwarz.R (p.1, u p x, y p x) = y p x * areal p (radius x) := by
  have hy : p.1 < (y p x)⁻¹ := h.valid.spec.2.1
  have hm := mul_lt_mul_of_pos_left hy h.y_pos
  rw [mul_inv_cancel₀ h.y_pos.ne'] at hm
  have t := Schwarz.tort_scale h.y_pos hy
  rw [mul_inv_cancel₀ h.y_pos.ne'] at t
  simp only [Schwarz.R, Schwarz.goal, Schwarz.a]
  have hr := mul_pos h.y_pos h.toRad.areal_pos
  have ha := mul_lt_mul_of_pos_left h.toRad.areal_gt h.y_pos
  have he : Schwarz.tort (p.1 * y p x) (y p x * areal p (radius x)) =
      Schwarz.tort (p.1 * y p x) 1 - u p x * y p x / 2 := by
    rw [mul_comm p.1, t, Schwarz.tort_scale h.y_pos h.toRad.areal_gt, h.tort_eq]
    ring
  rw [mul_comm _ p.1] at hm ha
  exact ⟨⟨hm, _, hr, ha, he⟩, Schwarz.invTort_eq hr ha he⟩

lemma f_eq :
    Schwarz.f (p.1, u p x, y p x) * (1 - p.1 * y p x) = lapse p (radius x) ^ 2 := by
  have e := h.R_eq.1.fH
  rw [← h.toRad.areal_lapse]
  refine e.trans ?_
  simp only [Schwarz.invR, h.R_eq.2, mul_inv]
  field_simp [h.y_pos.ne']

end Good

/-! ## Jacobian -/

def dr (x v : X 4) : ℝ := fderiv ℝ radius x v
def dang (x v : X 4) : X 3 := fderiv ℝ Opt.dir x v

def dL (p : Params) (x v : X 4) : ℝ :=
  y p x ^ 2 * (1 - p.1 * y p x) / 2 * (v 0 + slope p (radius x) * dr x v)

def dU (p : Params) (x v : X 4) : ℝ :=
  v 0 - slope p (radius x) * dr x v

/-- Assemble a tangent vector at the exterior point with
components along L (i.e. −∂y), along ∂u, and angular. -/
def tangent (z : X 4) (l b : ℝ) (w : X 3) : X 4 :=
  l • Opt.L z + b • Opt.U z + Opt.A z w

lemma dr_eq (x v : X 4) : dr x v = -(Opt.du x ⬝ᵥ v) := by
  rw [dr, radius_eq, fderiv_neg, neg_apply, Opt.fderiv_ret]

namespace Good
variable (h : Good p x)
include h

lemma decomp (v : X 4) :
    X.tail v = radius x • dang x v + dr x v • Opt.dir x := by
  rw [← Opt.fderiv_dir_aux h.ret_neg v, radius_eq, dr_eq]
  simp only [Pi.neg_apply, smul_neg, neg_smul, dang]

lemma dot (v w : X 4) :
    X.tail v ⬝ᵥ X.tail w =
      radius x ^ 2 * (dang x v ⬝ᵥ dang x w) + dr x v * dr x w := by
  rw [h.decomp, h.decomp]
  unfold dang
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Opt.tangent_dir h.ret_neg, Opt.dot_dir h.ret_neg]
  rw [dotProduct_comm _ (Opt.dir x), Opt.tangent_dir h.ret_neg]
  ring

lemma jac_iso (v : X 4) :
    (jac (iso p) x).mv v = tangent (iso p x) (dL p x v) (dU p x v) (dang x v) := by
  have hr := ((reg_radius h.r_pos).differentiableAt (by simp)).hasFDerivAt
  have ht := h.toRad.deriv_T.comp_hasFDerivAt (f := radius) x hr
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have hu := h0.sub ht
  have hy := h.valid.deriv_V.comp_hasFDerivAt (f := adv p) x (h0.add ht)
  change HasFDerivAt (u p) _ x at hu
  change HasFDerivAt (y p) _ x at hy
  rw [jac_mv]
  refine (Opt.fderiv_projectBasic hu.differentiableAt hy.differentiableAt
    (Opt.differentiableAt_dir h.ret_neg) h.u_neg (Opt.len_dir h.ret_neg)
    (x := iso p x) rfl v).trans ?_
  rw [hu.fderiv, hy.fderiv]
  have e : -(- (y p x) ^ 2 * (1 - p.1 * y p x) / 2 * (v 0 + slope p (radius x) * dr x v)) =
      dL p x v := by simp [dL, neg_div]
  rw [← e]
  rfl

/-- For orientation: +time pushes forward with positive zeroth component. -/
lemma time_pos : 0 < (jac (iso p) x).mv (X.cons 1 0) 0 := by
  have dr0 : dr x (X.cons 1 0) = 0 := by
    rw [dr_eq, Opt.du_dot h.ret_neg]
    simp
  rw [h.jac_iso]
  have hh : 0 < 1 - p.1 * y p x := h.R_eq.1.H_pos
  have hz := half_pos (mul_pos (pow_pos h.y_pos 2) hh)
  simpa [tangent, dL, dU, dr0, Opt.L, Opt.U, Opt.A, h.ret_iso, h.uncY_iso] using
    add_pos (mul_pos hz (neg_pos.mpr h.u_neg)) h.y_pos

end Good

/-! ## Schwarzschild metric -/

private lemma tp4 (a b c d : X 4) (A B C D : ℝ) :
    (Mat.tp ![a, b, c, d]).mv ![A, B, C, D] = (A • a + B • b) + (C • c + D • d) := by
  funext i
  simp only [Mat.tp, Mat.mv, Fin.sum_univ_four, Matrix.cons_val, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma mink4 (a b c d A B C D : ℝ) :
    DN.mink.bil ![a, b, c, d] ![A, B, C, D] = -a * B - b * A + c * C + d * D := by
  simp only [DN.mink, Mat.bil, Fin.sum_univ_four, Matrix.cons_val]
  ring

section
variable {q : Schwarz.Param} {w : Shell}
variable (hok : Schwarz.Ok q) (hu : w.1.1 < 0) (hw : ‖w.2‖ = 1)
include hok hu hw

private lemma coords (l b : ℝ) {v : X 3} (hv : theta w.2 ⬝ᵥ v = 0) :
    (DN.basis w (Schwarz.state q)).inv.mv (tangent (project w) l b v) =
      ![l, b * Schwarz.f q,
        (screen w.2 0 ⬝ᵥ v) * Schwarz.R q, (screen w.2 1 ⬝ᵥ v) * Schwarz.R q] := by
  have hd := DN.basis_det_ne w (Schwarz.state q) hu hw
    (by rw [Schwarz.det_eq]; exact pow_pos hok.invR_pos _)
  refine Eq.trans ?_ (Mat.inv_mv_mv hd _)
  apply congrArg
  have sz : DN.shift w (Schwarz.state q) = 0 := by simp [DN.shift, Schwarz.shift_b]
  have sc (i) : DN.scr w (Schwarz.state q) i = Schwarz.invR q • screen w.2 i := by
    simp [DN.scr, DN.horiz, Schwarz.horiz_E, ite_smul]
  simp only [tangent, DN.basis, sz, Opt.A_zero, add_zero, sc, hok.f_state, tp4]
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hok.f_pos.ne', mul_one]
  simp only [← Opt.A_smul, smul_smul, mul_assoc, hok.R_mul_invR, mul_one, ← Opt.A_add]
  have e := screen_sum hw hv
  rw [Fin.sum_univ_two] at e
  rw [e]

lemma tangent_bil (l b l' b' : ℝ) {v z : X 3}
    (hv : theta w.2 ⬝ᵥ v = 0) (hz : theta w.2 ⬝ᵥ z = 0) :
    (DN.metric w (Schwarz.state q)).bil
      (tangent (project w) l b v) (tangent (project w) l' b' z) =
      -(l * b' + l' * b) * Schwarz.f q + Schwarz.R q ^ 2 * (v ⬝ᵥ z) := by
  rw [DN.metric, Mat.pull_bil, coords hok hu hw l b hv, coords hok hu hw l' b' hz, mink4]
  have e := congrArg (· ⬝ᵥ z) (screen_sum hw hv)
  simp only [Fin.sum_univ_two, add_dotProduct, smul_dotProduct, smul_eq_mul] at e
  rw [← e]
  ring
end

namespace Good
open Extensions
variable (h : Good p x)
include h

lemma cross (v w : X 4) :
    (dL p x v * dU p x w + dL p x w * dU p x v) * Schwarz.f (p.1, u p x, y p x) =
    y p x ^ 2 * (lapse p (radius x) ^ 2 * v 0 * w 0 - B p (radius x) ^ 4 * dr x v * dr x w) := by
  have e : lapse p (radius x) ^ 2 * slope p (radius x) ^ 2 = B p (radius x) ^ 4 := by
    unfold slope
    field_simp [h.toRad.lapse_pos.ne']
  rw [← e, ← h.f_eq]
  unfold dL dU
  ring

/-- In any local section, pulling back the physical metric of the
Schwarzschild state gives the static isotropic metric. -/
lemma pull (s : X 4 → Shell) (hs : (s (iso p x)).1 =
      (ret (iso p x), uncY (iso p x)) ∧ ‖(s (iso p x)).2‖ = 1 ∧
      project (s (iso p x)) = iso p x) :
    pullMetric (iso p) (Opt.phys
      (fun z => DN.metric (s z) (Schwarz.field p.1 (s z)))) x = G p x := by
  rw [h.ret_iso, h.uncY_iso] at hs
  obtain ⟨he, hn, hp⟩ := hs
  have hu : (s (iso p x)).1.1 < 0 := by rw [he]; exact h.u_neg
  have ha (v) : theta (s (iso p x)).2 ⬝ᵥ dang x v = 0 := by
    rw [← dir_project hu hn, hp, h.dir_iso]
    exact Opt.tangent_dir h.ret_neg v
  apply Mat.ext_bil
  intro v w
  have e := tangent_bil h.R_eq.1 hu hn
    (dL p x v) (dU p x v) (dL p x w) (dU p x w) (ha v) (ha w)
  rw [hp, neg_mul, h.cross, h.R_eq.2] at e
  rw [pullMetric, Opt.phys, Schwarz.field, Mat.pull_bil, Mat.smul_bil, smul_eq_mul,
    h.jac_iso, h.jac_iso, he, e, h.uncY_iso, G, Mat.bil_adm]
  simp only [smul_zero, add_zero, spatial, Mat.smul_bil, smul_eq_mul,
    Mat.one_bil, h.dot, areal]
  rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h.y_pos.ne')]
  ring

/-! ## Time symmetry -/

lemma reg_G_slice : CAt ⊤ (G p) x :=
  CAt.thenPost (show CAt ⊤ (fun z => (p, z)) x from contDiffAt_const.prodMk contDiffAt_id) h.reg_G

private lemma no_shift (i : Fin 3) :
    (G p x).inv 0 i.succ = 0 := by
  rw [h.G_temporal.inv_zero_succ, G, Mat.shift_adm h.toRad.lapse_pos _ h.toRad.spatial_pos,
    Pi.zero_apply, mul_zero]

private lemma pd_mixed (i : Fin 4) (j : Fin 3) :
    pd i (G p) x j.succ 0 = 0 := by
  have d := h.reg_G_slice.differentiableAt (by simp)
  rw [← pd_apply i d, ← pd_apply i (differentiableAt_pi.mp d _)]
  simp [G, Mat.adm]

private lemma pd_time : pd 0 (G p) x = 0 := by
  have d := (h.reg_G_slice.differentiableAt (by simp)).along_path
    (X.hasDerivAt_time (x 0) (X.tail x)) (X.cons_tail x)
  simp only [G, radius_cons] at d
  exact d.unique (hasDerivAt_const ..)

lemma christ_slice : (christ (G p) x 0).slice = 0 := by
  funext i j
  simp [Mat.slice, christ, Fin.sum_univ_succ, h.no_shift, h.pd_time, h.pd_mixed]

end Good

/-- The second form vanishes in the static chart. -/
lemma Good.data {x : X 3} (h : Good p (X.cons 0 x)) :
    Loc.data (G p) 0 x = (spatial p (len x), 0) := by
  rw [Loc.data_eq h.G_temporal, h.christ_slice, smul_zero, G, Mat.slice_adm, radius_cons]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Iso
