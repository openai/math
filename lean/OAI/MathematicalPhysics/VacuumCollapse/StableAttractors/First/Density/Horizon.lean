module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Profile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.DensitySimilarity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# The radial Einstein operator and approximate inversion

For the local step of the mode density argument.

* Horizon calculation (`acc_radial`, `tt_velocity`)
* Profile formula `Ctx.einLin_wave`; horizon identity `Ctx.low1_horizon`
* Local metric parametrix `Ctx.approxEin` via Euler inversion

## The horizon calculation

Computes (i) the principal matrix of the radial evolution; (ii) the
indicial operator, i.e. TT velocity coefficient on TT input,
at either horizon.

Algebra on Taylor jets. In (ii), perturbing by velocity jets, we
actually have an exact finite difference formula: for the angular-TF
projection this is linear, as the velocity-squared terms would be
multiplied by the (vanishing) inverse metric yy component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

noncomputable section
open scoped Entries
set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM
open Switchboard
open SmoothStep

section

open ER Tay

def radialG (q t a : ℝ) := block (2 * q) t (-2 * a) 1

def radialI (q t a : ℝ) := block (2 * a) t (-2 * q) 1

def radialY : X 4 := ![0, 1, 0, 0]

theorem half_eq : (half : ℝ) = 1/2 := by entries [show (half : ℝ) + half = 1 from half_add_half]

variable {q t a : ℝ} (unit : t^2 + 4 * q * a = 1)

include unit in
theorem det_G : (radialG q t a).det = -1 := by
  entries (defs := [radialG, block]) [unit]

include unit in
theorem inv_G : (radialG q t a).inv = radialI q t a := by
  apply Mat.inv_eq_left_inv
  entries (defs := [radialG, radialI, block]) [unit]

variable {g : Jt ℝ}

include unit in
theorem acc_radial (metG : met g = radialG q t a) (m : Mat 4) :
    dE g (acc radialY m) = princ q m := by
  have hs : (radialG q t a).Symm := by entries (defs := [radialG, block])
  have hn : (radialG q t a).det ≠ 0 := by rw [det_G unit]; norm_num
  rw [dE_acc (by rwa [metG]), metG, dsym_eq ⟨hs, hn⟩, det_G unit]
  simp only [abs_neg, abs_one, Real.sqrt_one, one_smul, invTen, unpack_pack_eq hs, inv_G unit,
    princ, tt, cl_apply]
  entries (defs := [radialG, radialI, radialY, block, plain, atr,
                     unpack, pack, Raw.raiseBoth, Raw.symEin, Raw.symC, Raw.mv,
                     Raw.rev, Raw.tr, Raw.quad, Raw.bil, Raw.symMul])
    (rw := [half_eq]) [unit]

/-! ### TT coefficient -/

/-- Jet multiplication by y minus its value at the point.
Sends frozen jets to velocity jets. -/
def yTimes : Jt ℝ →L[ℝ] Jt ℝ :=
  cl (fun v => fun
    | (.val, _, _) => 0
    | (.one i, k, l) => radialY i * v (.val, k, l)
    | (.two i j, k, l) => radialY i * v (.one j, k, l) + radialY j * v (.one i, k, l)) (by
    intro u v r t
    funext ⟨d, _, _⟩
    cases d <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring)

theorem tt_ric (metG : met g = radialG 0 t a) (ht : t^2 = 1) :
    tt (E g) = tt (unpack (Raw.ric (pack (radialI 0 t a)) (p1 g) (p2 g))) := by
  have unit : t^2 + 4 * 0 * a = 1 := by rw [ht]; ring
  have tenG : ten g .val = pack (radialG 0 t a) := by
    rw [← metG, met, pack_unpack]
  simp only [E, Tay.inv, tenG, metG, inv_G unit, det_G unit, abs_neg, abs_one, Real.sqrt_one,
    one_smul]
  generalize Raw.ric _ (p1 g) (p2 g) = r
  simp only [tt, cl_apply]
  entries (defs := [radialG, radialI, block, unpack, pack, Raw.raiseBoth, Raw.rev])
    (rw := [half_eq])

/-- Erase Hessian. -/
def blank (g : Jt ℝ) : Jt ℝ
  | (.two .., _, _) => 0
  | i => g i

/-- To compute TT of the linearized response in a zero-value jet
direction v, vary by r • v. By quasilinearity the contribution
of the base Hessian is constant in r. In the application, once we
erase that Hessian the output is just r times the desired response. -/
theorem lin_of_val (hg : (met g).det ≠ 0) (v : Jt ℝ) (hv : mat v .val = 0)
    (B : Mat 4)
    (h : ∀ (r : ℝ) (u : Jt ℝ), met u = met g →
      (∀ i, mat u (.one i) = mat g (.one i) + r • mat v (.one i)) →
      (∀ i j, mat u (.two i j) = r • mat v (.two i j)) →
      tt (E u) = r • B) :
    tt (dE g v) = B := by
  let A := tt (dE (base (met g)) (g - blank g))
  have val (r : ℝ) : tt (E (g + r • v)) = A + r • B := by
    have m j : met (j + r • v) = met j := by
      rw [met_eq, met_eq,
        show mat (j + r • v) .val = mat j .val + r • mat v .val from rfl, hv,
        smul_zero, add_zero]
    have det : (met (g + r • v)).det ≠ 0 := by rwa [m]
    have e := quasilinear det (h := blank g + r • v) (by
      rintro ⟨i, _, _⟩ k; cases i
      · rfl
      · rfl
      · exact ((by decide : ¬ 2 ≤ 1) k).elim)
    rw [add_sub_add_right_eq_sub, m] at e
    rw [sub_eq_iff_eq_add.mp e, map_add, h r _ (m (blank g))
      (fun _ => rfl) (fun _ _ => zero_add _)]
  rw [← fderiv_E]
  have l : HasDerivAt (fun r : ℝ => g + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add g
  have m : HasDerivAt (fun r : ℝ => tt (E (g + r • v))) (tt (fderiv ℝ E g v)) 0 :=
    tt.hasFDerivAt.comp_hasDerivAt 0
      (((E_smooth hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 l (by simp))
  simp only [val] at m
  exact m.unique (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A)

/-- Indicial TT coefficient when radial q vanishes; w stands for q'.
Here p has value W, derivatives dᵢ; the input direction is yTimes p.
In the computation (with base Hessian discarded; r the variation
parameter), the TT Hessian contribution inside Ricci is −r t TT(d₀):
only the wave part survives. In particular the dᵢ for angular i
don't enter, thanks to being purely angular themselves (see the
condition `Angular` and later the proof of `Ctx.shape_ang`). The TT
contribution from terms quadratic in first derivatives is
r (w − t) TT(W). -/
theorem tt_velocity {w t' a' : ℝ} (metG : met g = radialG 0 t a) (ht : t^2 = 1)
    (s : mat g (.one 0) = (-2 : ℝ) • radialG 0 t a)
    (y : mat g (.one 1) = block (2 * w) t' (-2 * a') 0)
    (ang : ∀ i : Fin 4, 2 ≤ i.val → mat g (.one i) = 0)
    (p : Jt ℝ) (hW : Angular (mat p .val))
    (dang : ∀ i, Angular (mat p (.one i))) :
    tt (dE g (yTimes p)) = (w - t) • tt (mat p .val) - t • tt (mat p (.one 0)) := by
  have det : (met g).det ≠ 0 := by rw [metG, det_G (by rw [ht]; ring)]; norm_num
  refine lin_of_val det _ rfl _ ?_
  intro r u m h1 h2
  change ∀ i, mat u (.one i) = mat g (.one i) + r • radialY i • mat p .val at h1
  change ∀ i j, mat u (.two i j) =
    r • (radialY i • mat p (.one j) + radialY j • mat p (.one i)) at h2
  rw [tt_ric (m.trans metG) ht]
  -- In angular TT we need the double-raise contraction only on angular
  -- derivative indices, which vanish. Tell entries this for speed.
  have van : ∀ i : Fin 4, 2 ≤ i.val →
      Raw.raiseBoth (pack (radialI 0 t a)) (p1 u i) = 0 := by
    have a0 : ∀ i : Fin 4, 2 ≤ i.val → mat u (.one i) = 0 := by
      entries (defs := [radialY]) (rw := [h1, ang])
    intro i hi; rw [p1, ten, a0 i hi]
    apply ext_ten; intro j k
    change _ = (0 : ℝ)
    simp [Raw.raiseBoth, unpack_pack]
  simp only [tt, cl_apply]
  entries (defs := [radialG, radialI, radialY, block, unpack, p1, p2, ten,
                     pack, Raw.ric, Raw.dLorenz, Raw.lorenz, Raw.quadratic,
                     Raw.gamma, Raw.wave])
    (rw := [van, half_eq, s, y, ang, h1, h2, hW, dang]) [ht]

end

section

open Mat Filter Set Topology

/-! ## The pole chart

Coordinates z=(r, y, θ, φ). The direction N z is
(cosθ cosφ, sinθ cosφ, sinφ). Sample y at z=(0, y, 0, 0).
Here r is log-dilation time. At these angles the derivative
of the sphere metric vanishes.
-/

namespace Ctx

open Real

def N (z : X 4) : X 3 :=
  ![cos (z 2) * cos (z 3), sin (z 2) * cos (z 3), sin (z 3)]

theorem len_N (z) : len (N z) = 1 := by
  apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
  rw [len_sq_dot]
  entries (defs := [N]) [sin_sq_add_cos_sq (z 2), sin_sq_add_cos_sq (z 3)]

theorem Nreg {k : ℕ∞} : Reg k N := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ ℝ 2).cos).mul ((contDiff_apply ℝ ℝ 3).cos)
  · exact ((contDiff_apply ℝ ℝ 2).sin).mul ((contDiff_apply ℝ ℝ 3).cos)
  · exact (contDiff_apply ℝ ℝ 3).sin

def dN (z v : X 4) : X 3 :=
  ![-sin (z 2) * v 2 * cos (z 3) + cos (z 2) * (-sin (z 3) * v 3),
    cos (z 2) * v 2 * cos (z 3) + sin (z 2) * (-sin (z 3) * v 3),
    cos (z 3) * v 3]

theorem dN_eq (z v : X 4) : fderiv ℝ N z v = dN z v := by
  refine (along (Nreg.diff' le_rfl)).unique ?_
  have h (i) : HasDerivAt (fun t : ℝ => (z + t • v) i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (z i)
  have a := (h 2).cos.mul (h 3).cos
  have b := (h 2).sin.mul (h 3).cos
  have c := (h 3).sin
  simp only [zero_smul, add_zero] at a b c
  apply hasDerivAt_pi.mpr
  intro i; fin_cases i
  · exact a
  · exact b
  · exact c

theorem tang (z v : X 4) : N z ⬝ᵥ dN z v = 0 := by
  entries (defs := [N, dN]) [sin_sq_add_cos_sq (z 2)]

def mark (r y : ℝ) : X 4 := ![r, y, 0, 0]

def point (y : ℝ) := mark 0 y

theorem N_mark (r y) : N (mark r y) = pole := by simp [N, mark, pole]

theorem mark_add0 (y t) : point y + t • axis (X 4) 0 = mark t y := by
  entries (defs := [point, mark]) (rw := [axis_apply (ι := Fin 4)])

theorem mark_add1 (y t) : point y + t • axis (X 4) 1 = point (y + t) := by
  entries (defs := [point, mark]) (rw := [axis_apply (ι := Fin 4)])

theorem pointReg {k : ℕ∞} : Reg k point :=
  regQuad contDiff_const contDiff_id contDiff_const contDiff_const

variable (s : Ctx)

/-- Pole chart. Used at points z=(0,y,0,0), where its Jacobian
is the chosen basis. -/
def polar (z : X 4) := s.p.event (z 0) (z 1) (N z)

theorem polarReg : Reg (s.k 30) s.polar :=
  s.eventReg.comp ((contDiff_apply ℝ ℝ _).prodMk ((contDiff_apply ℝ ℝ _).prodMk Nreg))

theorem polar_tail (z) : (s.polar z).tail ≠ 0 :=
  s.tail_event _ _ (len_N _)

theorem polar_ne (z) : s.polar z ≠ 0 := ne_of_tail (s.polar_tail z)

theorem y_polar (z) : s.p.yCoord (s.polar z) = z 1 :=
  s.y_event _ _ (len_N _)

theorem polar_point (y) : s.polar (point y) = s.sample y := by
  rw [polar, point, N_mark]; rfl

theorem jacReg : Reg (s.k 29) (jac s.polar) :=
  reg_of fun _ => jac_reg s.polarReg.at'

def coord (i : Fin 4) : X 4 →L[ℝ] ℝ := .proj i

theorem jac_apply (z v) :
    (jac s.polar z).mv v =
      exp (-(z 0)) • s.p.vec (z 1) (N z) (v 0) (v 1) (dN z v) := by
  have h := (s.eventReg.diff' (s.low 1 _)).hasFDerivAt.comp z
    ((coord 0).hasFDerivAt.prodMk ((coord 1).hasFDerivAt.prodMk
      (Nreg.diff' le_rfl).hasFDerivAt))
  rw [jac_mv, ← dN_eq, ← s.chart.event_fderiv]
  exact DFunLike.congr_fun h.fderiv v

open Radial.Polar

theorem jac_mark (r y) : jac s.polar (mark r y) = exp (-r) • s.basis y := by
  apply ext_mv; intro v
  rw [jac_apply, N_mark]
  have e : dN (mark r y) v = ![0, v 2, v 3] := by simp [dN, mark]
  rw [e]
  rw [show mark r y 1 = y from rfl, show mark r y 0 = r from rfl]
  entries (defs := [vec, basis, mark, pole])

theorem jac_point (y) : jac s.polar (point y) = s.basis y := by
  rw [point, jac_mark, neg_zero, exp_zero, one_smul]

theorem y_der_basis (y) (v : X 4) :
    fderiv ℝ s.p.yCoord (s.sample y) ((s.basis y).mv v) = v 1 := by
  rw [← polar_point, ← jac_point, jac_mv]
  have hy := (s.yReg (s.polar_tail (point y))).diff (s.low 1 _)
  have e := fderiv_comp (point y) hy (s.polarReg.diff' (s.low 1 _))
  rw [show s.p.yCoord ∘ s.polar = coord 1 from funext s.y_polar,
    (coord 1).fderiv] at e
  exact DFunLike.congr_fun e.symm v

public theorem y_pd (y) (j) : pd j s.p.yCoord (s.sample y) = (s.basis y).inv 1 j := by
  rw [← mv_axis_apply (s.basis y).inv j 1, ← s.y_der_basis y ((s.basis y).inv.mv _),
    ← mm_mv, mm_inv (s.basisNe _), one_mv]; rfl

/-! ### The base metric in this chart -/

def chartG := pullMetric s.polar s.g
def t (y : ℝ) := 1 - 2 * s.p.p y
def model (y : ℝ) := radialG (s.p.q y) (s.t y) (s.p.a y)

theorem unit_model (y : ℝ) : s.t y ^ 2 + 4 * s.p.q y * s.p.a y = 1 := by
  unfold t
  rw [← s.shape.pb]
  linear_combination (4 * s.p.p y) * s.shape.ab y

theorem chartG_reg : Reg (s.k 29) s.chartG :=
  reg_of fun z => CAt.pull
    (((s.metric (s.polar_ne z)).reg.comp z s.polarReg.at').of_le
      (WithTop.coe_le_coe.mpr (s.le 29 30))) s.jacReg.at'

def e22 : Mat 4 := ![0, 0, ![0, 0, 1, 0], 0]

theorem chartG_eq {z} (hz : z 1 ≤ s.p.d) :
    s.chartG z = exp (-2 * z 0) • (s.model (z 1) - sin (z 3) ^ 2 • e22) := by
  apply ext_bil; intro u v
  rw [chartG, pullMetric, pull_bil, jac_apply, jac_apply, bil_smul_left, bil_smul_right,
    polar, s.physics.metric _ hz (len_N z) _ _ _ _ _ _ (tang _ _) (tang _ _), smul_bil,
    show -2 * z 0 = -(z 0) + -(z 0) by ring, exp_add]
  entries (defs := [form, model, radialG, block, t, dN, e22])
    [sin_sq_add_cos_sq (z 2), sin_sq_add_cos_sq (z 3)]

theorem chartG_mark (r) {y} (hy : y ≤ s.p.d) :
    s.chartG (mark r y) = exp (-2 * r) • s.model y := by
  rw [chartG_eq s (show mark r y _ ≤ _ from hy)]
  simp [mark]

theorem chartG_point {y} (hy : y ≤ s.p.d) :
    s.chartG (point y) = s.model y := by
  rw [point, s.chartG_mark _ hy, mul_zero, exp_zero, one_smul]

theorem exp_der : HasDerivAt (fun r => exp (-2 * r)) (-2) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).exp

theorem chartG_s {y} (hy : y ≤ s.p.d) :
    pd 0 s.chartG (point y) = (-2 : ℝ) • s.model y := by
  apply (along (s.chartG_reg.diff' (s.low 1 _))).unique
  simp_rw [mark_add0, s.chartG_mark _ hy]
  exact exp_der.smul_const _

theorem chartG_ang {y} (hy : y ≤ s.p.d) (i : Fin 4) (hi : 2 ≤ i.val) :
    pd i s.chartG (point y) = 0 := by
  apply (along (s.chartG_reg.diff' (s.low 1 _))).unique
  let v := axis (X 4) i
  change HasDerivAt (fun r => s.chartG (point y + r • v)) 0 0
  have e r : s.chartG (point y + r • v) = s.model y - sin (r * v 3) ^ 2 • e22 := by
    have h0 : v 0 = 0 := by unfold v; rw [axis_apply, ite_eq_right (by omega)]
    have h1 : v 1 = 0 := by unfold v; rw [axis_apply, ite_eq_right (by omega)]
    have he : (point y + r • v) 1 = y := by simp [point, mark, h1]
    rw [s.chartG_eq (by rwa [he])]
    simp [point, mark, h0, h1]
  simp only [e]
  simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (v 3)).sin.pow 2).smul_const e22).const_sub
    (s.model y)

theorem qReg : Reg (s.k 30) s.p.q := Reg.lower s.shape.reg_q (s.reg_le 30)
theorem aReg : Reg (s.k 30) s.p.a := Reg.lower s.shape.reg_a (s.reg_le 30)
theorem tReg : Reg (s.k 30) s.t := contDiff_const.sub (contDiff_const.mul
  (Reg.lower s.shape.reg_p (s.reg_le 30)))

theorem derQuad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ → E} {a' b' c' d' y}
    (ha : HasDerivAt a a' y) (hb : HasDerivAt b b' y)
    (hc : HasDerivAt c c' y) (hd : HasDerivAt d d' y) :
    HasDerivAt (fun x => ![a x, b x, c x, d x]) ![a', b', c', d'] y := by
  apply hasDerivAt_pi.mpr
  intro i; fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

def dyModel (y) := block (2 * deriv s.p.q y) (deriv s.t y) (-2 * deriv s.p.a y) 0

theorem der_model (y) : HasDerivAt s.model (s.dyModel y) y := by
  have q := (s.qReg.diff' (x := y) (s.low 1 _)).hasDerivAt.const_mul 2
  have t := (s.tReg.diff' (x := y) (s.low 1 _)).hasDerivAt
  have a := (s.aReg.diff' (x := y) (s.low 1 _)).hasDerivAt.const_mul (-2)
  have z := hasDerivAt_const y (0 : ℝ)
  have w := hasDerivAt_const y (1 : ℝ)
  exact derQuad (derQuad q t z z) (derQuad t a z z) (derQuad z z w z) (derQuad z z z w)

theorem chartG_y {y} (hy : y ≤ s.p.d) :
    pd 1 s.chartG (point y) = s.dyModel y := by
  have h : HasDerivAt (fun r => s.model (y + r)) (s.dyModel y) 0 := by
    simpa using! (s.der_model (y + 0)).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_add y)
  refine unique_left (along (s.chartG_reg.diff' (s.low 1 _))) h ?_
  intro r hr; rw [mark_add1, s.chartG_point ((add_le_of_nonpos_right hr).trans hy)]

/-! ### Waves in this chart -/

variable {c : Color}

/-- Reconstruction in the pole chart. -/
def shapeOp (z : X 4) : c.Panel →L[ℝ] c.Prof :=
  (pullPro (jac s.polar z) 1).comp (s.waveOp (s.polar z))

theorem pull_wave (H : ℝ → c.Panel) (v) (z) :
    pullMetric s.polar (s.wave H v) z = s.shapeOp z (H (z 1)) v := by
  rw [shapeOp, ContinuousLinearMap.comp_apply, pullPro_apply, one_smul, pullMetric,
    wave_apply, y_polar]

theorem shapeReg (c : Color) : Reg (s.k 29) (s.shapeOp (c := c)) :=
  (pullPro_reg _ s.jacReg contDiff_const).clm_comp (Reg.lower
    (reg_of fun z => (s.waveOp_reg c (s.polar_tail z)).chain s.polarReg.at') (s.le 29 30))

/-- Transition matrix: vectors in the pole chart to the rotated frame. -/
def mapChart (z q : X 4) :=
  ((s.basis (z 1)).inv.mm (rot q).tp).mm (jac s.polar z)

theorem shape_formula {z q : X 4} (hq : len q = 1) (e : Spin.act q pole = N z)
    (u : c.Panel) (v) :
    s.shapeOp z u v = (c.val u (c.act q (c.phase (z 0) v))).pull (s.mapChart z q) := by
  rw [← s.pull_wave (fun _ => u), pullMetric, polar, ← e, s.wave_event _ hq, ← pull_mm, mapChart]

theorem shape_mark (r y) (u : c.Panel) (v) :
    s.shapeOp (mark r y) u v = exp (-2 * r) • c.val u (c.phase r v) := by
  rw [s.shape_formula Spin.one_mem (by rw [Spin.act_one, N_mark]), c.one, mapChart, rot_one,
    tp_one, mm_one, jac_mark, show mark r y 0 = r from rfl, show mark r y 1 = y from rfl,
    mm_smul, inv_mm_self (s.basisNe _), pull, tp_smul, tp_one, mm_smul, mm_one,
    smul_mm, one_mm, smul_smul, ← exp_add, show -r + -r = -2 * r by ring]

theorem shape_point (c : Color) (y) : s.shapeOp (point y) = c.val := by
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  rw [point, shape_mark, mul_zero, exp_zero, one_smul, c.phase_zero]

theorem jac_radial {z q : X 4} (e : Spin.act q pole = N z)
    (v : X 4) (ha : v 2 = 0) (hb : v 3 = 0) :
    (jac s.polar z).mv v =
      exp (-(z 0)) • (rot q).mv ((s.basis (z 1)).mv v) := by
  rw [jac_apply, ← e, ← Similarity.R_mv]
  congr 1
  entries (defs := [rot, Similarity.P, vec, pole, dN, basis]) (rw := [ha, hb])

theorem mapChart_radial {z q : X 4} (hq : len q = 1) (e : Spin.act q pole = N z)
    (v : X 4) (ha : v 2 = 0) (hb : v 3 = 0) :
    (s.mapChart z q).mv v = exp (-(z 0)) • v := by
  rw [mapChart, mm_mv, s.jac_radial e v ha hb, mv_smul, mm_mv,
    ← mm_mv (rot q).tp, rot_left hq, one_mv, ← mm_mv, inv_mm_self (s.basisNe _), one_mv]

theorem ang_of_cols {w a : Mat 4} (hw : Angular w)
    (h : ∀ i j : Fin 4, 2 ≤ i.val → j.val < 2 → a i j = 0) :
    Angular (w.pull a) := by entries (rw := [hw, h])

theorem shape_ang (z) {u : c.Panel} (hu : c.TF u = u) (v) :
    Angular (s.shapeOp z u v) := by
  obtain ⟨q, hq, e⟩ := turn_exists (len_N z)
  rw [s.shape_formula hq e]
  apply ang_of_cols
  · rw [← hu, c.TF_val]
    exact tt_ang _
  · intro i j hi hj
    rw [← mv_axis_apply (s.mapChart z q), s.mapChart_radial hq e _
      (by rw [axis_apply, ite_eq_right (by omega)]) (by rw [axis_apply, ite_eq_right (by omega)]),
      Pi.smul_apply, axis_apply, ite_eq_right (by omega), smul_zero]

theorem shape_along (z) (i) (u : c.Panel) (v) :
    HasDerivAt (fun t : ℝ => s.shapeOp (z + t • axis (X 4) i) u v)
      (pd i s.shapeOp z u v) 0 :=
  (ContinuousLinearMap.apply ℝ (Mat 4) v).hasFDerivAt.comp_hasDerivAt 0
    ((ContinuousLinearMap.apply ℝ c.Prof u).hasFDerivAt.comp_hasDerivAt 0
      (along (x := z) (v := axis (X 4) i) ((s.shapeReg c).diff' (s.low 1 _))))

theorem shape_s (y) (u : c.Panel) (v) :
    pd 0 s.shapeOp (point y) u v =
      (-2 : ℝ) • c.val u v + c.ω • c.val u (c.J v) := by
  apply (s.shape_along (point y) 0 u v).unique
  simp only [mark_add0, shape_mark]
  rw [add_comm]
  simpa [Function.comp_def, c.phase_zero] using!
    exp_der.smul ((c.val u).hasFDerivAt.comp_hasDerivAt 0 (c.phase_deriv v))

theorem shape_pd_ang (z) (i) {u : c.Panel} (hu : c.TF u = u) (v) :
    Angular (pd i s.shapeOp z u v) := by
  intro j k hjk
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (s.shape_along z i u v) j) k
  simp only [fun w => s.shape_ang w hu v j k hjk] at h
  exact h.unique (hasDerivAt_const 0 0)

end Ctx

end

section
namespace Ctx
open Filter Topology Tay
variable (s : Ctx) {c : Color}
open Similarity Mat

/-! ## Pullback to the chart -/

theorem chartG_symm (z) : (s.chartG z).Symm :=
  (s.metric (s.polar_ne z)).symm.self_of_nhds.pull _

theorem chartG_metric (y) : MetricAt 2 s.chartG (point y) := by
  refine ⟨(s.chartG_reg.lower (s.low 2 29)).at', Eventually.of_forall s.chartG_symm, ?_⟩
  rw [chartG, pullMetric, det_pull, jac_point]
  exact mul_ne_zero (s.metric (s.polar_ne _)).det (pow_ne_zero _ (s.basisNe _))

def chartJet (y : ℝ) : Jt ℝ := jet 1 s.chartG (point y)

theorem met_chartJet (y) : met (s.chartJet y) = s.chartG (point y) :=
  met_jet (s.chartG_symm _) _

theorem chartDet (y) : (met (s.chartJet y)).det ≠ 0 := by
  rw [met_chartJet]; exact (s.chartG_metric _).det

/-- Stress profile is precisely the polar-coordinate variation. -/
theorem einLin_chart {h : c.Field} (hh : c.IsField (s.k 8) h) {y} (hy : y ≤ s.p.d) (v) :
    s.profile (s.einLin h) y v =
      dE (s.chartJet y) (jet 1 (pullMetric s.polar (h v)) (point y)) := by
  have hreg : CAt 2 (pullMetric s.polar (h v)) (point y) :=
    ((s.hreg2 hh v (s.polar_ne _)).chain (s.polarReg.lower (s.low 2 _)).at').pull
      (s.jacReg.lower (s.low 2 _)).at'
  rw [chartJet, dE_jet (s.chartG_metric _) hreg
    (Eventually.of_forall fun _ => (hh.symm v _).pull _)]
  have ne := s.polar_ne (point y)
  have jacNe : (jac s.polar (point y)).det ≠ 0 := by rw [jac_point]; exact s.basisNe _
  change _ = Red.dChart 1 (pullMetric s.polar s.g) _ _
  rw [Red.dChart_pull (s.metric2 ne) (s.polarReg.lower (s.low 3 _)).at' jacNe
      (s.hreg2 hh v ne) (Eventually.of_forall (hh.symm v))
      (inv_mul_cancel₀ (len_pos.mpr ne).ne'),
    polar_point, jac_point, abs_of_pos (s.basisPos _), s.profile_apply (s.einLin_reg hh) hy]
  rfl

/-! ## Jets for waves

Write A(z) for the reconstruction matrix operator in polar
coordinates (`shapeOp`). The pulled-back wave is A(z) H(y).
Its 2-jet at sample decomposes simply by Leibniz:
the frozen term jet₂(A) H, the velocity term (using H'),
and the acceleration term (only yy Hessian).
-/

def frozen (y : ℝ) (u : c.Panel) (v : c.V) : Jt ℝ :=
  fun (d, i, j) => pds d.word s.shapeOp (point y) u v i j

section
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem pd_y (z : X 4) (i) :
    pd i (fun z : X 4 => z 1) z = radialY i := by
  rw [pd_apply i (f := fun z => z) differentiableAt_id, pd_id, axis_apply]
  fin_cases i <;> rfl

def emit (A : X 4 → U →L[ℝ] V) (H : ℝ → U) (z : X 4) := A z (H (z 1))

variable {A : X 4 → U →L[ℝ] V} {H : ℝ → U}

theorem emit_reg {k} (a : Reg k A) (h : Reg k H) : Reg k (emit A H) :=
  a.clm_apply (h.comp (coord 1).contDiff)

theorem emit_pd (a : Reg 1 A) (h : Reg 1 H) (j) (z) :
    pd j (emit A H) z =
      emit (pd j A) H z + radialY j • emit A (deriv H) z := by
  rw [← pd_y z j]
  exact pd_profile j a.at'.diff1 h.at'.diff1 (coord _).differentiableAt

theorem emit_pp (a : Reg 2 A) (h : Reg 2 H) (i j) (z) :
    pd i (pd j (emit A H)) z =
      emit (pd i (pd j A)) H z +
      radialY i • emit (pd j A) (deriv H) z +
      radialY j • (emit (pd i A) (deriv H) z +
        radialY i • emit A (deriv (deriv H)) z) := by
  have a₁ : Reg 1 A := a.lower (by decide)
  have h₁ : Reg 1 H := h.lower (by decide)
  have a' : Reg 1 (pd j A) := reg_of fun _ => a.at'.pd j le_rfl
  have h' : Reg 1 (deriv H) := Reg.der h
  have d := (emit_reg a₁ h').at' (x := z) |>.diff1
  have d' : DifferentiableAt ℝ (fun z => radialY j • emit A (deriv H) z) z :=
    d.const_smul _
  rw [funext (emit_pd a₁ h₁ j), pd_add i (emit_reg a' h₁).at'.diff1 d',
    pd_smul i (differentiableAt_const (radialY j)) d, pd_const, zero_smul, zero_add,
    emit_pd a' h₁, emit_pd a₁ h']

end

set_option backward.isDefEq.respectTransparency.types false in
theorem wave_jet {H : ℝ → c.Panel} (hH : Reg 2 H) (v) (y) :
    Tay.jet 1 (pullMetric s.polar (s.wave H v)) (point y) =
      s.frozen y (H y) v + yTimes (s.frozen y (deriv H y) v) +
      acc radialY (c.val (deriv (deriv H) y) v) := by
  rw [Tay.jet, scale_one]
  have py : point y 1 = y := rfl
  funext ⟨d, k, l⟩
  have a := (s.shapeReg c).lower (s.low 2 _)
  have e : pds d.word (pullMetric s.polar (s.wave H v)) (point y) =
      pds d.word (emit s.shapeOp H) (point y) v := by
    rw [funext (s.pull_wave H v)]
    exact pds_clm (ContinuousLinearMap.apply ℝ (Mat 4) v) _
      ((emit_reg a hH).lower (len_word d)).at'
  rw [e]
  cases d <;> simp only [Dr.word, pds, List.foldr_cons, List.foldr_nil, Pi.add_apply,
    frozen, yTimes, cl_apply, acc, add_zero]
  · rw [emit, py]
  · rw [emit_pd (a.lower (by decide)) (hH.lower (by decide))]
    simp only [emit, py, shape_point]
    rfl
  · rw [emit_pp a hH]
    simp only [emit, py, shape_point, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-! ## Wave coefficients -/

set_option backward.isDefEq.respectTransparency.types false in
def frozenL (y : ℝ) : c.Panel →L[ℝ] c.V →L[ℝ] Jt ℝ :=
  cl (fun u => cl (s.frozen y u) (by
    intro v w r t
    funext ⟨_, _, _⟩
    simp only [Pi.add_apply, Pi.smul_apply, frozen, map_add, map_smul])) (by
    intro u v r t
    apply ContinuousLinearMap.ext; intro w
    funext ⟨_, _, _⟩
    simp only [cl_apply, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, frozen,
      map_add, map_smul])

def movingL (y : ℝ) : c.Panel →L[ℝ] c.V →L[ℝ] Jt ℝ :=
  (c.post yTimes).comp (s.frozenL y)

theorem lowFuel (d : Dr) : s.k 27 + d.word.length ≤ s.k 29 :=
  show _ ≤ s.k 27 + 2 from add_le_add le_rfl (len_word d)

theorem frozenReg (c : Color) : Reg (s.k 27) (s.frozenL (c := c)) := by
  refine regL fun u => regL fun v => contDiff_pi.mpr ?_
  rintro ⟨d, i, j⟩
  refine reg_of fun y => CAt.entry ?_ i j
  have e := ((s.shapeReg c).at'.pds d.word (s.lowFuel d)).chain (pointReg.at' (x := y))
  exact (e.clm_apply (CAt.const u)).clm_apply (CAt.const v)

theorem movingReg (c : Color) : Reg (s.k 27) (s.movingL (c := c)) :=
  contDiff_const.clm_comp (s.frozenReg c)

theorem chartJet_reg : Reg (s.k 27) s.chartJet := by
  unfold chartJet Tay.jet
  simp_rw [scale_one]
  refine contDiff_pi.mpr ?_
  rintro ⟨d, i, j⟩
  exact reg_of fun _ => ((s.chartG_reg.at'.pds _ (s.lowFuel d)).chain pointReg.at').entry i j

def chartLin (y : ℝ) := fderiv ℝ E (s.chartJet y)

theorem chartLin_reg : Reg (s.k 27) s.chartLin := by
  refine reg_of fun y => ?_
  have e := (E_smooth (s.chartDet y)).fderiv_c (l := s.k 27) le_top
  exact e.chain s.chartJet_reg.at'

def low0 (y : ℝ) : c.Panel →L[ℝ] c.Panel :=
  c.extract.comp ((c.post (s.chartLin y)).comp (s.frozenL y))

def low1 (y : ℝ) : c.Panel →L[ℝ] c.Panel :=
  c.extract.comp ((c.post (s.chartLin y)).comp (s.movingL y))

theorem low0_reg (c : Color) : Reg (s.k 27) (s.low0 (c := c)) :=
  contDiff_const.clm_comp ((c.post_reg s.chartLin_reg).clm_comp (s.frozenReg c))

theorem low1_reg (c : Color) : Reg (s.k 27) (s.low1 (c := c)) :=
  contDiff_const.clm_comp ((c.post_reg s.chartLin_reg).clm_comp (s.movingReg c))

/-- Profile ODE operator for waves in radial gauge. -/
def op (H : ℝ → c.Panel) (y : ℝ) : c.Panel :=
  c.principal (s.p.q y) (deriv (deriv H) y) +
    s.low1 y (deriv H y) + s.low0 y (H y)

theorem profile_ein {H : ℝ → c.Panel} (hH : Reg (s.k 8) H) (hc : Compact H)
    {y : ℝ} (hy : y ≤ s.p.d) :
    s.profile (s.einLin (s.wave H)) y =
      c.post (s.chartLin y) (s.frozenL y (H y)) +
      c.post (s.chartLin y) (s.movingL y (deriv H y)) +
      c.val (c.principal (s.p.q y) (deriv (deriv H) y)) := by
  have hr := s.wave_reg (s.le 8 30) hH hc
  have m : met (s.chartJet y) = radialG _ _ _ :=
    (s.met_chartJet y).trans (s.chartG_point hy)
  apply ContinuousLinearMap.ext; intro v
  rw [s.einLin_chart hr hy, s.wave_jet (hH.lower (s.low 2 _)), add_apply, add_apply,
    c.principal_val, ← fderiv_E, map_add, map_add]
  congr 1
  rw [fderiv_E, acc_radial (s.unit_model y) m]

/-- Exact reduction to an ODE. -/
theorem einLin_wave {H : ℝ → c.Panel} (hH : Reg (s.k 8) H) (hc : Compact H)
    {y : ℝ} (hy : y ≤ s.p.d) :
    s.panel (s.einLin (s.wave H)) y = s.op H y := by
  rw [panel, s.profile_ein hH hc hy, map_add, map_add, c.extract_val, op, low0, low1]
  simp only [ContinuousLinearMap.comp_apply]
  abel

theorem test_velocity (y) (u : c.Panel) (k : ℕ∞) :
    ∃ H, Reg k H ∧ Compact H ∧ H y = 0 ∧ deriv H y = u ∧ deriv (deriv H) y = 0 := by
  let f t := (t - y) • u
  let g t := step (y - 2) (y - 1) t • f t
  have hy : y - 2 < y - 1 := by linarith only
  have e : finish y g =ᶠ[𝓝 y] f := (finish_near le_rfl _).trans (by
    filter_upwards [le_mem_nhds (sub_one_lt y)] with t ht
    simp only [g, step_one hy ht, one_smul])
  have d : deriv f = fun _ => u := funext fun t => by
    rw [((hasDerivAt_id' t).sub_const y).smul_const u |>.deriv, one_smul]
  refine ⟨finish y g, finish_reg _ ((step_contDiff ..).smul
    ((contDiff_id.sub contDiff_const).smul contDiff_const)), finish_compact
      (a := y - 2) (fun _ h => by simp [g, step_zero hy h]) _, ?_⟩
  rw [e.eq_of_nhds, e.deriv_eq, e.deriv.deriv_eq, d]; simp [f]

/-- By testing a pure velocity, stability before projection
(hence `extract` doesn't disturb our TT calculation). -/
theorem stable_velocity {y} (hy : y ≤ s.p.d) (u : c.Panel) :
    c.Stable (c.post (s.chartLin y) (s.movingL y u)) := by
  obtain ⟨H, r, b, v, d, a⟩ := test_velocity y u (s.k 8)
  have h := s.profile_stable (s.einLin (s.wave H)) y
  simpa only [s.profile_ein r b hy, v, d, a, map_zero, zero_add, add_zero] using h

theorem mat_chart_one (y) (i) :
    mat (s.chartJet y) (.one i) = pd i s.chartG (point y) := by
  rw [chartJet, mat_jet, one_pow, one_smul]; rfl

/-- Indicial identity at either horizon. -/
theorem low1_horizon {y : ℝ} (hy : y ≤ s.p.d) (hq : s.p.q y = 0)
    {u : c.Panel} (hu : c.TF u = u) :
    c.TF (s.low1 y u) =
      (deriv s.p.q y + s.t y) • u - s.t y • c.ω • c.K u := by
  rw [low1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  apply c.panel_ext; intro v
  rw [c.TF_val, c.val_extract _ (s.stable_velocity hy _), tt_evol]
  rw [c.post_apply, chartLin, fderiv_E, map_sub, map_smul, map_smul, map_smul, sub_apply,
    smul_apply, smul_apply, smul_apply, c.K_val]
  have m : s.model y = radialG 0 (s.t y) (s.p.a y) := by rw [model, hq]
  have e w : tt (c.val u w) = c.val u w := by rw [← c.TF_val, hu]
  have t2 := s.unit_model y
  rw [hq, mul_zero, zero_mul, add_zero] at t2
  have a : mat (s.frozen y u v) .val = c.val u v := by
    change s.shapeOp (point y) u v = _
    rw [shape_point]
  refine (tt_velocity
    (by rw [met_chartJet, s.chartG_point hy, m])
    t2 (by rw [mat_chart_one, s.chartG_s hy, m])
    (by rw [mat_chart_one, s.chartG_y hy, dyModel])
    (fun i hi => by rw [mat_chart_one, s.chartG_ang hy i hi])
    (s.frozen y u v) (by rw [a, ← e]; exact tt_ang _)
    (fun i => s.shape_pd_ang _ i hu v)).trans ?_
  have d : mat (s.frozen y u v) (.one 0) = _ := s.shape_s y u v
  rw [a, d, map_add, map_smul, map_smul, e, e]
  module

end Ctx
end

/-!
## Euler inversion and metric parametrix

All estimates are local from the left of a given radius z, on
shrinking intervals [l, z].

First, inversion for the indicial operator on pure TT velocity.
Normalized form:

    (y-z)∂ D + b•D + k•K D = g

with b strictly negative. Integrate along the dilation flow for
finite T, using the integrating factor

    U(t) = exp(b t) swing K (k t),

to get a globally smooth function with the right support. The
residual endpoint error decays as T tends to infinity.
This handles the singular block; to correct for any remaining
bounded errors outside that block we can use the usual nonsingular
parametrix (frozen principal part and primitives).

We work with sequences; properties and limits along the ultrafilter
as in `Short`.
-/

open scoped Price
open Filter Set Topology Real

section
variable {c : Color} {z : ℝ}

/-- Smooth sequences bounded on shrinking intervals, with support
starting no earlier than y=a. -/
structure Input (l : ℋ ℝ) (z : ℝ) (a : ℋ ℝ) (f : ℋ (ℝ → c.Panel)) : Prop where
  reg : Ev (Reg ⊤ f ∧ Early a f)
  bnd : BoundOn l z f

variable {l a : ℋ ℝ} {f g : ℋ (ℝ → c.Panel)}

theorem Input.zero : Input l z a (fun _ => (0 : c.Panel)) :=
  ⟨Ev.all ⟨contDiff_const, fun _ _ => rfl⟩, fun _ _ => Bound.zero⟩

theorem Input.map (hf : Input l z a f) (L : c.Panel →L[ℝ] c.Panel) :
    Input l z a (fun y => L (f y)) :=
  ⟨hf.reg.mono fun r => ⟨L.contDiff.comp r.1, fun y hy => by simp only [r.2 y hy, map_zero]⟩,
    fun y hy => (hf.bnd y hy).map L⟩

theorem Input.sub (hf : Input l z a f) (hg : Input l z a g) :
    Input l z a (fun y => f y - g y) :=
  ⟨(hf.reg.and hg.reg).mono fun r =>
    ⟨r.1.1.sub r.2.1, fun y hy => by simp only [r.1.2 y hy, r.2.2 y hy, sub_self]⟩,
    fun y hy => (hf.bnd y hy).sub (hg.bnd y hy)⟩

end

structure Euler where
  z : ℝ
  b : ℝ
  k : ℝ
  neg : b < 0

namespace Euler
variable (e : Euler) {c : Color}

def flow (y t : ℝ) := e.z + (y - e.z) * exp t
def U (t : ℝ) : c.Panel →L[ℝ] c.Panel :=
  exp (e.b * t) • swing c.K (e.k * t)

theorem U_zero (v : c.Panel) : e.U 0 v = v := by simp [U, swing_zero]

theorem U_add (t u) (v : c.Panel) :
    e.U (t + u) v = e.U t (e.U u v) := by
  rw [U, U, U, smul_apply, smul_apply, smul_apply, map_smul, mul_add, mul_add,
    exp_add, mul_smul, swing_add _ c.K_K]

theorem U_reg (c : Color) : Reg ⊤ (e.U (c := c)) :=
  (contDiff_const.mul contDiff_id).exp.smul
    ((swing_smooth _).comp (contDiff_const.mul contDiff_id))

def gen : c.Panel →L[ℝ] c.Panel :=
  e.b • .id ℝ _ + e.k • c.K

theorem U_der (c : Color) : HasDerivAt (e.U (c := c)) e.gen 0 := by
  have s0 : swing c.K 0 = .id ℝ _ := ContinuousLinearMap.ext (swing_zero _)
  have d := ((hasDerivAt_id' (0 : ℝ)).const_mul e.b).exp.smul
    ((deriv_swing _ c.K_K (e.k * 0)).scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul e.k))
  simpa [U, gen, s0, Function.comp_def, add_comm] using! d

theorem U_bound (t) (v : c.Panel) :
    ‖e.U t v‖ ≤ exp (e.b * t) * ((1 + ‖c.K‖) * ‖v‖) := by
  rw [U, smul_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_swing ..) (norm_nonneg _))

theorem TF_U (t) (v : c.Panel) :
    c.TF (e.U t v) = e.U t (c.TF v) := by
  rw [U, smul_apply, smul_apply, swing_apply, swing_apply,
    map_smul, map_add, map_smul, map_smul, c.TF_K]

theorem flow_zero (y) : e.flow y 0 = y := by simp [flow]

theorem flow_add (y t u) : e.flow y (t + u) = e.flow (e.flow y t) u := by
  unfold flow; rw [exp_add]; ring

theorem flow_le {y t} (hy : y ≤ e.z) (ht : 0 ≤ t) : e.flow y t ≤ y := by
  unfold flow; price [one_le_exp_iff.mpr ht]

theorem flow_der (y) : HasDerivAt (e.flow y) (y - e.z) 0 := by
  simpa only [exp_zero, mul_one] using! ((Real.hasDerivAt_exp 0).const_mul (y - e.z)).const_add e.z

def go (g : ℝ → c.Panel) (y t) := e.U t (g (e.flow y t))

/-- Euler parametrix with finite cutoff time T. -/
def solution (T) (g : ℝ → c.Panel) (y) := -∫ t in 0..T, e.go g y t

section
variable {g : ℝ → c.Panel} (hg : Reg ⊤ g)
include hg

theorem go_reg : Reg ⊤ (fun a : ℝ × ℝ => e.go g a.2 a.1) :=
  ((e.U_reg _).comp contDiff_fst).clm_apply (hg.comp (show
    Reg ⊤ (fun a : ℝ × ℝ => e.flow a.2 a.1) by unfold Reg flow; fun_prop))

theorem go_cont (y) : Continuous (e.go g y) :=
  (e.go_reg hg).continuous.comp (continuous_id.prodMk continuous_const)

theorem solution_reg (T) : Reg ⊤ (e.solution T g) :=
  reg_of fun _ => (reg_integral _ _ (fun _ => (e.go_reg hg).at')).neg

theorem solution_TF (h : ∀ y, c.TF (g y) = g y) (T y) :
    c.TF (e.solution T g y) = e.solution T g y := by
  rw [solution, map_neg, ← c.TF.intervalIntegral_comp_comm
    ((e.go_cont hg _).intervalIntegrable ..)]
  simp_rw [go, TF_U, h]

theorem slide (T y v) :
    e.U v (e.solution T g (e.flow y v)) = -∫ t in 0..T, e.go g y (t + v) := by
  rw [solution, map_neg, ← (e.U v).intervalIntegral_comp_comm
    ((e.go_cont hg _).intervalIntegrable ..)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [go, go, add_comm, flow_add, U_add]

/-- Residual is just an endpoint term, by differentiating the
shift identity `slide`. -/
theorem equation (T y) :
    (y - e.z) • deriv (e.solution T g) y + e.gen (e.solution T g y) =
      g y - e.go g y T := by
  have l := (e.U_der c).clm_apply
    (((e.solution_reg hg T).diff' le_top).hasDerivAt.scomp 0 (e.flow_der y))
  simp only [Function.comp_def, e.slide hg, U_zero, flow_zero] at l
  have eq := l.unique (slide_der T (e.go_cont hg y)).neg
  rw [add_comm]
  simpa only [neg_sub, show e.go g y 0 = g y by rw [go, flow_zero, U_zero]] using eq

theorem bounds {M} (hM : ∀ y ≤ e.z, ‖g y‖ ≤ M)
    {T} (hT : 0 ≤ T) {y} (hy : y ≤ e.z) :
    ‖e.solution T g y‖ ≤ -(e.b⁻¹) * ((1 + ‖c.K‖) * M) ∧
      ‖e.go g y T‖ ≤ exp (e.b * T) * ((1 + ‖c.K‖) * M) := by
  have h t (ht : 0 ≤ t) : ‖e.go g y t‖ ≤ exp (e.b * t) * ((1 + ‖c.K‖) * M) := by
    refine (e.U_bound _ _).trans ?_
    gcongr
    exact hM _ ((e.flow_le hy ht).trans hy)
  refine ⟨?_, h T hT⟩
  have : 0 ≤ M := (norm_nonneg _).trans (hM _ hy)
  rw [solution, norm_neg]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans
    (le_trans ?_ (integral_decay e.neg (by positivity) T))
  exact intervalIntegral.integral_mono_on hT ((e.go_cont hg _).norm.intervalIntegrable ..)
    ((by fun_prop : Continuous _).intervalIntegrable ..) fun t ht => h t ht.1

omit hg in
theorem solution_early {a} (ha : a ≤ e.z) (h : Early a g) {T} (hT : 0 ≤ T) :
    Early a (e.solution T g) := by
  intro y hy
  rw [solution, intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · rw [uIcc_of_le hT]
    intro t ht
    rw [go, h _ ((e.flow_le (hy.trans ha) ht.1).trans hy), map_zero]
end

theorem solve_short {l a : ℋ ℝ} {g : ℋ (ℝ → c.Panel)}
    (ha : Near l e.z a) (h : Input l e.z a g)
    (tf : Ev (∀ y, c.TF (g y) = g y)) :
    ∃ v : ℋ (ℝ → c.Panel), Input l e.z a v ∧ Ev (∀ y, c.TF (v y) = v y) ∧
      TinyOn l e.z (fun y => (y - e.z) • deriv v y + e.gen (v y) - g y) := by
  have hg := h.reg
  obtain ⟨M, Mpos, hM⟩ := h.bnd.bound
  have allM : Ev (∀ y ≤ e.z, ‖g y‖ ≤ M) := by
    evt [ha, hg, hM]
    intro y hy
    rcases le_total l y with ge | le
    · exact hM y ⟨ge, hy⟩
    · rw [hg.2 y (le.trans ha.1), norm_zero]
      exact Mpos.le
  refine ⟨e.solution bigSeq g, ⟨?_, ?_⟩, ?_, ?_⟩
  · evt [ha, hg]
    exact ⟨e.solution_reg hg.1 _, e.solution_early ha.2 hg.2 bigSeq_pos.le⟩
  · intro y hy
    refine (Bound.const (-(e.b⁻¹) * ((1 + ‖c.K‖) * M))).of_le ?_
    evt [hg, hy, allM]
    exact (e.bounds hg.1 allM bigSeq_pos.le hy.2).1
  · evt [hg, tf]
    exact e.solution_TF hg.1 tf _
  · intro y hy
    have ht : Tiny (exp (e.b * bigSeq)) :=
      tendsto_exp_atBot.comp (bigSeq_lim.const_mul_atTop_of_neg e.neg)
    refine Tiny.of_le (ht.mul (Bound.const ((1 + ‖c.K‖) * M))) ?_
    evt [hg, hy, allM]
    rw [e.equation hg.1, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact (e.bounds hg.1 allM bigSeq_pos.le hy.2).2

end Euler

namespace Ctx
variable (s : Ctx) {c : Color} {z : ℝ}

/-! Horizons have indicial damping in the backwards problem. -/

theorem horizon_rate (h : s.p.q z = 0) :
    deriv s.p.q z ≠ 0 ∧ (deriv s.p.q z + s.t z) / deriv s.p.q z < 0 := by
  rw [← s.shape.pb, mul_eq_zero] at h
  rcases h with hp | hb
  · obtain rfl := s.shape.p_zero.mp hp
    have hd := s.q'_d
    unfold t
    price
  · obtain rfl := s.shape.b_zero.mp hb
    have hp := s.shape.ab s.p.c
    rw [hb, mul_zero] at hp
    have hc := s.q'_c
    unfold t
    price

def horizonEuler (c : Color) (h : s.p.q z = 0) : Euler where
  z := z
  b := (deriv s.p.q z + s.t z) / deriv s.p.q z
  k := (-s.t z * c.ω) / deriv s.p.q z
  neg := (s.horizon_rate h).2

theorem horizonEuler_gen (hz : z ≤ s.p.d) (h : s.p.q z = 0)
    {u : c.Panel} (hu : c.TF u = u) :
    deriv s.p.q z • (s.horizonEuler c h).gen u = c.TF (s.low1 z u) := by
  rw [s.low1_horizon hz h hu, Euler.gen, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  dsimp only [horizonEuler]
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (s.horizon_rate h).1,
    mul_div_cancel₀ _ (s.horizon_rate h).1, neg_mul, neg_smul, mul_smul]
  rfl

theorem TF_der {v : ℝ → c.Panel} (hv : Reg ⊤ v) (h : ∀ x, c.TF (v x) = v x) (y) :
    c.TF (deriv v y) = deriv v y := by
  have d := (hv.diff' (x := y) le_top).hasDerivAt
  have e := c.TF.hasFDerivAt.comp_hasDerivAt y d
  rw [show ⇑c.TF ∘ v = v from funext h] at e
  exact e.unique d

/-- Error identity at a horizon for the pair proposed in
`frozenSolve`. It consists of a small quasilinear-coefficient
error on the TT block and an Euler parametrix error. -/
theorem horizonStep (hz : z ≤ s.p.d) (h : s.p.q z = 0)
    {v : ℝ → c.Panel} (hv : Reg ⊤ v) (ht : ∀ y, c.TF (v y) = v y)
    (y) (f : c.Panel) :
    c.principal (s.p.q y) (deriv v y) + s.low1 z (v y) +
        c.principal (s.p.q z) (c.solve (s.p.q z) (f - s.low1 z (v y))) - f =
      (dslope s.p.q z y - deriv s.p.q z) • ((y - z) • deriv v y) +
      deriv s.p.q z • ((y - z) • deriv v y + (s.horizonEuler c h).gen (v y) -
        (deriv s.p.q z)⁻¹ • c.TF f) := by
  have d := sub_smul_dslope s.p.q z y
  rw [smul_eq_mul, h, sub_zero, mul_comm] at d
  rw [← TF_der hv ht y, c.principal_TF, c.principal_solve, map_sub,
    sub_smul, smul_smul, d, smul_sub (deriv _ _), smul_inv_smul₀ (s.horizon_rate h).1,
    smul_add, s.horizonEuler_gen hz h (ht y)]
  abel

def fullSolve (q : ℝ) : c.Panel →L[ℝ] c.Panel :=
  c.solve q + q⁻¹ • c.TF

theorem principal_full {q : ℝ} (hq : q ≠ 0) (u : c.Panel) :
    c.principal q (fullSolve q u) = u := by
  rw [fullSolve, add_apply, smul_apply, map_add, map_smul, c.principal_solve,
    c.principal_TF, inv_smul_smul₀ hq, sub_add_cancel]

variable {l a : ℋ ℝ} {f : ℋ (ℝ → c.Panel)}

/-- Solve to within infinitesimals, with coefficients frozen at z
except for the singular part: supply both a bounded velocity v
(the singular part, zero if z isn't a horizon) and a bounded
acceleration w (regular correction). -/
theorem frozenSolve (hz : z ≤ s.p.d) (hs : Short l z) (ha : Near l z a)
    (hf : Input l z a f) :
    ∃ v w : ℋ (ℝ → c.Panel), Input l z a v ∧ Input l z a w ∧
      TinyOn l z (fun y => c.principal (s.p.q y) (deriv v y) +
        s.low1 z (v y) + c.principal (s.p.q z) (w y) - f y) := by
  by_cases hn : s.p.q z ≠ 0
  · refine ⟨(fun _ => 0), _, Input.zero, hf.map (fullSolve (s.p.q z)), fun _ _ => ?_⟩
    exact Tiny.of_eq (Ev.all (by simp [principal_full hn]))
  have h := not_ne_iff.mp hn
  let d := deriv s.p.q z
  -- Singular case: TT velocity from Euler inversion.
  let e := s.horizonEuler c h
  let g : ℋ (ℝ → c.Panel) := fun y => d⁻¹ • c.TF (f y)
  have hg : Input l z a g := hf.map (d⁻¹ • c.TF)
  obtain ⟨v, hv, tf, vt⟩ := e.solve_short ha hg
    (Ev.all fun _ => by simp only [g, map_smul, c.TF_TF])
  -- Correct in the regular block; apply the error identity.
  refine ⟨v, _, hv, (hf.sub (hv.map (s.low1 z))).map (c.solve (s.p.q z)), fun y hy => ?_⟩
  have error : Tiny ((y - z) • deriv v y + e.gen (v y) - g y) := vt y hy
  have bv : Bound ((y - z) • deriv v y) :=
    ((error.bound.add (hg.bnd y hy)).sub ((hv.bnd y hy).map e.gen)).congr
      (Ev.all (by intro; abel))
  have slope : Cv (dslope s.p.q z y) d := by
    have hcv := (hs.limit hy).post (continuousAt_dslope_same.mpr
      (s.qReg.diff' (s.low 1 _)))
    rwa [dslope_same] at hcv
  exact (((Tiny.sub_cv slope cv_const).smul bv).add ((Bound.const d).smul_tiny error)).congr
    ((hv.reg.and tf).mono fun r => (s.horizonStep hz h r.1.1 r.2 y _).symm)

/-! ## Integrate to get actual profiles -/

/-- Approximate inversion of the first-order part on velocities. -/
theorem solveSpeed (hz : z ≤ s.p.d) (hs : Short l z) (ha : Near l z a)
    (hf : Input l z a f) :
    ∃ u : ℋ (ℝ → c.Panel), Input l z a u ∧
      TinyOn l z (fun y => c.principal (s.p.q y) (deriv u y) + s.low1 y (u y) - f y) := by
  obtain ⟨v, w, hv, hw, e⟩ := s.frozenSolve hz hs ha hf
  have pw := hw.bnd.prim hs
  refine ⟨v + prim l w, ⟨?_, fun y hy => (hv.bnd y hy).add (pw y hy).bound⟩, ?_⟩
  · evt [ha, hv.reg, hw.reg] with ha r k
    exact ⟨r.1.add (prim_reg _ k.1),
      fun y hy => by rw [Pi.add_apply, r.2 y hy, k.2.prim ha.1 y hy, add_zero]⟩
  · intro y hy
    have lim := hs.limit hy
    have pLim : Cv (c.principal (s.p.q y)) (c.principal (s.p.q z)) :=
      (lim.post s.qReg.continuous.continuousAt).post c.continuous_principal.continuousAt
    have l1 := lim.post (s.low1_reg c).continuous.continuousAt
    have ep := (Tiny.sub_cv pLim cv_const).ap (hw.bnd y hy)
    have ev := (Tiny.sub_cv l1 cv_const).ap (hv.bnd y hy)
    have ew := (Bound.of_cv l1).apTiny (pw y hy)
    apply ((((e y hy).add ep).add ev).add ew).congr
    evt [hv.reg, hw.reg] with r k
    rw [deriv_add (r.1.diff' le_top) ((prim_reg _ k.1).diff' le_top),
      prim_der _ k.1.continuous, Pi.add_apply, map_add, map_add, sub_apply, sub_apply]
    abel

/-- Profiles of metric pulses for the short step. -/
public structure WaveSeq (l : ℋ ℝ) (z : ℝ) (H : ℋ (ℝ → c.Panel)) : Prop where
  reg : Ev (Reg ⊤ H ∧ Compact H ∧ ∃ a > l, Early a H)
  tiny : TinyOn l z H
  bnd : BoundOn l z (deriv H)

theorem solveInput (hz : z ≤ s.p.d) (hs : Short l z) (ha : Ev (a ∈ Ioc l z))
    (hf : Input l z a f) :
    ∃ H : ℋ (ℝ → c.Panel), WaveSeq l z H ∧
      TinyOn l z (fun y => s.op H y - f y) := by
  obtain ⟨u, hu, e⟩ := s.solveSpeed hz hs (ha.mono fun h => ⟨h.1.le, h.2⟩) hf
  let H : ℋ (ℝ → c.Panel) := finish z (prim l u)
  have t : TinyOn l z H := fun _ hy =>
    (hu.bnd.prim hs _ hy).congr (Ev.mono hy fun k => (finish_near k.2 _).eq_of_nhds.symm)
  have d (y : ℋ ℝ) (hy : Near l z y) : Ev (deriv H =ᶠ[𝓝 y] u) := by
    evt [hy, hu.reg] with hy r
    simpa only [prim_der _ r.1.continuous] using (finish_near hy.2 (prim l u)).deriv
  refine ⟨H, ⟨?_, t, ?_⟩, ?_⟩
  · evt [ha, hu.reg] with ha r
    have b := r.2.prim ha.1.le
    exact ⟨finish_reg _ (prim_reg _ r.1), finish_compact b _, a, ha.1, b.finish _⟩
  · exact fun y hy => (hu.bnd y hy).congr ((d y hy).mono fun k => k.eq_of_nhds.symm)
  · intro y hy
    have lim := (hs.limit hy).post (s.low0_reg c).continuous.continuousAt
    apply ((e y hy).add ((Bound.of_cv lim).apTiny (t y hy))).congr
    evt [d y hy] with k
    rw [op, k.eq_of_nhds, k.deriv_eq]; abel

/-- Metric part of the local step. -/
public theorem approxEin (hz : z ≤ s.p.d) (hs : Short l z)
    (hf : Ev (Continuous f ∧ Early l f)) (hb : BoundOn l z f) :
    ∃ H : ℋ (ℝ → c.Panel), WaveSeq l z H ∧
      TinyOn l z (fun y => s.panel (s.einLin (s.wave H)) y - f y) := by
  have ex : Ev (∃ (a : ℝ) (g : ℝ → c.Panel),
      a ∈ Ioc l z ∧ (Reg ⊤ g ∧ Early a g) ∧ (∀ y, ‖g y - f y‖ ≤ smallSeq)) := by
    evt [hs.lt, hf] with h hf
    obtain ⟨a, ha, g, r, k, e⟩ := hf.2.approx hf.1 smallSeq_pos h
    exact ⟨a, g, ha, ⟨r, k⟩, e⟩
  obtain ⟨a, h⟩ := Ev.exists_iff.mp ex
  obtain ⟨g, k⟩ := Ev.exists_iff.mp h
  obtain ⟨ha, r, e⟩ : Ev (a ∈ Ioc l z) ∧ Ev (Reg ⊤ g ∧ Early a g) ∧ _ :=
    (Ev.and_iff.trans (and_congr_right' Ev.and_iff)).mp k
  have t (y : ℋ ℝ) : Tiny (g y - f y) := Tiny.of_le smallSeq_tiny (e.mono fun h => h y)
  have bg : BoundOn l z g :=
    fun y hy => ((t y).bound.add (hb y hy)).congr (Ev.all (sub_add_cancel _ _))
  obtain ⟨H, hw, hH⟩ := s.solveInput hz hs ha (show Input l z a g from ⟨r, bg⟩)
  refine ⟨H, hw, fun y hy => ((hH y hy).add (t y)).congr ?_⟩
  evt [hy, hw.reg] with hy hr
  rw [s.einLin_wave (hr.1.lower le_top) hr.2.1 (hy.2.trans hz), sub_add_sub_cancel]

end Ctx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
