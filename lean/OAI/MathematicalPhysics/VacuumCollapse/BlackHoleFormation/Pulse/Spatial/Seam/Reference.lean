module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.RefMap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRot
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Delay
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Initial gauge and reference seam

`initialG` sets a gauge matrix using past connection fields; it
enforces the tangential initial condition (`initialG_top` and
`Lit.initial_tangent`). We also define `referenceG` (the
model gauge) and compute the differential of `reference`
(the model coordinate change). Gauges will be used in the
same direction as in `actN`: with past fields as input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped AP.CR AP.Reg

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt
open AP.Bundle

/-! ## Algebraic gauge choice on the initial cut

We derive the gauge from the tangential part of the condition
on the 00-entry of the coframe. First adapt it to the angle
spheres, solving the two real equations for a complex parameter
`beta`. Then normalize on the remaining tangential direction
(along x=1), using the reference map as coordinate change there.
-/

section Init

def ampl (F : ℝ) : ℝ := (Real.sqrt F)⁻¹

/-- The gauge matrix used both initially and as a reference.
`F` sets a positive normalization and the top row is
`ampl F` times the row (b,1). -/
def gauss (F : ℝ) (b : ℂ) : M2 :=
  ampl F • mat b 1 (b * conj b - F) (conj b)

lemma ampl_id {F} (h : 0 < F) : ampl F ^ 2 = F⁻¹ := by
  rw [ampl, inv_pow, Real.sq_sqrt h.le]

lemma ampl_sq {F} (h : 0 < F) : ampl F ^ 2 * F = 1 := by
  rw [ampl_id h, inv_mul_cancel₀ h.ne']

attribute [local irreducible] ampl in
lemma det_gauss {F} (h : 0 < F) (b) : (gauss F b).det = 1 := by
  apring [ampl_sq h]

variable (x : ℝ) (s : Conn)

/-- Solve k₁ + β conj(z₂) + conj(β) z₁ = 0. -/
def beta : ℂ :=
  let z := zr x s
  let k := kr x s
  (det x s)⁻¹ • (z 2 * k 1 - z 1 * conj (k 1))

/-- Coefficient of dt in adapted null covector. -/
def lilt : ℝ :=
  let b := beta x s
  x⁻¹ * ((kr x s 0).re + 2 * (conj b * zr x s 0).re) + Complex.normSq b

variable {x s}

/-- Normalization at the initial cut; F = 1/2 - w. -/
def boost (F x : ℝ) (s : Conn) : ℝ :=
  lilt x s + (1 - lilt x s * F⁻¹)

def initialG (F x : ℝ) (s : Conn) := gauss (boost F x s) (beta x s)

section
attribute [local irreducible] ampl zr kr det

lemma beta_spec (hd : det x s ≠ 0) :
    kr x s 1 + beta x s * conj (zr x s 2) + conj (beta x s) * zr x s 1 = 0 := by
  apring [mul_inv_cancel₀ hd, det_eq x s]

attribute [local irreducible] beta

lemma top_act (hd : det x s ≠ 0) (t d : ℝ) (z : ℂ) (F : ℝ) :
    (actN (gauss F (beta x s)) (evalN x s t d z)).a =
      (-ampl F ^ 2 * (x⁻¹ ^ 2 * d + lilt x s * t) : ℝ) := by
  apring [kr_rc x s, beta_spec hd]

end

/-- Tangential normalization. Here x is the past x-coordinate at
the image of the initial cut; it is also the v ratio there.
`t` denotes the future dt component. -/
lemma initialG_top (hx : x ≠ 0) (hd : det x s ≠ 0) {F}
    (hb : 0 < boost F x s)
    (u : Q) (t : ℝ) (e : Pt)
    (ht : x * e.t = -t + t * F⁻¹)
    (he : e.x - x * e.t = -x * t) :
    (x • actN (initialG F x s) ((encode x u s).2 e)).a = t := by
  rw [encode_N hx, he, initialG]
  rw [show ∀ y : M2, (x • y).a = x • y.a from fun _ => rfl, top_act hd]
  have h : x * (x⁻¹ ^ 2 * (-x * t) + lilt x s * e.t) = -(boost F x s * t) := by
    calc
      _ = -(x * x⁻¹) ^ 2 * t + lilt x s * (x * e.t) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx, ht, boost]; ring
  rw [Complex.real_smul, ← Complex.ofReal_mul, mul_left_comm, h,
    neg_mul_neg, ← mul_assoc, ampl_sq hb, one_mul]

section
variable {c : ℂ} (hc : c ≠ 0)
include hc

attribute [local irreducible] zr kr det rot ampl

lemma beta_turn (x) (s : Conn) : beta x (s.turn c) = rot c * beta x s := by
  unfold beta
  dsimp only
  rw [det_turn hc, zr_turn hc, zr_turn hc, kr_turn hc,
    show 1 + wt 2 = 2 from rfl, show 1 + wt 1 = 0 from rfl, show wt 1 = -1 from rfl,
    zpow_neg, zpow_one, zpow_zero, zpow_ofNat, ← conj_rot]
  apring [rot_unit hc]

attribute [local irreducible] beta

lemma lilt_turn (x) (s : Conn) : lilt x (s.turn c) = lilt x s := by
  unfold lilt
  dsimp only
  rw [beta_turn hc, kr_turn hc, zr_turn hc,
    show 1 + wt 0 = 1 from rfl, show wt 0 = 0 from rfl, zpow_one, zpow_zero]
  apring [rot_unit hc]

lemma boost_turn (F x) (s : Conn) : boost F x (s.turn c) = boost F x s := by
  rw [boost, boost, lilt_turn hc]

lemma gauss_rot (F b) :
    gauss F (rot c * b) = Weight.twist (rot c) (gauss F b) := by
  apring [rot_unit hc]

lemma initialG_turn (F x) (s : Conn) :
    initialG F x (s.turn c) = Weight.twist (rot c) (initialG F x s) := by
  rw [initialG, initialG, beta_turn hc, boost_turn hc, gauss_rot hc]

end

breg cd_ampl [ℝ] : ampl if (fun F => 0 < F) := by
  intro _ _ _ _ _ _ h hF
  exact (h.sqrt hF.ne').inv (Real.sqrt_pos.mpr hF).ne'

breg cd_gauss [ℝ, ℂ] : gauss if (fun F _ => 0 < F) := by
  intros; unfold gauss; ap_reg; assumption

breg cd_beta [ℝ, Conn] : beta if (fun x s => det x s ≠ 0) := by
  intros; unfold beta; ap_reg; assumption

breg cd_lilt [ℝ, Conn] : lilt if (fun x s => x ≠ 0 ∧ det x s ≠ 0) := by
  intros; rename_i h; unfold lilt
  ap_reg <;> first | exact h.1 | exact h.2

breg cd_boost [ℝ, ℝ, Conn] : boost if (fun F x s => F ≠ 0 ∧ x ≠ 0 ∧ det x s ≠ 0) := by
  intros; rename_i h; unfold boost
  ap_reg <;> first | exact h.1 | exact h.2

breg cd_initialG [ℝ, ℝ, Conn] : initialG
    if (fun F x s => 0 < boost F x s ∧ F ≠ 0 ∧ x ≠ 0 ∧ det x s ≠ 0) := by
  intros; rename_i h; unfold initialG
  ap_reg <;> first | exact h.1 | exact h.2 | exact h.2.2.2

end Init

/-! ## Reference seam parameters -/

section Model
open SmoothBranching

/-- F = 1/2 - w. -/
def gap (m x : ℝ) : ℝ := 1 / 2 - m * x

def red (p : Pt) := gap (mass p) p.x

lemma red_eq (p) : red p = 1 / 2 - p.ap.w := by rw [red, gap, ap_w, mul_comm]

/-- (K, height); model uses the second slot multiplied by i. -/
abbrev KH := ℂ × ℝ

def axis (a : V 3) (u : Q) : KH :=
  (-3 * axial a u, -3 * (a ⬝ᵥ n u))

def spinPair (a : V 3) (m : ℝ) (u : Q) : KH := m ^ 2 • axis a u

def kh (a : V 3) (p : Pt) := spinPair a (mass p) p.q

def ih (k : KH) : ℂ := I * k.2

def bias (x : ℝ) (k : KH) := (x ^ 2 / 2) • k.1

def refB (a : V 3) (p : Pt) := bias p.x (kh a p)

/-- Reference gauge. -/
def referenceG (a : V 3) (p : Pt) := gauss (red p) (refB a p)

/-- Radial fiber phase. -/
def phase (F x : ℝ) (k : KH) := (-(x * F⁻¹) / 3) • ih k

def phaseAt (a : V 3) (p : Pt) := phase (red p) p.x (kh a p)

/-- v ratio of the reference seam map. -/
def refR (p : Pt) := refV p * mass p

/-- Point in the domain where we use the reference map and gauge. -/
structure Lit (p : Pt) : Prop where
  x : 0 < p.x
  q : p.q ≠ 0
  red_pos : 0 < red p
  v : 0 < refV p

breg cd_gap [ℝ, ℝ] : gap := by intros; unfold gap; ap_reg
breg cd_red [Pt] : red := by intros; unfold red; ap_reg

breg cd_axis [V 3, Q] : axis if (fun _ u => u ≠ 0) := by
  intro _ _ _ _ x a u ha hu h0
  have : ContDiffAt ℝ _ (fun y => axial (a y) (u y)) x :=
    (contDiffAt_axial_uncurry h0 _).comp x (f := fun y => (a y, u y)) (ha.prodMk hu)
  unfold axis dotProduct; ap_reg [contDiffAt_n]; assumption

breg cd_spinPair [V 3, ℝ, Q] : spinPair if (fun _ _ u => u ≠ 0) := by
  intros; unfold spinPair; ap_reg; assumption

breg cd_kh [V 3, Pt] : kh if (fun _ (p : Pt) => p.q ≠ 0) := by
  intros; unfold kh; ap_reg; assumption

breg cd_ih [KH] : ih := by intros; unfold ih; ap_reg
breg cd_bias [ℝ, KH] : bias := by intros; unfold bias; ap_reg

breg cd_refB [V 3, Pt] : refB if (fun _ (p : Pt) => p.q ≠ 0) := by
  intros; unfold refB; ap_reg; assumption

breg cd_referenceG [V 3, Pt] : referenceG if (fun _ p => 0 < red p ∧ p.q ≠ 0) := by
  intros; rename_i h; unfold referenceG; ap_reg <;> first | exact h.1 | exact h.2

breg cd_phase [ℝ, ℝ, KH] : phase if (fun F _ _ => F ≠ 0) := by
  intros; unfold phase; ap_reg; assumption

breg cd_phaseAt [V 3, Pt] : phaseAt if (fun _ p => red p ≠ 0 ∧ p.q ≠ 0) := by
  intros; rename_i h; unfold phaseAt; ap_reg <;> first | exact h.1 | exact h.2

lemma refR_pos_iff (p) : 0 < refR p ↔ 0 < refV p :=
  mul_pos_iff_of_pos_right (Real.exp_pos _)

lemma ref_t (a p) : (reference a p).t = Real.log (refV p) := rfl

lemma ref_x (a p) : (reference a p).x = refR p * p.x := by
  change refV p * p.ap.w = _
  rw [ap_w, refR, mul_assoc, mul_comm p.x]

lemma ref_q (a p) :
    (reference a p).q = rotLift a (Handoff.turn p.ap.w) p.q := rfl

lemma ref_swing (a c p) : reference a (swing c p) = swing c (reference a p) :=
  reference_turn a c p

lemma phaseAt_swing {c : ℂ} (hc : c ≠ 0) (a p) :
    phaseAt a (swing c p) = phaseAt a p := by
  simp only [phaseAt, phase, ih, kh, spinPair, Prod.smul_snd, axis]
  rw [show (swing c p).q = c • p.q from rfl, n_smul hc]
  rfl

namespace Lit

variable {p : Pt} (h : Lit p)
include h

lemma valid : Valid p.x p.q := ⟨h.x.ne', h.q⟩

lemma w : p.ap.w ≠ 0 := ap_w_ne p h.x.ne'

lemma gap2 : 1 - 2 * p.ap.w ≠ 0 :=
  Handoff.gap_ne (sub_pos.mp (red_eq p ▸ h.red_pos))

lemma r : 0 < refR p := (refR_pos_iff p).mpr h.v

lemma ratio_ref (a) : ratio p (reference a p) = refR p := by
  rw [ratio, ref_t, Real.exp_sub, Real.exp_log h.v, refR, mass, Real.exp_neg, div_eq_mul_inv]

lemma mass_ref (a) : mass (reference a p) = mass p * (refR p)⁻¹ := by
  rw [← mass_ratio p, h.ratio_ref]

lemma ref_valid (a) : Valid (reference a p).x (reference a p).q :=
  ⟨by rw [ref_x]; exact mul_ne_zero h.r.ne' h.x.ne', rotLift_ne_zero _ _ h.q⟩

lemma detG (a) : (referenceG a p).det = 1 := det_gauss h.red_pos _

end Lit

@[ap_reg] lemma Lit.cd_ref {p : Pt} (h : Lit p) {n : ℕ∞ω} (a) :
    ContDiffAt ℝ n (reference a) p :=
  contDiffAt_reference a h.w h.gap2 h.v.ne'

end Model

/-! ## Reference-map differentials -/

section Reference

def dlt (x : ℝ) (d : Pt) := d.x - x * d.t

/-- Past dt scaled by the ratio. -/
def mirrorY (F x t d : ℝ) := -t - F⁻¹ * x⁻¹ ^ 2 * d

lemma diff_ap (p) : DifferentiableAt ℝ Pt.ap p :=
  (show ContDiffAt ℝ 1 Pt.ap p from by ap_reg).differentiableAt one_ne_zero

lemma dw_ap (p d) :
    fderiv ℝ (fun y : Pt => y.ap.w) p d = mass p * dlt p.x d := by
  have h := (diff_ap p).hasFDerivAt.fst.snd
  rw [show fderiv ℝ (fun y : Pt => y.ap.w) p = _ from h.fderiv]
  change (fderiv ℝ Pt.ap p d).w = _
  rw [ap_deriv]; rfl

namespace Lit

variable {p : Pt} (h : Lit p)

include h

lemma diff_refV : DifferentiableAt ℝ refV p :=
  (contDiffAt_refV h.w h.gap2).differentiableAt one_ne_zero

lemma diff_ref (a) : DifferentiableAt ℝ (reference a) p :=
  (h.cd_ref a).differentiableAt one_ne_zero

attribute [local irreducible] sizeV mass red in
lemma d_refV (d) :
    mass p * fderiv ℝ refV p d = mirrorY (red p) p.x d.t (dlt p.x d) := by
  have ha := (diff_ap p).hasFDerivAt.fst
  have hd := Handoff.deriv_delay h.w h.gap2
  rw [← red_eq] at hd
  have hc := (hd.comp_hasFDerivAt (f := fun q : Pt => q.ap.w) p ha.snd).sub ha.fst
  rw [show fderiv ℝ refV p = _ from hc.fderiv]
  change mass p * (-((red p)⁻¹ * p.ap.w⁻¹ ^ 2) * (fderiv ℝ Pt.ap p d).w -
      (fderiv ℝ Pt.ap p d).v) = _
  rw [ap_deriv, ap_w, mul_inv]
  apring [size_mass p, mul_inv_cancel₀ (mass_ne p)]

lemma d_ref_t (a d) :
    refR p * (fderiv ℝ (reference a) p d).t =
      mirrorY (red p) p.x d.t (dlt p.x d) := by
  have he := (h.diff_ref a).hasFDerivAt.fst.fst.unique
    (h.diff_refV.hasFDerivAt.log h.v.ne')
  have he' : (fderiv ℝ (reference a) p d).t = (refV p)⁻¹ * fderiv ℝ refV p d :=
    DFunLike.congr_fun he d
  rw [he', refR, mul_comm (refV p), mul_assoc, ← mul_assoc (refV p), mul_inv_cancel₀ h.v.ne',
    one_mul, h.d_refV]

lemma d_ref_delta (a d) :
    dlt (reference a p).x (fderiv ℝ (reference a) p d) =
      refR p * dlt p.x d := by
  have hx : DifferentiableAt ℝ (fun q : Pt => q.ap.w) p := (diff_ap p).fst.snd
  have he := (h.diff_ref a).hasFDerivAt.fst.snd.unique
    (h.diff_refV.hasFDerivAt.mul hx.hasFDerivAt)
  have he' : (fderiv ℝ (reference a) p d).x =
      refV p * fderiv ℝ (fun q : Pt => q.ap.w) p d + p.ap.w * fderiv ℝ refV p d :=
    DFunLike.congr_fun he d
  rw [dlt, he', dw_ap, ap_w, ref_x, mul_comm (refR p) p.x, mul_assoc p.x (refR p),
    h.d_ref_t, mul_assoc p.x, h.d_refV, add_sub_cancel_right, ← mul_assoc]
  rfl

end Lit

/-- Pulled past zeta, omega components. -/
def mirrorZ (F x : ℝ) (k : KH) (d : ℝ) (z : ℂ) :=
  z + (2 * x * F⁻¹ * d / 3) • k.1

def mirrorO (F x : ℝ) (k : KH) (d : ℝ) (w : ℂ) :=
  w + (x * F⁻¹ * d / 3) • ih k

namespace Lit

variable {p : Pt} (h : Lit p)

include h

private def angle (q : Pt) := Handoff.turn q.ap.w

private lemma diff_angle : DifferentiableAt ℝ angle p :=
  (Handoff.deriv_turn h.gap2).differentiableAt.comp p (diff_ap p).fst.snd

private lemma d_angle (d) :
    fderiv ℝ angle p d =
      -2 * p.x * (mass p) ^ 2 * (red p)⁻¹ * dlt p.x d := by
  have hx : DifferentiableAt ℝ (fun q : Pt => q.ap.w) p := (diff_ap p).fst.snd
  have ht := Handoff.deriv_turn h.gap2
  rw [← red_eq] at ht
  have hd := ht.comp_hasFDerivAt (f := fun q : Pt => q.ap.w) p hx.hasFDerivAt
  rw [show fderiv ℝ angle p = _ from hd.fderiv, smul_apply, dw_ap, ap_w, smul_eq_mul]
  ring

private lemma d_ref_q (a d) :
    (fderiv ℝ (reference a) p d).q =
      fderiv ℝ (fun y => rotLift a (angle y) y.q) p d :=
  (DFunLike.congr_fun (h.diff_ref a).hasFDerivAt.snd.fderiv d).symm

omit h in
lemma d_q (p d : Pt) : fderiv ℝ Pt.q p d = d.q :=
  DFunLike.congr_fun (hasFDerivAt_id (𝕜 := ℝ) p).snd.fderiv d

attribute [local irreducible] red mass axial n zForm vertForm aForm dotProduct

lemma d_ref_z (a d) :
    zForm (reference a p).q (fderiv ℝ (reference a) p d).q =
      mirrorZ (red p) p.x (kh a p) (dlt p.x d) (zForm p.q d.q) := by
  rw [h.d_ref_q]
  change zForm (rotLift a (angle p) p.q) _ = _
  rw [zForm_fderiv_rotLift (U := Pt.q) a h.diff_angle differentiableAt_id.snd h.q,
    d_q, h.d_angle]
  apring

lemma d_ref_o (a d) :
    aForm (reference a p).q (fderiv ℝ (reference a) p d).q =
      mirrorO (red p) p.x (kh a p) (dlt p.x d) (aForm p.q d.q) := by
  rw [h.d_ref_q]
  change aForm (rotLift a (angle p) p.q) _ = _
  rw [aForm_fderiv_rotLift (U := Pt.q) a h.diff_angle differentiableAt_id.snd h.q,
    d_q, h.d_angle]
  apring

lemma d_ref_vertical (a) :
    vertForm (reference a p).q (fderiv ℝ (reference a) p dw).q = phaseAt a p := by
  rw [h.d_ref_q]
  change vertForm (rotLift a (angle p) p.q) _ = _
  rw [vertForm_fderiv_rotLift (U := Pt.q) a h.diff_angle differentiableAt_id.snd h.q,
    d_q, h.d_angle]
  have hz : vertForm p.q (Pt.q dw) = 0 := (vertForm p.q).map_zero
  rw [hz]
  apring

end Lit

/-- Tangent components needed initially (`initialG_top`). -/
lemma Lit.initial_tangent {p : Pt} (h : Lit p) (hx : p.x = 1)
    (a) (d : Pt) (hd : d.x = 0) :
    let x := (reference a p).x
    let e := fderiv ℝ (reference a) p d
    x * e.t = -d.t + d.t * (red p)⁻¹ ∧ e.x - x * e.t = -x * d.t := by
  have hz : dlt p.x d = -d.t := by rw [dlt, hd, hx, one_mul, zero_sub]
  constructor
  · rw [ref_x, hx, mul_one, h.d_ref_t, mirrorY, hz, hx]
    ring
  · change dlt _ _ = _
    rw [h.d_ref_delta, hz, ref_x, hx]
    ring

end Reference

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
