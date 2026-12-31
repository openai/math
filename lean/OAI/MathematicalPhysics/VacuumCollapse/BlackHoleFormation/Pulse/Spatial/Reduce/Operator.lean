module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLinearity
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Squares
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.FocusScale
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchEquations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import all Mathlib.Basic.Complex.Basic

/-!
# Reduced AP on the spatial cylinder

This file gives the **equations** we will use for estimates:
`rRes` for the connection and `bRes` for curvature.
They result from the reduced AP equations and pointwise change of scale.
As in AP, this system is linear in the curvature when freezing the
connection.

We also give precise coefficients at Minkowski space, in particular
how a profile solves the curvature equation there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce

set_option autoImplicit false

noncomputable section
open AP.Extensions SmoothBranching
open scoped AP.CR AP.Reg

open AP
open Entropy hiding V
open AP.KP.Rad
open scoped ContDiff ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Coefficients for a semilinear split of the reduced AP equations

After putting the fields in cylindrical units, the radial equation still
gives ∂x of the connection from curvature (`rad`); correspondingly there
is now a first-order linear operator on curvature (`bia`) with an extra
principal part incoming x∂x and an extra lower-order term.
-/

@[expose] public section
/-- Curvature vector. -/
abbrev W := Entropy.V
/-- Horizontal 1-jet. -/
abbrev J := W × (Fin 4 → W)

/-- Coefficient variables: x and connection. -/
abbrev Args := ℝ × Conn

def Reg (z : Args) : Prop := (State.ofConn z.2 0).Good z.1 1
end

/-! ### The radial source -/

public section

def rad (z : Args) : W →L[ℝ] Conn :=
  -(State.connL.comp (z.2.lower z.1 1))

theorem rad_apply (z : Args) (v : W) : rad z v = (State.ofConn z.2 v).radial z.1 1 := by
  change -((z.2.lower z.1 1) v).conn = _
  rw [Conn.lower_apply, State.lower, State.ofConn_conn, neg_neg]

theorem cd_rad {z} : ContDiffAt ℝ ∞ rad z := by
  refine cd_clm fun v => ?_
  simp only [rad_apply]
  ap_reg

end

private theorem rad_bad_zero (c : Conn) (v : W) : rad (0, c) (Bproj v) = 0 := by
  let s := State.ofConn c (Bproj v)
  have hy (j : ℕ) (hj : j < 4) : s.ψ j = 0 := by
    have : j < 5 := by omega
    unfold s
    rw [State.ofConn_ψ this, Bproj_apply]
    exact ite_eq_right (fun he => hj.ne (congrArg Fin.val he))
  have hz (j : ℕ) (hj : j < 3) : s.L 0 1 j = 0 := by
    funext i
    simp only [State.L, hy j (by omega), hy (j + 1) (by omega), zero_mul, add_zero, Pi.zero_apply]
  rw [rad_apply]
  change s.radial 0 1 = 0
  simp [State.radial, hz 1 (by decide), hz 2 (by decide)]
  exact map_zero Conn.mkL

private def divRad (z : Args) : W →L[ℝ] Conn := chord rad (z, (0, z.2)) (1, 0)

private theorem divRad_apply (z : Args) :
    z.1 • divRad z = rad z - rad (0, z.2) := by
  have h : z.1 • (1, 0) = z - (0, z.2) := by apply Prod.ext <;> simp
  rw [divRad, ← map_smul, h, chord_apply_sub]
  exact fun _ _ => cd_rad.of_le (by simp)

private theorem cd_divRad {z} : ContDiffAt ℝ ∞ divRad z :=
  ((contDiffAt_chord (n := ∞) (fun _ _ => cd_rad) (by simp)).comp
    (f := fun z : Args => (z, (0, z.2))) z
    (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).clm_apply contDiffAt_const

public section

/-- Expose the x gained on the last component. -/
def clip (z : Args) : W →L[ℝ] Conn :=
  (rad z).comp Gproj + (divRad z).comp Bproj

theorem cd_clip {z} : ContDiffAt ℝ ∞ clip z :=
  (cd_rad.clm_comp contDiffAt_const).add (cd_divRad.clm_comp contDiffAt_const)

theorem clip_apply (z : Args) (v : W) :
    clip z (Gproj v + z.1 • Bproj v) = rad z v := by
  set a := Gproj v + z.1 • Bproj v
  have hb : Bproj a = z.1 • Bproj v := by
    rw [show a = _ from rfl, map_add, Bproj_good, map_smul, Bproj_B, zero_add]
  rw [clip, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hg : Gproj a = Gproj v := add_right_cancel <| (proj_add a).trans (by rw [hb])
  rw [hg, hb, map_smul, ← smul_apply, divRad_apply, sub_apply,
    rad_bad_zero, sub_zero, ← map_add, proj_add]

end

/-! ### Bianchi coefficients -/

public section

private def grade : W →L[ℝ] W :=
  ContinuousLinearMap.pi fun j =>
    (j.val - (1 : ℂ)) • ContinuousLinearMap.proj j

private theorem grade_apply (v) (j) : grade v j = (j.val - (1 : ℂ)) * v j := by rfl

/-- Angular symbol coefficient for indices 1 and 2 (defined also on 0 and 3). -/
def coeff (i : Fin 4) (z : Args) : W →L[ℝ] W :=
  let s := State.ofConn z.2 0
  let r := coLeg 1 i
  TriDiag.block (r 3).re (pair r (s.Y z.1 1)).re (pair r (s.Z z.1))

private theorem coeff_ap (i) (x : ℝ) (s d : State) :
    coeff i (x, s.conn) d.psi = (apLaw.A i ((1, x, 1), s) d).psi := by
  simp only [coeff, apLaw_A, State.symbol, State.symBlock_psi]
  have h : SameFrame (State.ofConn s.conn 0) s := rfl
  rw [h.Y, h.Z]

theorem cd_coeff (i) {z} (hz : Reg z) : ContDiffAt ℝ ∞ (coeff i) z := by
  refine cd_clm fun v => ?_
  change ContDiffAt ℝ ∞ (fun z : Args =>
    ((State.ofConn z.2 0).symbol z.1 1 (coLeg 1 i) (.ofConn 0 v)).psi) _
  ap_reg
  exact hz

/-- Radial matrix after removing the projector and factoring out x. -/
def mat (z : Args) : W →L[ℝ] W :=
  let s := State.ofConn z.2 0
  TriDiag.block 0 (1 + (s.Yw z.1 1).re) (s.Zw z.1)

private theorem admissible_block (x y z) : Admissible (TriDiag.block x y z) := by
  refine ⟨TriDiag.block_sym x y z, y, fun v => funext fun i => ?_⟩
  by_cases hi : i = 4
  · simp [hi, Bproj_apply, TriDiag.block_apply, Complex.real_smul]
  · simp [Bproj_apply, hi]

theorem admissible_mat (z) : Admissible (mat z) := admissible_block ..
theorem admissible_coeff (i z) : Admissible (coeff i z) := admissible_block ..

theorem cd_mat {z} (hz : Reg z) : ContDiffAt ℝ ∞ mat z := by
  refine cd_clm fun v => ?_
  change ContDiffAt ℝ ∞ (fun z : Args =>
    let s := State.ofConn z.2 0
    (State.symBlock 0 (1 + (s.Yw z.1 1).re) (s.Zw z.1) (.ofConn 0 v)).psi) _
  ap_reg
  · exact hz
  · exact hz.2.ne'

private theorem block_T : TriDiag.block 0 1 0 = Tproj := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  rw [TriDiag.block_apply, Tproj, skip_apply]
  simp [show 0 < i ↔ i ≠ 0 by omega]

private theorem block_G : TriDiag.block 1 0 0 = Gproj := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  have h : i.val < 4 ↔ i ≠ 4 := by fin_cases i <;> decide
  simp [TriDiag.block_apply, Gproj, skip_apply, h]

private theorem coeff_time (z : Args) (v : W) : coeff 0 z v = Tproj v := by
  let s := State.ofConn z.2 0
  refine (coeff_ap 0 z.1 s (.ofConn 0 v)).trans ?_
  rw [apLaw_A0, inv_one, State.symBlock_psi, block_T, State.ofConn_psi]

private theorem coeff_space (z : Args) (v : W) :
    coeff 3 z v + z.1 • Tproj v = normal z.1 (mat z) v := by
  let s := State.ofConn z.2 0
  have hm : mat z = Tproj + TriDiag.block 0 (s.Yw z.1 1).re (s.Zw z.1) := by
    rw [← block_T, ← TriDiag.block_add, zero_add, zero_add]; rfl
  have h : coeff 3 z v = (apLaw.A 3 ((1, z.1, 1), s) (.ofConn 0 v)).psi :=
    coeff_ap 3 z.1 s (.ofConn 0 v)
  simp only [h, hm, apLaw_A3, State.conRad, normal, add_apply, smul_apply,
    State.add_psi, State.smul_psi, State.symBlock_psi, State.ofConn_psi, block_G]
  rw [smul_add, add_assoc, add_comm (_ • _)]

/-- Lower-order Bianchi coefficient. -/
def low (z : Args) : W →L[ℝ] W :=
  State.psiL.comp (z.2.lower z.1 1) + Tproj.comp grade

private theorem low_apply (z : Args) (v : W) :
    low z v = ((State.ofConn z.2 v).lower z.1 1).psi + Tproj (grade v) := by
  change ((z.2.lower z.1 1) v).psi + Tproj (grade v) = _
  rw [Conn.lower_apply]

theorem cd_low {z} (hz : Reg z) : ContDiffAt ℝ ∞ low z := by
  refine cd_clm fun v => ?_
  simp only [low_apply]
  ap_reg
  exact hz

/-- Reduced Bianchi expression on a jet. -/
def bia (z : Args) : J →L[ℝ] W :=
  let d : Fin 4 → (J →L[ℝ] W) :=
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  (normal z.1 (mat z)).comp (d 3) + Tproj.comp (d 0) +
    (coeff 1 z).comp (d 1) + (coeff 2 z).comp (d 2) +
    (low z).comp (ContinuousLinearMap.fst ℝ _ _)

theorem bia_apply (z : Args) (j : J) :
    bia z j = normal z.1 (mat z) (j.2 3) + Tproj (j.2 0) +
      coeff 1 z (j.2 1) + coeff 2 z (j.2 2) + low z j.1 := by rfl

theorem cd_bia {z} (hz : Reg z) : ContDiffAt ℝ ∞ bia z := by
  unfold bia normal
  ap_reg [cd_mat, cd_coeff, cd_low]
  exact hz

/-- Comparison with `apRes`. One can feed in a jet matching the curvature
jet of `s` except in time direction; `r` is the mismatch (including the
cylinder time vs AP advanced time corrections). -/
private theorem bia_ap {s : AP.Pt → State} {y : AP.Pt} {j : J} (r : W)
    (val : (s y).psi = j.1)
    (space : ∀ i, i ≠ 0 → (legD s y i).psi = j.2 i)
    (time : (legD s y 0).psi + r = j.2 0 + y.w • j.2 3 + grade j.1) :
    bia (y.w, (s y).conn) j = (apRes 1 1 s y).psi + Tproj r := by
  have prin : (apPrincipal 1 1 s s y).psi =
      ∑ i, coeff i (y.w, (s y).conn) (legD s y i).psi := by
    rw [apPrincipal, ← State.psiL_apply, map_sum]
    simp only [coeff_ap, apLaw_A, State.psiL_apply, legD]
    rfl
  rw [apRes_eq, State.add_psi, prin, Fin.sum_univ_four,
    space 1 (by decide), space 2 (by decide), space 3 (by decide),
    coeff_time, bia_apply, low_apply, ← coeff_space (y.w, (s y).conn),
    ← val, State.ofConn_self]
  rw [eq_sub_of_add_eq time, map_sub, map_add, map_add, map_smul, val, Pi.one_apply]
  abel

end

/-! ### Differential expressions -/

@[expose] public section

def jet (v : Pt → W) (p : Pt) : J := (v p, legD v p)

theorem jet_add {v w : Pt → W} {p} (hv : DifferentiableAt ℝ v p)
    (hw : DifferentiableAt ℝ w p) :
    jet (fun p => v p + w p) p = jet v p + jet w p := by
  unfold jet legD
  rw [fderiv_fun_add hv hw]
  rfl

theorem cd_jet {v : Pt → W} {p} (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (jet v) p :=
  hv.prodMk (cd_legD hv (by simp))

/-- Radial residual. -/
def rRes (c : Pt → Conn) (v : Pt → W) (p : Pt) :=
  dx c p - rad (p.x, c p) (v p)

/-- Bianchi residual. -/
def bRes (c : Pt → Conn) (v : Pt → W) (p : Pt) :=
  bia (p.x, c p) (jet v p)

theorem cd_rRes {c : Pt → Conn} {v : Pt → W} {p} (hc : ContDiffAt ℝ ∞ c p)
    (hv : ContDiffAt ℝ ∞ v p) : ContDiffAt ℝ ∞ (rRes c v) p := by
  unfold rRes dx Pt.x
  ap_reg [cd_rad]

theorem cd_bRes {c : Pt → Conn} {v : Pt → W} {p} (hc : ContDiffAt ℝ ∞ c p)
    (hv : ContDiffAt ℝ ∞ v p) (hz : Reg (p.x, c p)) : ContDiffAt ℝ ∞ (bRes c v) p := by
  unfold bRes Pt.x
  ap_reg [cd_bia, cd_jet]
  exact hz

/-! ### Evaluation on a weighted field -/

/-- Weights σ^n, with overall factor σ(l)⁻¹ when using reference time l. -/
def weight (l : ℝ) (n : ℕ) (p : Pt) := Real.exp (-(n / 16 : ℝ) * p.t + l / 16)

variable (l : ℝ) (n : ℕ)

theorem weight_eq (p) : weight l n p = σ p.t ^ n / σ l := by
  rw [weight, σ, σ, ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1; ring

theorem weight_zero (p) : weight 0 n p = σ p.t ^ n := by
  rw [weight_eq]; simp [σ]

theorem weight_16 (p) : weight 0 16 p = Real.exp (-p.t) := by
  rw [weight]; norm_num

theorem weight_ne (p) : weight l n p ≠ 0 := (Real.exp_pos _).ne'

theorem weight_add (n k : ℕ) (p) :
    weight l (n + k) p = weight l n p * weight 0 k p := by
  rw [weight_zero, weight_eq, weight_eq, pow_add, div_mul_eq_mul_div]

theorem cd_weight {p} : ContDiffAt ℝ ∞ (weight l n) p :=
  ((contDiffAt_const.mul contDiffAt_fst.fst).add contDiffAt_const).exp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Pt → E} {p : Pt}

private theorem d_weight (hu : DifferentiableAt ℝ u p) (d : Pt) :
    fderiv ℝ (fun y => weight l n y • u y) p d =
      weight l n p • (fderiv ℝ u p d - (n / 16 * d.t) • u p) := by
  have e := (hasFDerivAt_id (𝕜 := ℝ) p).fst.fst.const_mul (-(n / 16 : ℝ))
  have h := (e.add_const (l / 16)).exp.smul hu.hasFDerivAt
  refine (DFunLike.congr_fun h.fderiv d).trans ?_
  change weight l n p • fderiv ℝ u p d + (weight l n p * (-(n / 16 : ℝ) * d.t)) • u p = _
  rw [mul_smul, neg_mul, neg_smul, ← smul_add, ← sub_eq_add_neg]

theorem dx_weight (hu : DifferentiableAt ℝ u p) :
    dx (fun y => weight l n y • u y) p = weight l n p • dx u p := by
  unfold dx
  simp only [d_weight l n hu, Pt.t, mul_zero, zero_smul, sub_zero]
end

/-- Weighted lower-order term, taken to the right side. -/
def rhs (n : ℕ) (z : Args) : W →L[ℝ] W :=
  (n / 16 : ℝ) • Tproj - low z

theorem bia_weight {v : Pt → W} {p} (hv : DifferentiableAt ℝ v p) (z : Args) :
    bia z (jet (fun y => weight l n y • v y) p) =
      weight l n p • (bia z (jet v p) - (n / 16 : ℝ) • Tproj (v p)) := by
  simp only [bia_apply, jet, legD, d_weight l n hv]
  simp only [show Pt.t (leg p 0) = 1 from rfl, show Pt.t (leg p 1) = 0 from rfl,
    show Pt.t (leg p 2) = 0 from rfl, show Pt.t (leg p 3) = 0 from rfl,
    mul_one, mul_zero, zero_smul, sub_zero, map_smul, map_sub, ← smul_add]
  rw [← add_sub_assoc, sub_add_eq_add_sub, sub_add_eq_add_sub, sub_add_eq_add_sub]

end

/-!
## AP reduction in cylindrical units

Compute derivatives after zooming at p by exp(t). This puts us at AP
coordinates with v = 1. Evaluation matches the cylinder, but differentiation in
advanced time there gains a radial term and a weight term.
-/

section
@[expose] public section

def seat (p : Pt) : AP.Pt := ((1, p.x), p.q)

def balanced (s : Raw) (p : Pt) (y : AP.Pt) : State :=
  (s (y.zoom (Real.exp p.t))).zoom (Real.exp p.t)

private theorem seat_ap (p : Pt) : (seat p).zoom (Real.exp p.t) = p.ap := by
  simp [seat, AP.Pt.zoom, AP.Pt.v, AP.Pt.w, AP.Pt.u, Pt.ap, Real.exp_neg, mul_comm]

theorem balanced_seat (s : Raw) (p) : balanced s p (seat p) = cyl s p := by
  rw [balanced, seat_ap]; rfl

def cylC (s : Raw) (p : Pt) := (cyl s p).conn
def cylW (s : Raw) (p : Pt) := (cyl s p).psi

end

variable {s : Raw} {p : Pt}

section
variable {n : ℕ∞ω}

public theorem cd_cylC (hs : ContDiffAt ℝ n s p.ap) : ContDiffAt ℝ n (cylC s) p :=
  (contDiffAt_cyl hs).state_conn

public theorem cd_cylW (hs : ContDiffAt ℝ n s p.ap) : ContDiffAt ℝ n (cylW s) p :=
  (contDiffAt_cyl hs).state_psi

private theorem cd_balanced (hs : ContDiffAt ℝ n s p.ap) :
    ContDiffAt ℝ n (balanced s p) (seat p) := by
  rw [← seat_ap] at hs
  let R := Real.exp p.t
  have h : ContDiffAt ℝ n (fun y => y.zoom R) (seat p) :=
    (AP.Pt.contDiffAt_zoom (p := (R, seat p)) (Real.exp_pos _).ne').comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  exact (State.contDiffAt_zoom (p := (R, s ((seat p).zoom R))) (Real.exp_pos _).ne').comp (seat p)
    (f := fun y => (R, s (y.zoom R))) (contDiffAt_const.prodMk (hs.comp _ h))
end

public theorem deg_cyl (h : EquivAt s p.ap) : DegZero (cyl s) p := by
  intro r hr
  have h0 := (h (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')).trans (State.turn_real_eq hr.ne' _)
  simp only [AP.Pt.turn, Complex.coe_smul] at h0
  exact congrArg (State.zoom _) h0

section
variable (hs : ContDiffAt ℝ ∞ s p.ap)
include hs

private theorem diff_balanced : DifferentiableAt ℝ (balanced s p) (seat p) :=
  (cd_balanced hs).differentiableAt (by simp)

private theorem diff_cyl : DifferentiableAt ℝ (cyl s) p :=
  (contDiffAt_cyl hs).differentiableAt (by simp)

private theorem d_spatial (d : Pt) (hd : d.t = 0) :
    fderiv ℝ (balanced s p) (seat p) d = fderiv ℝ (cyl s) p d := by
  have he : (fun t : ℝ => balanced s p (seat p + t • d)) =
      (fun t => cyl s (p + t • d)) := by
    funext t
    have h : (p + t • d).1.1 = p.t := by
      simp only [Pt.t] at hd ⊢
      simp [hd]
    have r : seat p + t • d = seat (p + t • d) :=
      Prod.ext (Prod.ext (by unfold Pt.t at hd; simp [seat, hd]) rfl) rfl
    rw [r, ← balanced_seat]
    simp only [balanced, Pt.t, h]
  rw [← (diff_balanced hs).lineDeriv_eq_fderiv, ← (diff_cyl hs).lineDeriv_eq_fderiv,
    lineDeriv, he]
  rfl

private theorem d_time :
    (fderiv ℝ (balanced s p) (seat p) dv).psi =
      dt (cylW s) p + p.x • dx (cylW s) p + grade (cylW s p) := by
  -- Vary only the v-coordinate in fixed zoom. This varies t and x on
  -- the cylinder, and costs a rezoom which contributes the grading.
  let y (t : ℝ) : AP.Pt := ((t, p.x), p.q)
  let z t := place (Real.exp p.t) (y t)
  have eq : z 1 = p := by
    simp [z, y, place, tick, fromAP, AP.Pt.v, AP.Pt.w, AP.Pt.u, Pt.t, Pt.x, Pt.q]
  have dy : HasDerivAt y dv 1 :=
    ((hasDerivAt_id' (1 : ℝ)).prodMk (hasDerivAt_const _ p.x)).prodMk (hasDerivAt_const _ p.q)
  have dz : HasDerivAt z (dv + p.x • dw) 1 := by
    have h : dv + p.x • dw = ((1, p.x), 0) := by simp [dv, dw]
    rw [h]
    have hlog : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have hrad : HasDerivAt (fun t => t * p.x) p.x 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).mul_const p.x
    exact ((hlog.const_add (Real.log (Real.exp p.t))).prodMk hrad).prodMk (hasDerivAt_const ..)

  funext j
  have db : HasDerivAt (fun t => (balanced s p (y t)).psi j)
      ((fderiv ℝ (balanced s p) (seat p) dv).psi j) 1 :=
    ((ContinuousLinearMap.proj j).comp State.psiL).hasFDerivAt.comp_hasDerivAt 1
      ((diff_balanced hs).hasFDerivAt.comp_hasDerivAt_of_eq 1 dy rfl)
  have dc : HasDerivAt (fun t => cylW s (z t) j)
      (fderiv ℝ (cylW s) p (dv + p.x • dw) j) 1 :=
    (ContinuousLinearMap.proj j : W →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 1
      (((cd_cylW hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 dz eq.symm)
  have dzp : HasDerivAt (fun t : ℝ => t ^ (j.val - (1 : ℤ))) (j.val - (1 : ℝ)) 1 := by
    simpa using hasDerivAt_zpow (j.val - (1 : ℤ)) (1 : ℝ) (.inl one_ne_zero)
  refine (db.unique ((dzp.smul dc).congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    change _ = t ^ (j.val - (1 : ℤ)) • cylW s (z t) j
    rw [balanced, ← cyl_place (p := y t) s (Real.exp_pos _) ht, ← State.ψ_fin, State.zoom_ψ, State.ψ_fin,
      Complex.real_smul, Complex.ofReal_zpow, Complex.ofReal_inv, inv_zpow, ← zpow_neg,
      neg_sub]
    rfl
  · rw [one_zpow, one_smul, eq, map_add, map_smul, Complex.real_smul]
    push_cast
    simp only [Pi.add_apply, grade_apply]
    rfl

end

public theorem rRes_cyl (hs : ContDiffAt ℝ ∞ s p.ap) :
    rRes (cylC s) (cylW s) p = (apRes 1 1 (balanced s p) (seat p)).conn := by
  rw [apRes_conn, d_spatial hs dw rfl, balanced_seat, rRes, rad_apply, dx]
  unfold cylC cylW
  rw [fderiv_state_conn (diff_cyl hs), State.ofConn_self]
  rfl

public theorem bRes_cyl (hs : ContDiffAt ℝ ∞ s p.ap) :
    bRes (cylC s) (cylW s) p = (apRes 1 1 (balanced s p) (seat p)).psi := by
  rw [bRes]
  have e : (p.x, cylC s p) = ((seat p).w, (balanced s p (seat p)).conn) := by
    rw [balanced_seat]; rfl
  rw [e, bia_ap 0, map_zero, add_zero]
  · rw [balanced_seat]; rfl
  · intro i hi
    have e : leg (seat p) i = leg p i := by fin_cases i <;> rfl
    have ht : Pt.t (leg p i) = 0 := by fin_cases i <;> first | rfl | contradiction
    dsimp only [jet, legD]
    rw [e, d_spatial hs _ ht]
    exact (fderiv_state_psi (diff_cyl hs) _).symm
  · rw [add_zero]; exact d_time hs

public theorem residual_zero (hs : ContDiffAt ℝ ∞ s p.ap) (hf : FullAt 1 1 s p.ap) :
    rRes (cylC s) (cylW s) p = 0 ∧ bRes (cylC s) (cylW s) p = 0 := by
  have hff : FullAt 1 1 (balanced s p) (seat p) := by
    rw [← seat_ap] at hf hs
    exact hf.zoom (Real.exp_pos _).ne' (hs.differentiableAt (by simp)) (differentiableAt_const _)
  rw [rRes_cyl hs, bRes_cyl hs, (hff.reduced (diff_balanced hs)).res]
  exact ⟨rfl, rfl⟩

end

/-!
## Coefficients at Minkowski

Both the sign of the late damping component and the profile equations
depend on the flat lower-order terms.
-/

local notation "minkS" => State.ofConn mink

variable (x : ℝ) (v : W)

public theorem mink_det : (minkS v).det x = 1 := by apring

public theorem reg_mink : Reg (x, mink) :=
  ⟨zero_lt_one, (mink_det x _).symm ▸ zero_lt_one⟩

public theorem mink_Zw : (minkS v).Zw x = 0 := by apring
public theorem mink_Yw : (minkS v).Yw x 1 = -x / 2 := by apring

private theorem mink_Z : (minkS v).Z x = quad 0 1 0 0 := by apring
private theorem mink_Y : (minkS v).Y x 1 = quad 1 0 0 (-(x : ℂ) ^ 2 / 2) := by apring

public theorem mat_mink : mat (x, mink) = (1 - x / 2) • Tproj := by
  simp only [mat, mink_Yw, mink_Zw, ← block_T, ← TriDiag.block_smul]
  simp [sub_eq_add_neg, neg_div]

private theorem nab_mink (j : ℕ) :
    (minkS v).nabLow x j =
      quad (-(j + (1 : ℂ)) * x / 2 * (minkS v).ψ j) 0
        (-((4 : ℂ) - j) * x / 2 * (minkS v).ψ (j + 1)) 0 := by
  apring

public theorem damp_mink (n : ℕ) :
    rhs n (0, mink) (Bproj v) = ((n : ℝ) / 16 - 3) • Bproj v := by
  have hn (v j) : (minkS v).nabLow 0 j = 0 := by simp [nab_mink]; funext i; fin_cases i <;> rfl
  rw [rhs, sub_apply, smul_apply, low_apply]
  funext j
  by_cases h : j = 4
  · subst j
    norm_num [Bproj_apply, State.lower, hn, Complex.real_smul, Tproj, skip_apply,
      grade_apply, show (4 : Fin 5) ≠ 0 by decide]
    ring
  · simp [Bproj_apply, State.lower, hn, Tproj, skip_apply, grade_apply, h]

/-- Profile cancellation. -/
public theorem critical {H : Crit} {p : Pt} (hg : H.Good) (hp : p.Work) :
    bia (p.x, mink) (jet (fun q => weight 0 16 q • H q) p) = 0 := by
  let t q := minkS (H q)
  let r := p.x • dx H p + grade (H p)
  have dh := (hg.cd p hp).differentiableAt (by simp)
  have dt : DifferentiableAt ℝ t p := (contDiffAt_const.state_ofConn (hg.cd p hp)).differentiableAt (by simp)
  have leg (i) : (legD t p i).psi = (jet H p).2 i :=
    (fderiv_state_psi dt _).symm
  rw [bia_weight _ _ dh, show (p.x, mink) = (AP.Pt.w p, (t p).conn) from rfl,
    bia_ap (s := t) (j := jet H p) (y := p) r rfl (fun i _ => leg i)
    (by rw [leg, add_assoc]; rfl)]
  suffices (apRes 1 1 t p).psi + Tproj r = Tproj (H p) by simp [this]
  suffices ∀ j : Fin 4, A 1 t p j = 0 ∧ B 1 1 t p j + r j.succ = H p j.succ by
    funext i
    have ha : (if i.val < 4 then A 1 t p i else 0) = 0 := by
      split
      · exact (this ⟨_, by assumption⟩).1
      · rfl
    rw [Pi.add_apply, ← State.ψ_fin, apRes_ψ dt i.isLt, ha, zero_add, Tproj, skip_apply, skip_apply]
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using (this j).2
  intro j
  have dxH (i) : dx H p i = H.grad p i 3 := by
    rw [Crit.grad, D_3, fderiv_apply dh]
    rfl
  simp only [A, B, nab, t, r, Pi.add_apply, Pi.smul_apply, dxH, grade_apply, Pi.one_apply,
    nab_mink, mink_Y, mink_Z, pair, rc_0, rc_1, rc_2, rc_3, quad_0, quad_1, quad_2, quad_3,
    map_zero, map_one, mul_zero, mul_one, add_zero, zero_add, Complex.real_smul]
  simp only [show AP.Pt.w p = p.x from rfl,
    show ∀ q, (minkS (H q)).ψ (j.val + 1) = H q j.succ from fun _ => State.ψ_fin _ j.succ,
    show ∀ q, (minkS (H q)).ψ j.val = H q j.castSucc from fun _ => State.ψ_fin _ j.castSucc,
    show ∀ i, D 1 (fun q => H q i) p = H.grad p i from fun _ => rfl]
  rw [hg.radial p hp j, ← hg.null p hp j, hg.stationary p hp]
  simp only [sub_self, true_and, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Reduce
