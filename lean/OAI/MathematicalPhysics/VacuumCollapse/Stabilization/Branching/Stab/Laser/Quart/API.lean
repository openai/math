module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Columns
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polarization
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveRadiationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart

/-!
# Quartic response of a laser node

Interface for the inner calculation through third columns, and realization of
devices. See Hl4 and the referenced K5–K6.

All amplitudes are given here in the station's chart variables. We work with
a frame adapted to the node, at one fixed point of the axis (unless otherwise
noted); lowercase `x` for the spatial variable of that frame in the inner
calculation.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart

open Filter Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ Matrix SmoothBranching.Stab.Laser.Columns
open scoped ContDiff Topology Real Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "Z" => Ten ℂ

/-! ## Frame and incident profile -/

/-- Frozen state and frame matrix (columns are the frame vectors). -/
abbrev Frame := G × Mat 4 4

structure Valid (f : Frame) : Prop where
  good : Reduced.Good f.1
  pull : SmoothBranching.pull (Reduced.decode f.1) f.2 = eta 4

def cov (f : Frame) (d : V 3) : X :=
  (f.2⁻¹)ᵀ *ᵥ tx 1 (-d)

/-- Incident profile: smooth near sphere in the sense of pointwise
`ContDiffAt`, in a fixed cap, Lorenz and circular in each direction. -/
structure Profile (f : Frame) (A : V 3 → Z) : Prop where
  smooth : RoundSm A
  cap (d : V 3) : rad d = 1 → d 2 < 9/10 → A d = 0
  circ (d : V 3) : rad d = 1 → circular f.1 (cov f d) (A d)

/-- Leading first harmonic and its phase variation, as a plane integral.
`j`: take variation instead of background. -/
def first (A : V 3 → Z) (y : V 3 → ℝ) (j : Bool) (x : V 3) : Z :=
  fun i => Polar.planeWave 1 (fun d =>
    (Complex.I / (2 * π)) * (if j then Complex.I * y d * A d i else A d i)) x

/-! ## Physical field and columns -/

/-- In inner spacetime coordinates. First pair of parameters is (b, variation). -/
abbrev Probe := (ℝ × ℝ) × X → G

def mode (U : Probe) (j : Bool) (n : ℕ) (k : ℤ) (x : V 3) : Z :=
  harmon k (fun T => column U j n (tx T x))

/-- Frozen reduced wave equation, both derivatives on inner scales. -/
def frResidual (J : Mat 4 4) (U : Probe) : Probe :=
  fun z =>
    let u := fun X' => U (z.1, J⁻¹ *ᵥ X')
    Reduced.form.resid (0, j2 u (J *ᵥ z.2))

structure Match (n : ℕ) (f : Frame) (A : V 3 → Z) (y : V 3 → ℝ) (U : Probe) : Prop where
  valid : Valid f
  profile : Profile f A
  sm_y : RoundSm y
  sm_U (p : X) : ContDiffAt ℝ ∞ U (0,p)
  per (j : Bool) (i : ℕ) (hi : i ≤ n) (x : V 3) :
    Function.Periodic (fun T => column U j i (tx T x)) (2 * π)
  resid (j : Bool) (i : ℕ) (hi : i ≤ n) (p : X) :
    column (frResidual f.2 U) j i p = 0
  base (j : Bool) (p : X) :
    column U j 0 p = if j then 0 else f.1
  lead (j : Bool) (T : ℝ) (x : V 3) :
    let c := oscK 1 T • first A y j x
    cVec (column U j 1 (tx T x)) = c + star c

/-! ## Far hypotheses, third column response -/

structure FarTwo (U : Probe) : Prop where
  /-- Only harmonics 0, ±2 in column two. -/
  modes (j : Bool) (T : ℝ) (x : V 3) :
    let c := oscK 2 T • mode U j 2 2 x
    cVec (column U j 2 (tx T x)) = mode U j 2 0 x + (c + star c)
  mean (j : Bool) : Decay (if j then -1 else 0) (mode U j 2 0)
  mean_pd (j : Bool) (i : Fin 3) :
    Decay (if j then -2 else -1) (pd i (mode U j 2 0))
  two (j : Bool) : Decay (-2) (mode U j 2 2)
  two_pd (j : Bool) (i : Fin 3) : Decay (-1) (pd i (mode U j 2 2))

/-- Far wave branch sign: negative on outgoing side. -/
def branch (x : V 3) : ℤ := if 0 ≤ x 2 then -1 else 1

/-- Far label. -/
def label (x : V 3) : V 3 := -(branch x) • dir x

/-- Radial oscillation / radius. -/
def radOsc (k : ℤ) (x : V 3) : ℂ := oscK k (rad x) / rad x

def remainder (U : Probe) (A : V 3 → Z) (y S : V 3 → ℝ) (j : Bool) (x : V 3) : Z :=
  mode U j 3 1 x - (Complex.I * S x) • first A y j x

def signal (A L : V 3 → Z) (γ : V 3 → ℝ) (x : V 3) : Z :=
  radOsc (branch x) x • ((if branch x < 0 then L (label x) else 0) +
    (Complex.I * γ x) • (branch x • A (label x)))

/-- `S` is a secular coefficient, not varied. `γ` is arbitrary (a phase change
which won't affect Lorenz or intensity). After removing secular growth from
column 3, harmonic 1, the signal is read from its phase-corrected variation. -/
structure FarThree (U : Probe) (A : V 3 → Z) (y : V 3 → ℝ) (L : V 3 → Z)
    (S γ : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ S
  order : Decay 1 S
  pd1 (i : Fin 3) : Decay 0 (pd i S)
  pd2 (i l : Fin 3) : Decay (-1) (pd i (pd l S))
  rem (j : Bool) : Decay (-1) (remainder U A y S j)
  rem_pd (j : Bool) (i : Fin 3) : Decay (-1) (pd i (remainder U A y S j))
  read : Decay (-2) (fun x =>
    remainder U A y S true x -
      (Complex.I * y (label x)) • remainder U A y S false x -
      signal A L γ x)
  read_pd (i : Fin 3) : Decay (-2) (fun x =>
    pd i (remainder U A y S true) x -
      (Complex.I * y (label x)) • pd i (remainder U A y S false) x -
      (-Complex.I * label x i) • signal A L γ x)

structure Full (f : Frame) (A : V 3 → Z) (y : V 3 → ℝ) (L : V 3 → Z)
    (U : Probe) : Prop extends Match 3 f A y U where
  cont : ContinuousOn L {d | rad d = 1}
  cap (d : V 3) : rad d = 1 → d 2 < 9/10 → L d = 0
  two : FarTwo U
  three : ∃ S γ, FarThree U A y L S γ

/-! ## Driving a device -/

open SmoothBranching.Stab.Port.Control

/-- An incident profile at fixed axis time is linked to a device if K5 matching
implies the device response formula (area factor included). Here δ is duty time,
s is rescaled time. The minus sign is from incoming to outgoing leading profile.
No requirement of nonzero profile or nonzero h. -/
structure Links (D : Device) (δ s : ℝ) (f : Frame) (A : V 3 → Z) : Prop where
  profile : Profile f A
  law (h : ℝ) (y : V 3 → ℝ) (z : Desk → ℝ) (L : V 3 → Z) (U : Probe)
    (full : Full f (h • A) y L U)
    (hz : ContDiff ℝ ∞ z)
    (agree : ∀ d, rad d = 1 → A d ≠ 0 → y d = z (s, skyDrop d))
    (d : V 3) (hd : rad d = 1) (hp : 0 < d 2) :
    δ * intensity f.1 (-(h • A d)) (L d) =
      d 2 * h^4 * D z (s, skyDrop d)

/-- Seed configuration near center of duty and sky cap. Time is proper time. -/
structure Seed (f : ℝ → Frame) (B : Desk → Z) : Prop where
  frame : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t ∧ Valid (f t)
  beam : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ B p ∧
    circular (f p.1).1 (cov (f p.1) (skyDir p.2)) (B p) ∧
    intensity (f p.1).1 (B p) (B p) = 1

/-- Time is proper time; a scalar bump times a seed beam drives a device. -/
structure Driver (δ r : ℝ) (f : ℝ → Frame) (B : Desk → Z)
    (D : Device) (a : Desk → ℝ) : Prop where
  cd : ContDiff ℝ ∞ a
  support (p : Desk) : a p ≠ 0 → |p.1| ≤ δ ∧ ‖p.2‖ ≤ r
  links (t : ℝ) (A : V 3 → Z) (hA : RoundSm A)
    (heq : ∀ d, rad d = 1 → A d =
      if 0 < d 2 then a (t, skyDrop d) • B (t, skyDrop d) else 0) :
    Links D δ (t / δ) (f t) A

/-! ## Quartic theory -/

open SmoothBranching.Ultra

class Theory : Prop where
  /-- In column 2, every positive harmonic has zero outgoing radiation. -/
  vanish {f : Frame} {A : V 3 → Z} {y : V 3 → ℝ} {U : Probe}
    (hm : Match 2 f A y U) (j : Bool) {k : ℤ} (hk : 0 < k) {W : V 3 → Z}
    (hc : ContinuousOn W {d | rad d = 1})
    (hw : Decay (-2) (fun x => mode U j 2 k x - radOsc (-k) x • W (dir x))) :
    (∀ d, rad d = 1 → W d = 0) ∧ (k ≠ 2 → mode U j 2 k = 0)
  /-- Third-column outgoing response is Lorenz. -/
  lorenz {f : Frame} {A : V 3 → Z} {y : V 3 → ℝ} {L : V 3 → Z} {U : Probe}
    (h : Full f A y L U) (d : V 3) (hd : rad d = 1) :
    lorOK f.1 (cov f d) (L d)
  /-- Realization of devices with prescribed nonpositive bare gain.

  Widths and duty interval may be arbitrarily small subject to budget. -/
  design {f : ℝ → Frame} {B : Desk → Z} (seed : Seed f B) (b : Budget)
    {δ r : Hy ℝ} (pδ : Ev (0 < δ)) (tδ : δ ≺ 1) (cδ : δ⁻¹ ≲[b] 1)
    (pr : Ev (0 < r)) (tr : r ≺ 1) (cr : r⁻¹ ≲[b] 1)
    {g : ℝ} (hg : g ≤ 0) :
    ∃ (D : Hy Device) (a : Hy (Desk → ℝ)),
      Device.Design b D g r ∧ Tame b a ∧ Ev (Driver δ r f B D a)

/-! ## Some direct consequences -/

variable {f : Frame} {A : V 3 → Z} {d : V 3}

lemma Valid.det (hf : Valid f) : f.2.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (show
    (eta 4 * (f.2ᵀ * Reduced.decode f.1)) * f.2 = 1 by
    rw [mul_assoc, ← SmoothBranching.pull, hf.pull, eta_mul_eta])

lemma Valid.cov_eq (hf : Valid f) (d : V 3) :
    f.2ᵀ *ᵥ cov f d = tx 1 (-d) := by
  rw [cov, transpose_nonsing_inv, mv_inv (by rw [det_transpose]; exact hf.det)]

lemma Valid.cov_ne (hf : Valid f) (d : V 3) : cov f d ≠ 0 := by
  intro h
  have e := congrFun (hf.cov_eq d) 0
  rw [h, mulVec_zero, tx_zero] at e
  exact zero_ne_one e

lemma Valid.pull_inv (hf : Valid f) :
    SmoothBranching.pull (Reduced.decode f.1)⁻¹ (f.2⁻¹)ᵀ = eta 4 := by
  rw [SmoothBranching.pull, transpose_transpose, ← inv_pull, hf.pull, inv_eta]

lemma Valid.psym (hf : Valid f) :
    SmoothBranching.pull (Reduced.psym f.1) (f.2⁻¹)ᵀ =
      ((Reduced.den f.1)⁻¹ * Real.exp (2 * Reduced.size f.1)) • eta 4 := by
  rw [← hf.pull_inv, Reduced.decode, mat_inv_real_smul, Reduced.psym, Reduced.invG]
  simp only [SmoothBranching.pull, Matrix.mul_smul, Matrix.smul_mul]
  rw [mul_smul, smul_inv_smul₀ (Real.exp_ne_zero _)]

lemma Valid.null (hf : Valid f) (hd : rad d = 1) :
    quadChar (Reduced.body f.1) (cov f d) = 0 := by
  have h : bil (Reduced.decode f.1)⁻¹ (cov f d) (cov f d) = 0 := by
    rw [cov, ← bil_pull, hf.pull_inv, bil_eta, tx_zero, sp_tx, neg_dotProduct, dotProduct_neg,
      neg_neg, ← rad_sq, hd]
    norm_num
  rw [bil, Reduced.decode, mat_inv_real_smul, smul_mulVec, dotProduct_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (Real.exp_ne_zero _))

lemma Profile.smul (hp : Profile f A) (c : ℝ) : Profile f (c • A) where
  smooth p h := contDiffAt_const.smul (hp.smooth p h)
  cap p h h' := by rw [Pi.smul_apply, hp.cap p h h', smul_zero]
  circ p h := (hp.circ p h).real_smul _

lemma Links.vacuous {D : Device} {δ s : ℝ}
    (hA : RoundSm A) (h0 : ∀ d, rad d = 1 → A d = 0)
    (hD : ∀ z : Desk → ℝ, ContDiff ℝ ∞ z → ∀ p, D z (s,p) = 0) :
    Links D δ s f A where
  profile := ⟨hA, fun d h _ => h0 d h, fun d h => by rw [h0 d h]; exact .zero⟩
  law h y z L U _ hz _ d hd _ := by
    rw [h0 d hd, smul_zero, neg_zero, intensity_zero_left, hD z hz, mul_zero, mul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart
