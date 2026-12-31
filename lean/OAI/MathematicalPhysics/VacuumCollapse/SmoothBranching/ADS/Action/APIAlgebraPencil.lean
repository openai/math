module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen.APIAlgebraScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomDefs

/-!
# Principal action pencil

Finite-dimensional algebra for the symbol of the Hessian. See ADS
`xlocal` §§1–2, and `xflat` (null contractions and tie).

Conventions:
* ESU frame components, spatial point `q`, solder `e`.
* `ζ` real dual variable (i.e., Ed acts by `iζ`). The gauge input
  `h` is a complex vector of weight -1; the homotopy symbols act
  by −i times contraction.
* `extract` maps a normalized state to a phase; the connection
  rows (`conn`) have weight -1, other rows weight 0.
  `main` keeps just the latter.
* `raw`: Hessian before normalization and penalties,
  as a Hermitian form on phases. This only enters pulled back
  through `extract`.
* `K`: normalized principal symbol. There are three gauge penalty
  terms and one for the graph/projection constraint.
* `triCell`, `quartCell` are arrays of coefficients for the full
  cubic and quartic forms, without a factorial or side sign.

Main claims near identity geometry (assuming ζ·h=1, and
`h` real for null ζ):
* `K` has exact nullity, two on the characteristic and zero off.
* Tie cancellation on an exact spacelike beat plane.
* Exact match of the current on the kernel with the screen reading.
* Quadratic collinear vanishings.

The overall `bias` is included in `triCell`, `quartCell` and
`raw`, but not in the penalties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Filter Matrix Reflection RM
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-! ## Coefficient arrays -/

namespace Pack
def packA := one alg
def packB := two alg
end Pack

def legDir (a : Ix.a) : Mat 4 4 := legPart (Pack.vector Pack.packA a)

/-- Solder reading as a column (entries are real). Twice the diagonal
reading gives the corresponding metric variation. -/
def probe (e : Mat 4 4) (n m : V 4) : Ix.a → ℂ :=
  fun a => mdot (e *ᵥ n) (legDir a *ᵥ m)

def viaConnMat (r : Reflection) (q : S3) : Matrix Ix.a Ix.a ℂ :=
  Pack.matrix Pack.packA Pack.packA (viaConn r q)

def trimA : Matrix Ix.Phase Ix.Phase ℂ :=
  Pack.matrix Pack.phase Pack.phase Phase.withoutA

namespace AtI

def triCell (I : Tcr) (e : Mat 4 4) (a : Ix.a) (i j : Ix.Phase) : ℂ :=
  (bias * triple I e (Pack.vector Pack.packA a) (Pack.vector Pack.phase i)
    (Pack.vector Pack.phase j) : ℝ)

def quartCell (I : Tcr) (a b : Ix.a) (i j : Ix.Phase) : ℂ :=
  (bias * quart I (Pack.vector Pack.packA a) (Pack.vector Pack.packA b)
    (Pack.vector Pack.phase i) (Pack.vector Pack.phase j) : ℝ)

end AtI

def triCell (q : S3) := AtI.triCell (ESU.I₀ (0, q))
def quartCell (q : S3) := AtI.quartCell (ESU.I₀ (0, q))

namespace Pencil

/-! ## Extraction -/

def column (ζ : V 4) : Fin 4 → ℂ := fun i => ζ i

def rowA := Pack.matrix Pack.phase Pack.packA Phase.a
def rowB := Pack.matrix Pack.phase Pack.packB Phase.b
def rowC := Pack.matrix Pack.phase (Pack.one Pack.lor) Phase.c
def rowF := Pack.matrix Pack.phase (Pack.two Pack.lor) Phase.F
def rowVals := Pack.matrix Pack.state Pack.phase State.vals
def rowGrad := Pack.matrix Pack.state (Pack.one Pack.packA) State.grad

def inject (ζ : V 4) : Matrix Ix.State Ix.Phase ℂ :=
  rowValsᴴ * trimA + rowGradᴴ * (Complex.I • wedge₀ (column ζ)) * rowA

namespace Ambient

def proj (I : Tcr) := Pack.matrix Pack.phase Pack.phase (AtI.project I)

def main (I : Tcr) : Matrix Ix.Phase Ix.State ℂ :=
  proj I * trimA * rowVals

def extract (I : Tcr) (h : Fin 4 → ℂ) : Matrix Ix.Phase Ix.State ℂ :=
  main I + proj I * rowAᴴ * ((-Complex.I) • icon₁ h) * rowGrad

def conn (I : Tcr) (h : Fin 4 → ℂ) : Matrix Ix.a Ix.State ℂ :=
  .of fun i j => extract I h (.inl i) j

end Ambient

/-! ## Raw symbol -/

def drive := Pack.matrix Pack.packB Pack.packB pushB

/-- Unsymmetrized kinetic cross block. -/
def kineticBlock (ζ : V 4) : Matrix Ix.Phase Ix.Phase ℂ :=
  rowBᴴ * drive * (Complex.I • wedge₁ (column ζ)) * rowA

namespace Ambient

def mass (I : Tcr) (e : Mat 4 4) : Matrix Ix.Phase Ix.Phase ℂ :=
  .of fun i j =>
    (bias * AtI.quadratic I e (Pack.vector Pack.phase i) (Pack.vector Pack.phase j) : ℝ)

def slope (I : Tcr) (e d : Mat 4 4) : Matrix Ix.Phase Ix.Phase ℂ :=
  .of fun i j =>
    (bias * AtI.current I e d (Pack.vector Pack.phase i) (Pack.vector Pack.phase j) : ℝ)

def raw (I : Tcr) (e : Mat 4 4) (ζ : V 4) : Matrix Ix.Phase Ix.Phase ℂ :=
  mass I e + (kineticBlock ζ + (kineticBlock ζ)ᴴ)

end Ambient

/-! ## Penalties -/

def gaugeA (ζ : V 4) (h : Fin 4 → ℂ) : Matrix Ix.Alg Ix.Phase ℂ :=
  (ζ ⬝ᵥ ζ : ℝ) • ((-Complex.I) • icon₁ h) * rowA

/-- Longitudinal measurement of `c`. -/
def gaugeR (ζ : V 4) (h : Fin 4 → ℂ) : Matrix Ix.c Ix.Phase ℂ :=
  wedge₀ (column ζ) * icon₁ h * rowC

/-- Measurement by high exterior derivative of the gauge residual. -/
def gaugeD (ζ : V 4) (h : Fin 4 → ℂ) : Matrix Ix.F Ix.Phase ℂ :=
  -(wedge₁ (column ζ) * icon₂ h * rowF)

def gram {J L : Type} [Fintype L] (A : Matrix L J ℂ) := Aᴴ * A

namespace Ambient

def excess (I : Tcr) (ζ : V 4) (h : Fin 4 → ℂ) :=
  1 - inject ζ * extract I h

def K (I : Tcr) (e : Mat 4 4) (ζ : V 4) (h : Fin 4 → ℂ) :=
  let X := extract I h
  Xᴴ * raw I e ζ * X + gram (excess I ζ h) +
  gram (gaugeA ζ h * X) + gram (gaugeR ζ h * X) + gram (gaugeD ζ h * X)

def dK (I : Tcr) (e d : Mat 4 4) :=
  (main I)ᴴ * slope I e d * main I

end Ambient

def proj (q : S3) := Ambient.proj (ESU.I₀ (0, q))
def main (q : S3) := Ambient.main (ESU.I₀ (0, q))
def extract (q : S3) := Ambient.extract (ESU.I₀ (0, q))
def conn (q : S3) := Ambient.conn (ESU.I₀ (0, q))
def mass (q : S3) := Ambient.mass (ESU.I₀ (0, q))
def slope (q : S3) := Ambient.slope (ESU.I₀ (0, q))
def raw (q : S3) := Ambient.raw (ESU.I₀ (0, q))
def excess (q : S3) := Ambient.excess (ESU.I₀ (0, q))
def K (q : S3) := Ambient.K (ESU.I₀ (0, q))
def dK (q : S3) := Ambient.dK (ESU.I₀ (0, q))

/-- Principal cubic contraction, before symmetrizing.
The sole gauge parameter is for the first slot. -/
def spin (q : S3) (e : Mat 4 4) (h : Fin 4 → ℂ) (v w z : Ix.State → ℂ) : ℂ :=
  ∑ a, (conn q h *ᵥ v) a * (w ⬝ᵥ (dK q e (legDir a) *ᵥ z))

/-- Time-column variation. -/
def clockVar (e : Mat 4 4) : Mat 4 4 :=
  e * Matrix.single 0 0 1

/-! ## Basic algebra -/

class API : Prop where
  probe_smooth : ContDiff ℝ ∞ (fun x : Mat 4 4 × V 4 × V 4 => probe x.1 x.2.1 x.2.2)
  probe_bil (e) : IsBilinearMap ℝ (probe e)
  probe_real (e n m) : star (probe e n m) = probe e n m
  probe_turn (r q e n m) :
    probe (turnSolder q e) (turnLeg q n) (turnLeg q m) =
      connSign r • (viaConnMat r q *ᵥ probe e n m)

  triCell_smooth : ContDiff ℝ ∞ (fun x : Tcr × Mat 4 4 => AtI.triCell x.1 x.2)
  quartCell_smooth : ContDiff ℝ ∞ AtI.quartCell
  proj_smooth : ContDiff ℝ ∞ Ambient.proj
  main_smooth : ContDiff ℝ ∞ Ambient.main
  extract_smooth : ContDiff ℝ ∞
    (fun x : Tcr × (Fin 4 → ℂ) => Ambient.extract x.1 x.2)
  conn_smooth : ContDiff ℝ ∞
    (fun x : Tcr × (Fin 4 → ℂ) => Ambient.conn x.1 x.2)
  mass_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 => Ambient.mass x.1 x.2)
  K_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × V 4 × (Fin 4 → ℂ) =>
      Ambient.K x.1 x.2.1 x.2.2.1 x.2.2.2)
  dK_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × Mat 4 4 => Ambient.dK x.1 x.2.1 x.2.2)

  trimA_idem : trimA * trimA = trimA
  trimA_adj : trimAᴴ = trimA
  rowA_right : rowA * rowAᴴ = 1
  rowA_left : rowAᴴ * rowA = 1 - trimA
  rowA_mul {J : Type} (M : Matrix Ix.Phase J ℂ) (i j) :
    (rowA * M) i j = M (.inl i) j
  trim_main (q) : trimA * main q = main q
  rowA_extract (q h) : rowA * extract q h = conn q h
  trim_extract (q h) : trimA * extract q h = main q
  extract_eq (q h) : extract q h = main q + rowAᴴ * conn q h
  main_real (q) : (main q).map (conj : ℂ → ℂ) = main q
  conn_smul (t : ℝ) (q h) : conn q (t • h) = t • conn q h
  conn_conj (q h) : conn q (-star h) = (conn q h).map (conj : ℂ → ℂ)
  extract_conj (q h) : extract q (-star h) = (extract q h).map (conj : ℂ → ℂ)

  mass_adj (q e) : (mass q e)ᴴ = mass q e
  trim_mass (q e) : trimA * mass q e = mass q e
  mass_trim (q e) : mass q e * trimA = mass q e
  K_sub (q e g ζ h) :
    K q e ζ h - K q g ζ h = (main q)ᴴ * (mass q e - mass q g) * main q
  K_adj (q e ζ h) : (K q e ζ h)ᴴ = K q e ζ h
  K_conj (q e ζ h) : K q e (-ζ) (-star h) = (K q e ζ h).map (conj : ℂ → ℂ)
  K_smul {t : ℝ} (ht : t ≠ 0) (q e ζ h) : K q e (t • ζ) (t⁻¹ • h) = K q e ζ h
  K_hasFDeriv (q e ζ h) :
    DifferentiableAt ℝ (fun g => K q g ζ h) e ∧
      ∀ d, fderiv ℝ (fun g => K q g ζ h) e d = dK q e d
  dK_leg (q e a) :
    dK q e (legDir a) = (main q)ᴴ * Matrix.of (triCell q e a) * main q

  rowA_via (r q) : rowA * viaPhaseMat r q = viaConnMat r q * rowA
  trim_via (r q) : trimA * viaPhaseMat r q = viaPhaseMat r q * trimA
  proj_via (r q) : proj q * viaPhaseMat r q = viaPhaseMat r q * proj (r.space q)
  main_via (r q) : main q * viaStateMat r q = viaPhaseMat r q * main (r.space q)
  mass_via (r q e) :
    mass q (turnSolder q e) * viaPhaseMat r q = viaPhaseMat r q * mass (r.space q) e
  dK_via (r q e d) :
    dK q (turnSolder q e) (turnSolder q d) * viaStateMat r q =
      viaStateMat r q * dK (r.space q) e d

/-! ## Kernel properties -/

/-- A polarized state at a nonzero null covector. -/
structure Polar (q : S3) (e : Mat 4 4) (ζ : V 4) (h : Fin 4 → ℂ) (v : Ix.State → ℂ) : Prop where
  ne : ζ ≠ 0
  null : ζ ⬝ᵥ raised e ζ = 0
  unit : column ζ ⬝ᵥ h = 1
  real : star h = h
  killed : K q e ζ h *ᵥ v = 0

structure PolarPath (q : S3) (e : Mat 4 4)
    (ζ : ℝ → V 4) (h : ℝ → Fin 4 → ℂ) (v : ℝ → Ix.State → ℂ) : Prop where
  polar : ∀ᶠ t in 𝓝 0, Polar q e (ζ t) (h t) (v t)
  diff_ζ : DifferentiableAt ℝ ζ 0
  diff_h : DifferentiableAt ℝ h 0
  diff_v : DifferentiableAt ℝ v 0

structure Sound (e : Mat 4 4) : Prop where
  off_null (q) {ζ h} (kn : ζ ⬝ᵥ raised e ζ ≠ 0) (hu : column ζ ⬝ᵥ h = 1) :
    IsUnit (K q e ζ h)
  on_null (q) {ζ h} (kne : ζ ≠ 0) (kn : ζ ⬝ᵥ raised e ζ = 0)
      (hu : column ζ ⬝ᵥ h = 1) (hr : star h = h) :
    Module.finrank ℂ (LinearMap.ker (K q e ζ h).toLin') = 2
  transverse {q ζ h v} (hv : Polar q e ζ h v) (m) :
    probe e (raised e ζ) m ⬝ᵥ (conn q h *ᵥ v) = 0 ∧
    probe e m (raised e ζ) ⬝ᵥ (conn q h *ᵥ v) = 0
  tie {q ζ h n v} {a : ℂ} (kn : ζ ⬝ᵥ raised e ζ ≠ 0) (hu : column ζ ⬝ᵥ h = 1)
      (nn : n ⬝ᵥ (solderMetric e *ᵥ n) = 0) (beat : ζ ⬝ᵥ n = 0)
      (hv : K q e ζ h *ᵥ v = a • ((conn q h)ᴴ *ᵥ probe e n n)) :
    probe e n n ⬝ᵥ (conn q h *ᵥ v) = 0
  screen {q θ h v w} {a : ℝ} (hr : Screen.regular e θ)
      (hv : Polar q e (a • Screen.cov θ) h v)
      (hw : Polar q e (a • Screen.cov θ) h w) :
    star (Screen.matrix e θ *ᵥ v) ⬝ᵥ (Screen.matrix e θ *ᵥ w) =
      -(Screen.weight q e θ : ℂ) * (star v ⬝ᵥ (dK q e (clockVar e) *ᵥ w))
  collinear {q ζ h h' h'' v w z} {a b : ℝ}
      (hv : Polar q e ζ h v)
      (hw : Polar q e (a • ζ) h' w)
      (hz : Polar q e (b • ζ) h'' z) :
    spin q e h v w z = 0
  collinear_deriv {q ζ ζ' ζ'' h h' h'' v w z} {a b : ℝ}
      (hv : PolarPath q e ζ h v)
      (hw : PolarPath q e ζ' h' w)
      (hz : PolarPath q e ζ'' h'' z)
      (hw0 : ζ' 0 = a • ζ 0)
      (hz0 : ζ'' 0 = b • ζ 0) :
    HasDerivAt (fun t => spin q e (h t) (v t) (w t) (z t)) 0 0

class KernelAPI : Prop where
  sound : ∀ᶠ e in 𝓝 1, Sound e

end Pencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
