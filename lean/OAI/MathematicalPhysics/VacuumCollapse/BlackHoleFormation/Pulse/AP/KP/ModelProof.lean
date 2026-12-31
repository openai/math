module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Model
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Explicit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import all Mathlib.Basic.Complex.Basic

/-!
# Verification of the linear Kerr AP model

We compute residuals along rays in angular momentum. Like the
stationary calculation of SchExact this uses horizontal derivative
rules (`ap_D`) followed by tuple-valued polynomial algebra (`apring`).
Residuals are cubic and vanish through first order. We also read off
more precise information on coframe evolution (`CoframeLaw`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped CR

open scoped ContDiff ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Complex (I)

section
open SmoothBranching.Extensions
open scoped AP.Reg

lemma smooth (m : ℝ) (a : V 3) (p : Pt) (hp : p.u ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × V 3 × Pt => model x.1 x.2.1 x.2.2) (m, a, p) := by
  have h : ContDiffAt ℝ ∞ (fun x : ℝ × V 3 × Pt => axial x.2.1 x.2.2.u) (m, a, p) :=
    (contDiffAt_axial_uncurry hp a).comp (m, a, p) (f := fun x => (x.2.1, x.2.2.u))
      (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd)
  unfold model modelAt
  ap_reg [ContDiffAt.dotProduct, contDiffAt_n]
  exact hp

attribute [local irreducible] rot n dotProduct axial

lemma equiv (m : ℝ) (a : V 3) : IsEquiv (model m a) := by
  intro p hp d hd
  unfold model
  rw [Pt.turn_u, Pt.turn_w, spin_axial a d p.u hd hp, zpow_one, n_smul hd]
  apring [Explicit.unit hd]

end

public theorem modelTheory : ModelTheory := ⟨smooth, equiv⟩

/-- Exact radial identities used to recover two normal derivatives
of the coframe. -/
public structure CoframeLaw (s : Pt → State) (p : Pt) : Prop where
  k : (fderiv ℝ s p dw).k p.w = 0
  z : (fderiv ℝ s p dw).z p.w = 0
  t : (fderiv ℝ s p dw).t = p.w • (s p).L p.w 1 3

namespace Verify

/-! ### Quadratic and cubic coefficients -/

def connCoeff (w : ℝ) (k h : ℂ) : Conn :=
  let q := ((w : ℂ) ^ 3 / 3 * k * conj k) • y 1
  .mk ((-(w : ℂ) / 2) • q) 0 ((h * conj k * w ^ 4 / 6) • y 1) 0 q

/-- Inputs k = axial, h = I times radial component of vector. -/
def coeffs (m w : ℝ) (k h : ℂ) : (State × State) × State :=
  let c := connCoeff w k h
  let m := (m : ℂ)
  let w := (w : ℂ)
  let r := conj k
  let z := k * r
  let a := ![-r ^ 2 * w ^ 4 * (5 * m * w + 4) / 4, -2 * h * r * w ^ 3, -2 * z * w ^ 2, 0, 0]
  let b₂ := ![0, -r * w ^ 5 * h * (3 * m * w + 1) / 2,
    -w ^ 4 * (6 * h ^ 2 + z * (7 * m * w + 2)) / 4, -4 * k * w ^ 3 * h, -5 * k ^ 2 * w ^ 2]
  let b₃ := ![0, -r * w ^ 7 * (3 * h ^ 2 + z * (4 * m * w + 3)) / 12,
    -5 * w ^ 6 * z * h / 6, -5 * k * w ^ 5 * z / 6, 0]
  ((.ofConn c a, .ofConn 0 b₂), .ofConn 0 b₃)

/-! ### Direct check -/

section
open scoped Explicit

attribute [local irreducible] D n dyad dotProduct

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types false in
lemma cubic (m : ℝ) (a : V 3) {p : Pt} (hp : p.u ≠ 0) (t : ℝ) :
    splitRes 1 1 (model m (t • a)) p =
      let E := coeffs m p.w (axial a p.u) (I * ↑(a ⬝ᵥ n p.u))
      t ^ 2 • E.1 + t ^ 3 • (0, E.2) := by
  let := modelTheory
  obtain ⟨fk, dk⟩ := Explicit.D_dyad hp a
  obtain ⟨fh, dh⟩ := Explicit.D_dot hp a
  unfold splitRes
  rw [sub_radial (e := 1) (ModelTheory.diff m (t • a) p hp)]
  simp only [F_0, F_1, F_2, F_3, F_4]
  unfold Fa Fb Fc Ft Fq curl A B
  ap_D [model, modelAt, axial, dyad_smul, Complex.real_smul, smul_dotProduct, smul_eq_mul,
    fk, fh, dk, dh]
  apring [Explicit.casts]

end

/-! ### Readout of coframe evolution -/

lemma law {s : Pt → State} {p : Pt} (k h : ℂ)
    (E : (splitRes 1 1 s p).1.conn = connCoeff p.w k h) :
    CoframeLaw s p := by
  have he : (fderiv ℝ s p dw).conn = connCoeff p.w k h + (s p).radial p.w 1 :=
    sub_eq_iff_eq_add.mp E
  constructor <;>
    simp only [State.k_row, State.z_row, State.a, State.q, State.b, State.t, he] <;>
    apring

end Verify

public lemma law_full {s : Pt → State} {p : Pt} (hs : DifferentiableAt ℝ s p)
    (h : FullAt 1 1 s p) : CoframeLaw s p := by
  apply Verify.law 0 0
  rw [h.split hs]
  apring

public lemma law_model {m : ℝ} {a : V 3} {p : Pt} (hp : p.u ≠ 0) :
    CoframeLaw (model m a) p := by
  apply Verify.law (axial a p.u) (I * ↑(a ⬝ᵥ n p.u))
  have h := Verify.cubic m a hp 1
  simp only [one_smul, one_pow] at h
  rw [h, Prod.fst_add, add_zero]
  rfl

/-- The residuals (or any real linear readout) vanish through first order in spin. -/
public lemma throughFirst (m : ℝ) (a : V 3) {p : Pt} (hp : p.u ≠ 0)
    (L : State × State →L[ℝ] State) :
    let r (t : ℝ) := L (splitRes 1 1 (model m (t • a)) p)
    r 0 = 0 ∧ HasDerivAt r 0 0 := by
  simp only [Verify.cubic m a hp, map_add, map_smul]
  constructor
  · simp
  · have d (x y : State) : HasDerivAt (fun t : ℝ => t ^ 2 • x + t ^ 3 • y) 0 0 := by
      have i := hasDerivAt_id' (0 : ℝ)
      simpa using! (((i.pow 2).smul_const x).add ((i.pow 3).smul_const y))
    exact d _ _

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP
