module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Operator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel

/-!
# Scaled comoving wave operator

Transform the aligned wave operator. Two stages:

* `scaledOp`: multiply the operator by depth, use comoving coordinates,
  express coefficients in the scale-weighted frame (`Operator`).
* `shellOp`: further divide through by the reference cross coefficient
  (from the axis).

See `ShellWave` for identities applying these operators, and the error
from the model in this normalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl Source Wave

variable {ι : Type}

/-- Principal angular matrix of the model. -/
def modelA (a : Coeff ι) : Mat 2 :=
  fun i j => -a.p.ell i.succ.succ j.succ.succ / crossCoeff a

section
variable [DecidableEq ι]

/-- Raw scaled comoving operator. -/
def scaledOp (b : Rates) (τc : ℝ) (L : LinearEq ι) (x : X 4) : ShellOp ι :=
  let d := depth b τc (x 0)
  let s := sVec b d
  let y := com focus b τc x
  let a := (L y).pull (changeJet (uncom focus b τc) y)
  (fun i j => d * a.p.ell i j / (s i * s j),
   fun
   | none => (-d) • a.low none
   | some i => (-d / s i) • a.low (some i))

/-- Normalized against prescribed axis values of the aligned coefficients. -/
def shellOp (b : Rates) (τc : ℝ) (L : LinearEq ι) (axis : ℝ → Coeff ι)
    (x : X 4) : ShellOp ι :=
  (crossCoeff (axis (x 0)))⁻¹ • scaledOp b τc L x

end

namespace Shell

open Filter Topology

variable {n : ℕ} (T : Shell n)

/-- Principal coefficients from actual metric (as germs). -/
def Principal (g : ℋ (X n → GField)) (L : ℋ (X n → LinearEq ι)) : Prop :=
  Ev (∀ᶠ z : X n × X 4 in 𝓝 (T.p, T.y), (L z.1 z.2).p = wpOf (g z.1 z.2))

/-- Tests for wave asymptotics. Additional to the actual principal,
we are given principal coefficients along the regular axis. Lower
terms must approximate their axis values with the shell gain. -/
structure WaveInput [Fintype ι] (g g₀ : ℋ (X n → GField))
    (L : ℋ (X n → LinearEq ι)) (A : ℋ (X n → ℝ → Coeff ι)) : Prop where
  metric : T.Input 0 g g₀
  principal : T.Principal g L
  axis : Ev (∀ᶠ z : X n × ℝ in 𝓝 (T.p, T.x 0),
    (A z.1 z.2).p = wpOf (g₀ z.1 (X.cons z.2 focus)))
  low : T.TimeSym (fun p t => (A p t).low) 1
  error : T.FieldSym (fun p x => (L p (T.map x)).low - (A p (x 0)).low) T.gain

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
