module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSystem
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SystemRadial

/-!
# Reduced AP evolution system

Radial connection plus the sum of the two null Bianchi expressions
with overlapping index: the equations used are

    ∂w conn - radial = 0
    A_j + B_{j-1} = 0       (j from 0 to 4; omit out-of-range)

Here `A_j` and `B_j` denote the full-system expressions `A` and `B` with
index j (0 to 3). The resulting principal symbol is symmetric,
built out of consecutive 2 × 2 Hermitian blocks. See `apRes_ψ` for
the identification of components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

/-- Assemble the four real directional components into the indexed
complex row (two real, one conjugate pair). -/
def covector (e : ℝ) (f : Fin 4 → ℝ) : Row :=
  let a : ℂ := f 1
  let b : ℂ := Complex.I * f 2
  quad (f 0) (e * ((a - b) / (Real.sqrt 2 : ℂ))) (e * ((a + b) / (Real.sqrt 2 : ℂ))) (f 3)

/-- Covector corresponding to one real leg (a column of `covector e`). -/
def coLeg (e : ℝ) (i : Fin 4) : Row :=
  covector e (fun j => if i == j then 1 else 0)

open ContinuousLinearMap

namespace TriDiag

/-- Tridiagonal block with the end weights omitting one null direction. -/
def block (x y : ℝ) (z : ℂ) : (Fin 5 → ℂ) →L[ℝ] (Fin 5 → ℂ) :=
  pi fun j =>
    (if j.val < 4 then x • proj j - z • proj (j + 1) else 0) +
    (if 0 < j.val then y • proj j - conj z • proj (j - 1) else 0)

def dot : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ

def psiDot := PDE.piEnergy (Fin 5) dot

end TriDiag

/-- Any Euclidean background form on the connection block. -/
def Conn.energy : Conn →L[ℝ] Conn →L[ℝ] ℝ :=
  (PDE.exists_isEnergy Conn).choose

namespace State

def energy : State →L[ℝ] State →L[ℝ] ℝ :=
  Conn.energy.bilinearComp (fst ℝ _ (Fin 5 → ℂ)) (fst ℝ _ (Fin 5 → ℂ)) +
    TriDiag.psiDot.bilinearComp (snd ℝ Conn _) (snd ℝ Conn _)

def symBlock (x y : ℝ) (z : ℂ) : State →L[ℝ] State :=
  (x • ContinuousLinearMap.id ℝ Conn).prodMap (TriDiag.block x y z)

variable (s : State) (w l : ℝ)

/-- AP principal symbol on real covectors ξ (represented by `Row`). -/
def symbol (ξ : Row) : State →L[ℝ] State :=
  symBlock (ξ 3).re (pair ξ (s.Y w l)).re (pair ξ (s.Z w))

/-- Last component of Z divided regularly by w. -/
def Zw : ℂ :=
  -(s.k w 1 * s.Z w 1 + s.k w 2 * s.Z w 2)

/-- Last component of Y divided regularly by w. -/
def Yw : ℂ :=
  (-s.z w 0 * s.Zw w - conj (s.z w 0) * conj (s.Zw w) - s.k w 0) / l

/-- Regular part of the depth matrix after subtracting the projection
at scri and dividing by depth. -/
def conRad : State →L[ℝ] State :=
  symBlock 0 (s.Yw w l).re (s.Zw w)

def lower : State :=
  .ofConn (-s.radial w l) fun j =>
    (if j.val < 4 then
      s.nabLow w j 3 - pair (s.nabLow w (j.val + 1)) (s.Z w)
     else 0)
    + (if 0 < j.val then
      pair (s.nabLow w j) (s.Y w l) - pair (s.nabLow w (j.val - 1)) (rc (s.Z w))
     else 0)

end State

/-- The reduced law, with parameters (scale, depth, lapse). -/
def apLaw : Law (ℝ × ℝ × ℝ) State where
  dom := {z | z.2.Good z.1.2.1 z.1.2.2}
  A i z := z.2.symbol z.1.2.1 z.1.2.2 (coLeg z.1.1 i)
  F z := z.2.lower z.1.2.1 z.1.2.2
  H := State.energy

variable (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt)

def apParam (q : Pt) : ℝ × ℝ × ℝ := (e, q.w, l q)

/-- Residual of the reduced evolution. -/
def apRes : State :=
  apLaw.resid (apParam e l) s p

/-- Reduced AP evolution at a point. Pair with appropriate regularity. -/
structure ReducedAt : Prop where
  good : (s p).Good p.w (l p)
  res : apRes e l s p = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
