module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WaveQSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# Wave coefficients (V E1)

Translation to Wave acceleration APIs for the local equations.
Here the coefficients are for acceleration (RHS), e.g. Frozen.linF =
pure second time derivative *minus* acc of Frozen.eWave.

The coefficients of X and C are also available with explicit tension
argument (can set to zero, as in EAux).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Wave

def wp (g : Ten ℝ) : WP := wpOf (unpack g)

def rhsLow (d : Data ℝ) (g : Ten ℝ) (p : Four (Ten ℝ)) : Ten ℝ :=
  (-normalizer g) • Raw.low g (invTen g) p d.a d.da d.lam d.f

/-- Quasilinear wave symbol of the reduced Einstein equation.
Environment = data slots; principal part determined by metric alone. -/
def qsym : QSym IdS (Data ℝ) where
  wp i := wp i.2
  low i := rhsLow i.1 (i.2 none) (fun k => i.2 (some k))

def Frozen.qeq (s : Frozen) : QEq IdS :=
  qsym.rebase s.data

/-- Build coefficients from acceleration terms. -/
def mkCoeff {ι : Type} [DecidableEq ι] (g : Ten ℝ)
    (first : Four (ι → ℝ) → ι → ℝ) (pot : (ι → ℝ) → ι → ℝ) : Coeff ι :=
  (wp g, fun
    | none, i, j => pot (Pi.single j 1) i
    | some k, i, j => first (Pi.single k (Pi.single j 1)) i)

namespace Inp

def eCoeff (j : Inp ℝ) : Coeff IdS :=
  mkCoeff j.g
    (fun dh => (-j.r) • Raw.eFirst j.g j.u j.p j.a dh)
    (fun h => -j.linF j.u j.r (mk h 0 0 0))

def xCoeffWith (j : Inp ℝ) (w : X 4) (dw : Mat 4) : Coeff (Fin 4) :=
  mkCoeff j.g
    (fun dv => (-j.r) • Raw.xFirst j.u j.a w dv)
    (fun v => (-j.r) • Raw.xPot j.u j.a j.da dw v)

def cCoeffWith (j : Inp ℝ) (w : X 4) : Coeff (Fin 4) :=
  mkCoeff j.g
    (fun dc => (-j.r) • Raw.cFirst j.g j.u j.a w dc)
    (fun c => (-j.r) • Raw.cPot j.g j.u j.p j.a j.da c)

def xCoeff (j : Inp ℝ) : Coeff (Fin 4) :=
  j.xCoeffWith (j.C j.u) (j.dC j.u)

def cCoeff (j : Inp ℝ) : Coeff (Fin 4) :=
  j.cCoeffWith (j.C j.u)

end Inp

namespace Frozen

variable (s : Frozen) (g : TenF)

/-- Einstein wave (local reduced linearization). -/
def eWave : LinearEq IdS := fun x => (s.input g x).eCoeff
def xWave : LinearEq (Fin 4) := fun x => (s.input g x).xCoeff
def cWave : LinearEq (Fin 4) := fun x => (s.input g x).cCoeff

end Frozen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
