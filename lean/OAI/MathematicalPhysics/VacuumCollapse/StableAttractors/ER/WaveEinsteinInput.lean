module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinRaw
public import Mathlib.Algebra.DualNumber

/-!
# Input slots, linearizations and auxiliary waves (V E1)

Here we package the Einstein-reduction input jets flat, for working with
finite-dimensional maps and their algebra. Inverse metric u and normalizer
r (reciprocal of u⁰⁰) are separate arguments; sharing slots for variations,
we vary these by rule. Linearizations are via dual numbers.

The three local linear wave acceleration residuals are `linF`, `xF`, `cF`,
polynomial formulas up to the inverse and normalizer.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

/-- Data slots: the settings as they enter the equation. -/
inductive IdD
  | a (i : IdA)
  | da (k : Fin 4) (i : IdA)
  | lam
  | f (i : IdS)
  deriving DecidableEq, Fintype

/-- All input slots. -/
inductive IdI
  | g (i : IdS)
  | p (k : Fin 4) (i : IdS)
  | q (k l : Fin 4) (i : IdS)
  | data (i : IdD)
  deriving DecidableEq, Fintype

def IdD.weight : IdD → ℕ
  | .a _ => 1
  | _ => 2

def IdI.weight : IdI → ℕ
  | .g _ => 0
  | .p .. => 1
  | .q .. => 2
  | .data i => i.weight

abbrev Data (R : Type*) := IdD → R
abbrev Inp (R : Type*) := IdI → R
variable {R : Type*}

namespace Data

def mk (a : Aux R) (da : Four (Aux R)) (lam : R) (f : Ten R) : Data R
  | .a i => a i
  | .da k i => da k i
  | .lam => lam
  | .f i => f i

def a (d : Data R) : Aux R := fun i => d (.a i)
def da (d : Data R) : Four (Aux R) := fun k i => d (.da k i)
def lam (d : Data R) : R := d .lam
def f (d : Data R) : Ten R := fun i => d (.f i)

end Data

namespace Inp

def mk (g : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R))) (d : Data R) : Inp R
  | .g i => g i
  | .p k i => p k i
  | .q k l i => q k l i
  | .data i => d i

def g (j : Inp R) : Ten R := fun i => j (.g i)
def p (j : Inp R) : Four (Ten R) := fun k i => j (.p k i)
def q (j : Inp R) : Four (Four (Ten R)) := fun k l i => j (.q k l i)
def data (j : Inp R) : Data R := fun i => j (.data i)

def a (j : Inp R) : Aux R := j.data.a
def da (j : Inp R) : Four (Aux R) := j.data.da
def lam (j : Inp R) : R := j.data.lam
def f (j : Inp R) : Ten R := j.data.f

def z (j : Inp R) : Four R := Raw.z j.a
def dz (j : Inp R) : Four (Four R) := fun i => Raw.z (j.da i)

variable [CommRing R] [Algebra ℚ R]

/-- Wavenumber scaling on the input slots (metric value unchanged). -/
def scale (κ : R) (j : Inp R) : Inp R := fun i => κ ^ i.weight * j i

/-! ## Equations -/

def ein (j : Inp R) (u : Ten R) : Ten R :=
  Raw.einPhys j.g u j.p j.q j.z j.dz

def C (j : Inp R) (u : Ten R) : Four R :=
  Raw.C j.g u j.p j.a

def stress (j : Inp R) (u : Ten R) : Ten R :=
  Raw.stress j.g u j.p j.q j.a j.da j.lam j.f

def reduced (j : Inp R) (u : Ten R) : Ten R :=
  Raw.reduced j.g u j.p j.q j.a j.da j.lam j.f

def F (j : Inp R) (u : Ten R) (r : R) : Ten R :=
  r • j.reduced u

end Inp

/-! ## Variations -/

open DualNumber

variable {ι : Type*}

def withVar (x y : ι → R) : ι → R[ε] := fun i => ⟨x i, y i⟩

def getVar (x : ι → R[ε]) : ι → R := fun i => (x i).snd

variable [CommRing R] [Algebra ℚ R]

def withU (u h : Ten R) : Ten R[ε] :=
  withVar u (-Raw.raiseBoth u h)

def withR (u : Ten R) (r : R) (h : Ten R) : R[ε] :=
  ⟨r, r * r * unpack (Raw.raiseBoth u h) 0 0⟩

namespace Inp

def linEin (j : Inp R) (u : Ten R) (δ : Inp R) : Ten R :=
  getVar (ein (withVar j δ) (withU u δ.g))

def linC (j : Inp R) (u : Ten R) (δ : Inp R) : Four R :=
  getVar (C (withVar j δ) (withU u δ.g))

def linStress (j : Inp R) (u : Ten R) (δ : Inp R) : Ten R :=
  getVar (stress (withVar j δ) (withU u δ.g))

def linReduced (j : Inp R) (u : Ten R) (δ : Inp R) : Ten R :=
  getVar (reduced (withVar j δ) (withU u δ.g))

/-- Linearization in all slots, including the induced change of normalizer. -/
def linF (j : Inp R) (u : Ten R) (r : R) (δ : Inp R) : Ten R :=
  getVar (F (withVar j δ) (withU u δ.g) (withR u r δ.g))

end Inp

/-! ## Auxiliary waves (also EAux, ECarrier.5, EOpt)

Lower terms are split into "first" and "potential". We show dependence
on the tension (gauge residual) `w = C` and `dw = dC` explicitly.
Omitting both in the X-wave amounts to subtracting the Lie derivative
of the residual *before* raising the index. In cPot we do not expose w:
first derivatives of the metric enter here anyway.
-/

namespace Raw

def xFirst (u : Ten R) (a : Aux R) (w : Four R)
    (dv : Four (Four R)) : Four R :=
  (fun k => 2 * ∑ i, ∑ j, ∑ l, unpack u i j * unpack (conn a k) j l * dv i l) -
  (∑ i, gSourceUpper u a i • dv i) +
  mv u (fun i => ∑ k, dv i k * (w k - b a k))

def xPot (u : Ten R) (a : Aux R) (da : Four (Aux R)) (dw : Four (Four R))
    (v : Four R) : Four R :=
  ∑ i, v i • (gSourceUpper u (da i) - (2 * z a i) • T a +
    mv u (dw i - b (da i)))

/-- Trace against u of physical Christoffels, via tension. -/
def trConn (u : Ten R) (a : Aux R) (w : Four R) : Four R :=
  gSourceUpper u a + mv u (w - b a)

def connAct (a : Aux R) (c : Four R) : Ten R :=
  ∑ k, c k • conn a k

def cFirst (g u : Ten R) (a : Aux R) (w : Four R)
    (dc : Four (Four R)) : Four R :=
  (-2 : R) • (mv (pack dc) (trConn u a w) + lorenz u (fun i => connAct a (dc i))) -
  (∑ i, T a i • dc i) - tr u (pack dc) • mv g (T a)

def cPot (g u : Ten R) (p : Four (Ten R)) (a : Aux R) (da : Four (Aux R))
    (c : Four R) : Four R :=
  let G := gamma u (physD g p (z a))
  (-2 : R) • (
    lorenz u (fun i => connAct (da i) c) -
    mv (connAct a c) (fun k => tr u (G k)) +
    div u G (symMul (mv g (T a)) c)
      (fun i => symMul (mv (p i) (T a) + mv g (T (da i))) c))

end Raw

namespace Inp

def dC (j : Inp R) (u : Ten R) : Four (Four R) :=
  Raw.dC j.g u j.p j.q j.a j.da

def xLow (j : Inp R) (u : Ten R) (v : Four R) (dv : Four (Four R)) : Four R :=
  Raw.xFirst u j.a (j.C u) dv + Raw.xPot u j.a j.da (j.dC u) v

def cLow (j : Inp R) (u : Ten R) (c : Four R) (dc : Four (Four R)) : Four R :=
  Raw.cFirst j.g u j.a (j.C u) dc + Raw.cPot j.g u j.p j.a j.da c

/-- Gauge (X) wave local acceleration residual. -/
def xF (j : Inp R) (u : Ten R) (r : R)
    (v : Four R) (dv : Four (Four R)) (ddv : Four (Four (Four R))) : Four R :=
  r • (Raw.wave u ddv + j.xLow u v dv)

/-- Constraint (C) wave local acceleration residual. -/
def cF (j : Inp R) (u : Ten R) (r : R)
    (c : Four R) (dc : Four (Four R)) (ddc : Four (Four (Four R))) : Four R :=
  r • (Raw.wave u ddc + j.cLow u c dc)

end Inp

/-! ## First-order coefficient of the reduced linearization

Here we give its useful decomposition for propagation (V E1).
-/

namespace Raw

/-- Lower correction in variation of C, from varying the metric factors
outside the physical Christoffel symbol. G denotes the physical Christoffels. -/
def correction (g u : Ten R) (a : Aux R) (G : Four (Ten R)) (h : Ten R) : Four R :=
  mv h ((fun k => tr u (G k)) - gSourceUpper u a) -
  mv g (fun k => tr (raiseBoth u h) (G k - conn a k))

/-- First-order coefficient of invariant physical box on physical variations.
Second term includes derivatives hitting the conformal factor. -/
def boxFirst (u : Ten R) (z : Four R) (G : Four (Ten R))
    (dh : Four (Ten R)) : Ten R :=
  -(∑ k, tr u (G k) • dh k) +
  (4 : R) • ∑ i, ∑ j, unpack u i j •
    (z i • dh j - pack (fun a b => ∑ k, unpack (G k) i a * unpack (dh j) k b))

/-- First-order terms (on left side, before acceleration normalization). -/
def eFirst (g u : Ten R) (p : Four (Ten R)) (a : Aux R) (dh : Four (Ten R)) : Ten R :=
  let G := gamma u (physD g p (z a))
  let c := lorenz u dh
  boxFirst u (z a) G dh +
  (2 : R) • (
    (∑ k, c k • (G k - conn a k)) +
    pack (fun i => correction g u a G (dh i)) -
    rev g u (symMul (mv g (T a)) c))

end Raw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
