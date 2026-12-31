module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import Mathlib.Tactic.DeriveFintype

/-!
# Einstein wave reduction on jets (V E1)

Pure algebra layer, common to actual PDE and formal expansions. We use
packed indices throughout (`Ten R`); `unpack` reads components, `pack`
symmetrizes by averaging. The derivative index is first.

Inputs:
* `g`: rescaled metric; `u`: its inverse;
  `p`, `q`: arrays of first, second coordinate derivatives of g.
* `a`: first-order auxiliary fields (in wavenumber counting):
  z (= dℓ), connection coefficients, damping T and gauge source b.
  `da` is their coordinate derivative.
* `lam`: Λ exp(2ℓ). `f`: external stress.

Here b and f are **effective** inputs: add gauge FIR output to b;
add cap FIR output and subtract constraint FIR output in f.

Formulas for the physical Ricci tensor and the reduced acceleration
use no undifferentiated ℓ. Only z and dz enter, and lam if applicable.
All expressions are polynomials over the rationals.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

/-- Slots in the vector of first-order auxiliary inputs. -/
inductive IdA
  | z (i : Fin 4)
  | conn (k : Fin 4) (ij : IdS)
  | T (i : Fin 4)
  | b (i : Fin 4)
  deriving DecidableEq, Fintype

abbrev Aux (R : Type*) := IdA → R

namespace Raw

variable {R : Type*}

def aux (z : Four R) (conn : Four (Ten R)) (T b : Four R) : Aux R
  | .z i => z i
  | .conn k ij => conn k ij
  | .T i => T i
  | .b i => b i

def z (a : Aux R) : Four R := fun i => a (.z i)
def conn (a : Aux R) : Four (Ten R) := fun k ij => a (.conn k ij)
def T (a : Aux R) : Four R := fun i => a (.T i)
def b (a : Aux R) : Four R := fun i => a (.b i)

variable [CommRing R] [Algebra ℚ R]

/-! ## Contractions -/

/-- Multiplication of a symmetric matrix and a vector. -/
def mv (h : Ten R) (v : Four R) : Four R :=
  fun i => ∑ j, unpack h i j * v j

/-- Contraction (off-diagonals doubled). -/
def tr (u h : Ten R) : R :=
  ∑ i, ∑ j, unpack u i j * unpack h i j

/-- Raise both indices. -/
def raiseBoth (u h : Ten R) : Ten R :=
  pack fun i j => ∑ k, ∑ l, unpack u i k * unpack u j l * unpack h k l

/-- Trace reversal. -/
def rev (g u h : Ten R) : Ten R :=
  h - (half * tr u h) • g

def symMul (v w : Four R) : Ten R := pack fun i j => v i * w j

/-- Principal part, acting on an array-like output. -/
def wave {ι : Type*} (u : Ten R) (q : Four (Four (ι → R))) : ι → R :=
  fun s => ∑ i, ∑ j, unpack u i j * q i j s

/-- Covariant metric divergence in connection c.
`c` should be the physical Christoffel symbols; then this is D in V E1. -/
def div (u : Ten R) (c : Four (Ten R)) (h : Ten R) (dh : Four (Ten R)) : Four R :=
  fun j => ∑ i, ∑ k, unpack u i k * (unpack (dh i) k j -
    ∑ m, (unpack (c m) i k * unpack h m j + unpack (c m) i j * unpack h k m))

/-! ## Unscaled curvature (i.e., just the given metric, with no use of ℓ) -/

/-- Symbol of harmonic constraint. -/
def lorenz (u : Ten R) (p : Four (Ten R)) : Four R :=
  fun i => ∑ j, ∑ k, unpack u j k *
    (unpack (p j) k i - half * unpack (p i) j k)

def gamma (u : Ten R) (p : Four (Ten R)) : Four (Ten R) :=
  fun k => pack fun i j => ∑ l, unpack u k l *
    (unpack (p i) j l - half * unpack (p l) i j)

/-- Harmonic reduced quadratic term in Ricci. -/
def quadratic (u : Ten R) (p : Four (Ten R)) : Ten R :=
  pack fun i j =>
    (∑ k, ∑ l, unpack (raiseBoth u (p i)) k l * unpack (p k) l j) -
    (∑ k, lorenz u p k * unpack (gamma u p k) i j) -
    (∑ k, ∑ l, unpack (gamma u p k) i l * unpack (gamma u p l) k j)

def dLorenz (u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R))) :
    Four (Four R) :=
  fun i => lorenz u (q i) - lorenz (raiseBoth u (p i)) p

/-- Ricci in unscaled variables. -/
def ric (u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R))) : Ten R :=
  pack (dLorenz u p q) + quadratic u p - (half : R) • wave u q

/-! ## Physical curvature -/

/-- First derivative of physical metric, with exp(2ℓ) stripped. -/
def physD (g : Ten R) (p : Four (Ten R)) (z : Four R) : Four (Ten R) :=
  fun i => p i + (2 * z i) • g

/-- Lower terms in second derivative. -/
def physDDlow (g : Ten R) (p : Four (Ten R)) (z : Four R) (dz : Four (Four R)) :
    Four (Four (Ten R)) :=
  fun i j => (2 * z i) • physD g p z j + (2 * z j) • p i + (2 * dz i j) • g

/-- Physical Ricci. -/
def ricPhys (g u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R)))
    (z : Four R) (dz : Four (Four R)) : Ten R :=
  ric u (physD g p z) (q + physDDlow g p z dz)

def einPhys (g u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R)))
    (z : Four R) (dz : Four (Four R)) : Ten R :=
  rev g u (ricPhys g u p q z dz)

/-! ## Gauge, gauge-source operator -/

def gSourceUpper (u : Ten R) (a : Aux R) : Four R :=
  fun k => tr u (conn a k) + T a k

def gSource (g u : Ten R) (a : Aux R) : Four R :=
  b a - mv g (gSourceUpper u a)

def dGSource (g u : Ten R) (p : Four (Ten R)) (a : Aux R) (da : Four (Aux R)) :
    Four (Four R) :=
  fun i => gSource g u (da i) - mv (p i) (gSourceUpper u a) +
    mv g (fun k => tr (raiseBoth u (p i)) (conn a k))

/-- Gauge constraint. -/
def C (g u : Ten R) (p : Four (Ten R)) (a : Aux R) : Four R :=
  lorenz u (physD g p (z a)) + gSource g u a

def dC (g u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R))) (a : Aux R)
    (da : Four (Aux R)) : Four (Four R) :=
  dLorenz u (physD g p (z a)) (q + physDDlow g p (z a) (fun i => z (da i))) +
    dGSource g u p a da

/-- Constraint correction in V E1, local part. -/
def B (g u : Ten R) (a : Aux R) (c : Four R) (dc : Four (Four R)) : Ten R :=
  symMul (mv g (T a)) c -
    rev g u (pack dc - ∑ k, (c k) • conn a k)

/-- Reduced stress residual. -/
def stress (g u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R)))
    (a : Aux R) (da : Four (Aux R)) (lam : R) (f : Ten R) : Ten R :=
  einPhys g u p q (z a) (fun i => z (da i)) + lam • g +
    B g u a (C g u p a) (dC g u p q a da) - f

/-! ## Reduced equation -/

/-- Reduced wave lower terms. -/
def low (g u : Ten R) (p : Four (Ten R))
    (a : Aux R) (da : Four (Aux R)) (lam : R) (f : Ten R) : Ten R :=
  wave u (physDDlow g p (z a) (fun i => z (da i))) -
    (2 : R) • (quadratic u (physD g p (z a)) -
      pack (dGSource g u p a da) +
      (∑ k, (C g u p a k) • conn a k) +
      rev g u (symMul (mv g (T a)) (C g u p a) + lam • g - f))

/-- Reduced wave residual: −2 times trace reversal of `stress`.
The acceleration normalization further divides this by u⁰⁰. -/
def reduced (g u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R)))
    (a : Aux R) (da : Four (Aux R)) (lam : R) (f : Ten R) : Ten R :=
  wave u q + low g u p a da lam f

/-- Gauge generator: Lie variation in rescaled variables. -/
def J (g : Ten R) (p : Four (Ten R)) (z : Four R)
    (v : Four R) (dv : Four (Four R)) : Ten R :=
  (∑ k, (v k) • physD g p z k) +
    (2 : R) • pack (fun i => mv g (dv i))

end Raw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
