module
public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.Linear
import Mathlib.Tactic.Ring

/-!
## Chart expansions

Part of the finite exclusion of (3,4,7).

The vector `(1,bz³,z)` and `e = 1+b+b³z⁷` work both in lifting the
putative solution to physical space and in the local arguments for
the canonical lattice `Gamma`.

Our treatment at 7 is uniform with the other primes: rescale here,
over any ring with a cube root P of 7. The rescaled polynomials have
a unit Bézout identity along E = 0.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys
variable {R : Type} [CommRing R]

@[expose] section

def H (b e : R) :=
  b^3 + 8*b^2 + 5*b - 1 + e * (-2*b^2 - 7*b + 1) + b*e^2

def S (b e : R) :=
  -b^8 + 228*b^7 - 42*b^6 - 1736*b^5 - 3395*b^4 - 3360*b^3 - 1666*b^2 - 236*b - 1
  + e * (6*b^7 - 854*b^6 + 294*b^5 + 4480*b^4 + 6790*b^3 + 4452*b^2 + 756*b + 2)
  + e^2 * (-15*b^6 + 1154*b^5 - 1059*b^4 - 4818*b^3 - 4324*b^2 - 824*b - 1)
  + e^3 * (20*b^5 - 618*b^4 + 1366*b^3 + 2058*b^2 + 322*b)
  + e^4 * (-15*b^4 + 50*b^3 - 560*b^2 - 18*b)
  + e^5 * (6*b^3 + 40*b^2)
  + e^6 * (-b^2)

def J (b : R) :=
  b^12 + 522*b^11 - 8955*b^10 - 37950*b^9 - 70998*b^8 - 131562*b^7
  - 253239*b^6 - 316290*b^5 - 218058*b^4 - 80090*b^3 - 14631*b^2 - 510*b + 1

def cubic (a b c r : R) := r^3 + a*r^2 + b*r + c

/-- Rescaled H under `b = 2 + P²r`, `e = P⁴E`: monic cubic in r. -/
def Hbar (P r E : R) := cubic
  (2*P - 2*E*P^2)
  (P^2 - 15*E + 7*E^2*P)
  (1 - 3*E*P + 2*E^2*P^2) r

def Sbar (P r E : R) :=
  -P^2*r^8 + 336*P^2*r^5 - 42*P^2*r^2 + 434*P*r^6 + 56*P*r^3 - 7*P + 212*r^7 + 805*r^4 - 84*r
  + E * (-770*P^2*r^6 - 1610*P^2*r^3 + 42*P^2 + 42*P*r^7 - 6020*P*r^4 + 308*P*r - 9450*r^5 - 504*r^2)
  + E^2 * (9581*P^2*r^4 - 416*P^2*r + 6818*P*r^5 + 4296*P*r^2 - 735*r^6 + 30470*r^3 - 785)
  + E^3 * (980*P^2*r^5 - 2978*P^2*r^2 - 19446*P*r^3 + 1508*P - 20482*r^4 + 6770*r)
  + E^4 * (-3430*P^2*r^3 - 2116*P^2 - 5145*P*r^4 - 14966*P*r - 30380*r^2)
  + E^5 * (11368*P^2*r + 26068*P*r^2 + 14406*r^3 + 10192)
  + E^6 * (-2401*P^2*r^2 - 1372*P - 9604*r)

end

lemma K_chart (b z : R) : K ⟨1,b*z^3,z⟩ = z^3 * (1+b+b^3*z^7) := by
  unfold K
  dsimp
  ring

lemma h_chart (b z : R) :
    b^2 * h ⟨1,b*z^3,z⟩ = -z * H b (1+b+b^3*z^7) := by
  unfold h H
  dsimp
  ring

set_option maxHeartbeats 1000000 in
lemma T_chart (b z : R) :
    b^6 * T ⟨1,b*z^3,z⟩ = S b (1+b+b^3*z^7) := by
  simp [T, C, G, Vec.dot, Mat.adj, Mat.ofSymm, Vec.cross, Mat.transpose, Mat.mulVec, S]
  ring

set_option maxHeartbeats 1000000 in
lemma J_sq (b : R) :
    J b ^ 2 = 12^3 * b * (b+1) * H b 0 ^ 7 - S b 0 ^ 3 := by
  unfold J H S
  ring

lemma H_rescale (P r E : R) (hp : P^3 = 7) :
    H (2+P^2*r) (P^4*E) = P^6 * Hbar P r E := by
  unfold H Hbar cubic
  grind only

set_option maxHeartbeats 1000000 in
lemma S_rescale (P r E : R) (hp : P^3 = 7) :
    S (2+P^2*r) (P^4*E) = P^14 * Sbar P r E := by
  unfold S Sbar
  grind only

private def bezH (P r : R) :=
  444*P^2*r^7 - 79563*P^2*r^4 + 9120*P^2*r - 148606*P*r^5
  + 20942*P*r^2 - 95563*r^6 - 90861*r^3 + 6077
private def bezS (P r : R) :=
  124*P^2 + 683*P*r + 444*r^2

set_option maxHeartbeats 1000000 in
lemma bezout (P r : R) (hp : P^3 = 7) :
    ∃ a b, a * Hbar P r 0 + b * Sbar P r 0 = 1 := by
  refine ⟨bezH P r, bezS P r, ?_⟩
  unfold bezH bezS Hbar cubic Sbar
  grind only

end OAI.NumberTheory.Beal.Klein.Geo
