module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw

/-!
# Face reading formulas

For constructing the estimator from the face response tables and
for tracking its value on a given pair of waves.

Work in the chosen nominal frame, only adjusting screen axes
infinitesimally. The reading is designed as (for positive carrier,
h the wave with full oscillation)

    (1/(2 i K)) [∂n h(e,e) − 2 ∂e h(n,e) − r(W(h))]

with derivatives only on h. In `T` it's written after demodulating,
using nominal frame identities (P(n) = 1, P(e) = 0).
The zeroth-order correction via nominal operators r and W improves
the gauge annihilation by one order, just as needed when varying a
fast phase.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Helix

set_option autoImplicit false

open ER

section

/-!
* P carrier differential, dP its derivative.
* n dual partner, es screen axes.
* e one of `es₀ ± i es₁`.
* g rescaled metric, u its inverse, dg its derivative,
  z scaled log-derivative `∂s/(2s)`.
* a amplitude (including LF oscillation), da its derivative.
* k signed iK, h=k⁻¹.
-/

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def bil (a : Ten R) (x y : Four R) : R :=
  x ⬝ᵥ Raw.mv a y

def circ (i : R) (es : Fin 2 → Four R) : Four R :=
  es 0 + i • es 1

def de (δg : Ten R) (es : Fin 2 → Four R) (e : Four R) : Four R :=
  ∑ j, -(half * bil δg e (es j)) • es j

/-- Recover gauge vector for a symbol `symJ(g,P)`, using the partner
vector n (normalized at P). -/
def W (u : Ten R) (P n : Four R) (a : Ten R) : Four R :=
  Raw.mv u (Raw.mv a n - (half * bil a n n) • P)

def row (da : Four (Ten R)) (n e : Four R) : R :=
  ∑ i, (n i * bil (da i) e e - 2 * e i * bil (da i) n e)

def r (g : Ten R) (dg : Four (Ten R)) (z : Four R)
    (dP : Four (Four R)) (n e v : Four R) : R :=
  row dg v e + 2 * (z ⬝ᵥ v) * bil g e e -
    2 * (e ⬝ᵥ fun i => dP i ⬝ᵥ e) * bil g v n

/-- Nominal reading of a wave jet. -/
def T (g u : Ten R) (dg : Four (Ten R)) (z P : Four R)
    (dP : Four (Four R)) (n e : Four R) (h : R)
    (a : Ten R) (da : Four (Ten R)) : R :=
  half * (bil a e e + h * (row da n e - r g dg z dP n e (W u P n a)))

/-- Contribution to the variation from the chart action and
from the screen axes. `δg` canonical rescaled metric variation,
`Z,dZ,l` chart vector and scalar multiplier.
Takes out the phase change `Z · P` induced by the pullback. -/
def chart (δg : Ten R) (Z : Four R) (dZ : Four (Four R)) (l : R)
    (z P : Four R) (dP : Four (Four R))
    (n : Four R) (es : Fin 2 → Four R) (e : Four R)
    (a : Ten R) (da : Four (Ten R)) : R :=
  bil a (de δg es e) e +
  half * (bil (Raw.J a da z Z dZ + l • a) e e +
    row (fun i => ((dZ i ⬝ᵥ P) + (Z ⬝ᵥ dP i)) • a) n e)

end

section
variable {X R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S)

polyweights bil a b c [a, b, c] : a+b+c
polyweights circ a [0, a] : a
polyweights de b [b, 0, 0] : b
polyweights W a [0, 0, 0, a] : a
polyweights row a b c [a, b, c] : a+b+2*c
polyweights r a d [0, d, d, d, 0, 0, a] : a+d
polyweights T a d [0, 0, d, d, 0, d, 0, 0, -d, a, a+d] : a
polyweights chart a b d [b, b-d, b, b, d, 0, d, 0, 0, 0, a, a+d] : a+b
end

def imag (pos : Bool) : ℂ := if pos then Complex.I else -Complex.I

def up {ι : Type} (x : ι → ℝ) : ι → ℂ := fun i => x i

/-- Nominal reading. `pos` carrier sign, `hel` helicity,
`k` carrier magnitude. -/
def read (b : Base) (s : Sight) (fr : PolFrame)
    (pos hel : Bool) (k : ℝ) (x : X 4) (a : FaceJet) : ℂ :=
  T (up (b.g x)) (up (invTen (b.g x))) (up ∘ grad4 b.g x)
    (up (Raw.z (b.a x))) (up (s.cov x)) (up ∘ grad4 s.cov x)
    (up (fr.n x)) (circ (imag hel) (up ∘ fr.e x))
    (imag pos * k)⁻¹ (a none) (a ∘ some)

def readChart (b : Base) (s : Sight) (fr : PolFrame)
    (δ : Base) (c : GFix) (hel : Bool)
    (x : X 4) (a : FaceJet) : ℂ :=
  let es := up ∘ fr.e x
  chart (up (c.metric b δ x)) (up (c.v x)) (up ∘ grad4 c.v x)
    (c.d + δ.s x / b.s x : ℝ) (up (Raw.z (b.a x))) (up (s.cov x))
    (up ∘ grad4 s.cov x) (up (fr.n x)) es (circ (imag hel) es)
    (a none) (a ∘ some)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Helix
