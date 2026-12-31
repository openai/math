module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoAmbient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG

/-!
# A tractor divergence primitive

Local algebraic constructions in the cone model on the disk.
A shortcut for the compatibility corrections in ADS qecho.

Target: solve
`div_g T = v`
with a symmetric trace-free contravariant tensor density T on
the compact empty metric g, with v an arbitrary vector density.
This also solves the weighted equation
`divB T = z v`.

We only require an ordinary coordinate divergence primitive (of
`source v`). We then apply differential operators.

Here is the algorithm. Use indices a,b,... in the coordinate
system, and ambient covariant matrices (size 6). Moving basis:
n generating the cone, eₐ its derivatives, and m conjugate to n.
Source:

`J(v) = (n ∧ eₐ) vᵃ`.

Given a current with divergence J, first take its ambient-skew part.
Modify that current p twice by adding to pᵃ derivatives ∂b Qᵃᵇ,
with Q skew in a,b; thus its divergence does not change.
The modifications allow us to set slots of p to zero:

* First, p(n,e);
* Second, also p(e,e).

The divergence constraint in the (n,e) slot now shows p(n,m) vanishes
as well! Set Tᵃᵇ = pᵃ(m, eᵇ). Its symmetry, tracelessness and divergence
follow by taking the other slots of the divergence constraint.

**Interface:** generic over the fields of local calculus. Formula
`recover`; the current input need not already have the skew part
taken.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Cal Filter
open Collar (V4 M4)
open Hyp (V6 M6)

namespace Tractor

abbrev Current (E : Type) := Fin 4 → M6 E

section

variable {E : Type} [Field E]

def wedge (v w : V6 E) : M6 E :=
  let u := Hyp.η6 *ᵥ v
  let z := Hyp.η6 *ᵥ w
  vecMulVec u z - vecMulVec z u

def sk (p : Current E) : Current E :=
  fun a => (2 : E)⁻¹ • (p a - (p a)ᵀ)

def ev (A : M6 E) (v w : V6 E) : E :=
  v ⬝ᵥ A *ᵥ w

end

section

variable {F : Type} (E : Type) [Field F] [Field E] [Algebra F E] [Cal.Circle F]

/-- Cone vector. -/
def n (x : V4 F) : V6 E := algebraMap F E ∘ Hyp.n6 x

def m (x : V4 F) : V6 E := algebraMap F E ∘ Hyp.m6 x

def e (x : V4 F) (i : Fin 4) : V6 E := algebraMap F E ∘ (Hyp.e6 x).col i

def gUp (x : V4 F) : M4 E := (Collar.g x)⁻¹ |>.map (algebraMap F E)

def r (x : V4 F) (i : Fin 4) : V6 E :=
  ∑ a, gUp E x i a • e E x a

variable {E}

/-- Source J. -/
def source (x : V4 F) (v : V4 E) : M6 E :=
  ∑ a, v a • wedge (n E x) (e E x a)

def u (x : V4 F) (p : Current E) : M4 E :=
  let b := fun i j => ev (p i) (n E x) (r E x j)
  let t := ∑ i, ∑ j, FG.base E x i j * b i j
  of fun i j => (b i j - gUp E x i j * (t / 6)) / 2

def first (x : V4 F) (p : Current E) (a b : Fin 4) : M6 E :=
  (∑ j, u x p a j • wedge (r E x b) (e E x j)) -
    ∑ j, u x p b j • wedge (r E x a) (e E x j)

def bend (x : V4 F) (p : Current E) (a b c : Fin 4) : E :=
  let y := fun i j k => ev (p i) (r E x j) (r E x k)
  (y c a b - y a b c - y b c a) / 2

def second (x : V4 F) (p : Current E) (a b : Fin 4) : M6 E :=
  ∑ j, bend x p a b j • wedge (n E x) (e E x j)

def read (x : V4 F) (p : Current E) : M4 E :=
  of fun i j => ev (p i) (m E x) (r E x j)

variable [Spots F E]

def divergence (p : V4 F → Current E) (x : V4 F) : M6 E :=
  ∑ b : Fin 4, of fun i j => D b (fun y => p y b i j) x

def stage (Q : V4 F → Current E → Fin 4 → Fin 4 → M6 E)
    (p : V4 F → Current E) (x : V4 F) : Current E :=
  fun a => p x a + divergence (fun y => Q y (p y) a) x

/-- Recovered tensor density. -/
def recover (p : V4 F → Current E) (x : V4 F) : M4 E :=
  read x (stage second (stage first (sk ∘ p)) x)

end

end Tractor

open Tractor

class TractorTheory : Prop where
  works {F E : Type}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] [City F] [Laws F F]
    [Cal.Circle F] [CircleLaw F]
    [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E] [Laws F E]
    (v : V4 F → V4 E) (p : V4 F → Current E) (x) :
    (∀ a, niceM (fun y => p y a) x) →
    (∀ᶠ y in hood x, divergence p y = source y (v y)) →
    (recover p x).IsSymm ∧
      WAction.divB Collar.z (FG.base E) (recover p) x = Collar.z x • v x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
