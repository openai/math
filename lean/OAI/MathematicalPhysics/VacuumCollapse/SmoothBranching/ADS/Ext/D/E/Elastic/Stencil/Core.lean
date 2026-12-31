module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Fabric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Core

/-!
# Stencils for the compact axial solver

Here is the stencil format for expansions of the aperture mixed responses in
one slot (F.D5,D8). The shape matters:

* linear on joint profiles (cf. `Fabric`);
* differential restrictions to diagonals and missing-leg diagonals;
* coefficients are polynomial in finitely many knobs and the spatial variables;
* it starts with a specific (plane) map; the perturbation has at least one
  small factor.

We want to specify rules of this form while also working with the separated
profile interpretation in checking them. Hence they are given with formal
placeholders for the actual derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra

open Place Symbol
open scoped Matrix

/-- Linear expression in formal placeholders, with polynomial coefficients. -/
def Rule (v α : Type) := List (α × MvPolynomial (v ⊕ Fin 3) ℂ)

/-- Perturbation part of the stencil (an overall small factor `tau` understood). -/
structure Tail (d : Dim) (k : Kind) (v : Type) where
  /-- Full stress from joint profiles. -/
  allW (e : d.Edge k) (w : d.Part → Fin 2) (a b : Fin 4) : Rule v (d.Part → List (Fin 2))
  /-- Missing equation from joint profiles. No differentiation in the missing leg. -/
  missW (e : d.Edge k) (w : d.Part → Fin 2) (i : d.Part) (b : Fin 2) :
    Rule v ({j // j ≠ i} → List (Fin 2))
  /-- Full stress from missing-leg fields. -/
  allK (i : d.Leg k) (p b : Fin 2) (μ ν : Fin 4) : Rule v (List (Fin 3) × List (Fin 2))
  /-- Missing equation from missing-leg fields, same leg and launch polarization. -/
  missK (i : d.Leg k) (p b c : Fin 2) : Rule v (List (Fin 3))
  /-- Full stress from compact metric. The two inputs a,b use the symmetrically
      averaged matrix unit. -/
  allH (a b μ ν : Fin 4) : Rule v (List (Fin 3))

variable [Zoom]

/-- A specialization. -/
structure Stamp (d : Dim) (k : Kind) (v : Type) where
  s : Symbol.Sample (d.Leg k) K
  zeta : K
  tau : K
  values : v → K

variable {d : Dim} {k : Kind} {v α : Type}

def Rule.eval (r : Rule v α) (w : v → K) (x : X3) (f : α → KC) : KC :=
  (List.map (fun a : α × _ =>
    MvPolynomial.eval₂ KC.complex (fun j => ((Sum.elim w x j : K) : KC)) a.2 * f a.1) r).sum

/-- Covector of derivatives. -/
def grad (ζ : K) (f : List (Fin 3) → KC) : Fin 4 → KC :=
  Fin.cons (KC.I * ζ * f []) (fun i => f [i])

/-- Matrix of second derivatives. The first letter is outermost. -/
def hess (ζ : K) (f : List (Fin 3) → KC) (i j : Fin 4) : KC :=
  grad ζ (fun l => grad ζ (fun t => f (l ++ t)) j) i

def leadH (ζ : K) (a b μ ν : Fin 4) (f : List (Fin 3) → KC) : KC :=
  EE.linDensity 0 1 eta eta 0 0 0 0 (fun i j => hess ζ f i j • Staff.unit a b) μ ν

namespace Stamp

variable (z : Stamp d k v)

/-- b slope (`b = Z - τ³ U`). -/
def drift (i : d.Leg k) : K := z.s.z i - z.tau ^ 3 * z.s.cost i

def intercept (i : d.Leg k) : X3 → Y2 :=
  Symbol.intercept (z.s.x i) (z.drift i)

def hit (e : d.Edge k) (x : X3) : d.Part → Y2 :=
  fun j => z.intercept (d.hit e j) x

def transport (i : d.Leg k) (f : List (Fin 3) → KC) : KC :=
  4 * KC.I * z.s.w i * (grad z.zeta f ⬝ᵥ fun j => (z.s.k i j : KC))

def pressure (i : d.Leg k) (μ ν : Fin 4) : K :=
  -2 * (z.s.w i)^2 * z.s.k i μ * z.s.k i ν

end Stamp

namespace Tail

variable (t : Tail d k v) (z : Stamp d k v) (x : X3)

def payW (e : d.Edge k) (w : d.Part → Fin 2) (a b : Fin 4)
    (f : (d.Part → List (Fin 2)) → KC) : KC :=
  z.tau * (t.allW e w a b).eval z.values x f

def mendW (e : d.Edge k) (w : d.Part → Fin 2) (i : d.Part) (b : Fin 2)
    (f : ({j // j ≠ i} → List (Fin 2)) → KC) : KC :=
  (z.s.edge e).action (Function.update w i b) * f (fun _ => []) +
    z.tau * (t.missW e w i b).eval z.values x f

def payK (i : d.Leg k) (p b : Fin 2) (μ ν : Fin 4)
    (f : List (Fin 3) × List (Fin 2) → KC) : KC :=
  (if p = b then z.pressure i μ ν * f ([], []) else 0) +
    z.tau * (t.allK i p b μ ν).eval z.values x f

def mendK (i : d.Leg k) (p b c : Fin 2) (f : List (Fin 3) → KC) : KC :=
  (if b = c then z.transport i f else 0) + z.tau * (t.missK i p b c).eval z.values x f

def payH (a b μ ν : Fin 4) (f : List (Fin 3) → KC) : KC :=
  leadH z.zeta a b μ ν f + z.tau * (t.allH a b μ ν).eval z.values x f

end Tail

/-! ## Derivative payloads -/

/-- Successive directional derivatives with constant directions. -/
def dirs {A : Type} [Add A] [SMul K A] (f : A → KC) : A → List A → KC
  | x, [] => f x
  | x, v :: l => difZ (fun y => dirs f y l) x v

def partsD {ι : Type} [DecidableEq ι] (f : (ι → K) → KC) (x : ι → K) (l : List ι) : KC :=
  dirs f x (l.map fun i => Pi.single i 1)

def debtD (f : X3 × Y2 → KC) (z : X3 × Y2)
    (l : List (Fin 3) × List (Fin 2)) : KC :=
  dirs f z
    ((l.1.map fun i => (Pi.single i 1, 0)) ++ (l.2.map fun i => (0, Pi.single i 1)))

def spanD {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Y2) → KC) (y : ι → Y2)
    (l : ι → List (Fin 2)) : KC :=
  dirs f y <| Finset.univ.toList.flatMap fun i =>
    (l i).map fun j => Pi.single i (Pi.single j 1)

def skip {ι : Type} [DecidableEq ι]
    (p : ι) (l : {j // j ≠ p} → List (Fin 2)) (j : ι) : List (Fin 2) :=
  if h : j ≠ p then l ⟨j, h⟩ else []

/-! ## The stencil operators

First computed at one slot parameter and with passive variables frozen. -/

namespace Tail

variable (t : Tail d k v) (z : Stamp d k v)

def paySpan (e : d.Edge k) (w : d.Part → Fin 2) (f : (d.Part → Y2) → KC)
    (μ ν : Fin 4) (x : X3) : KC :=
  t.payW z x e w μ ν (spanD f (z.hit e x))

def payDebt (i : d.Leg k) (a b : Fin 2) (f : X3 × Y2 → KC)
    (μ ν : Fin 4) (x : X3) : KC :=
  t.payK z x i a b μ ν (debtD f (x, z.intercept i x))

def payMetric (a b : Fin 4) (f : X3 → KC)
    (μ ν : Fin 4) (x : X3) : KC :=
  t.payH z x a b μ ν (partsD f x)

def mendSpan (e : d.Edge k) (w : d.Part → Fin 2) (f : (d.Part → Y2) → KC)
    (p : d.Part) (b : Fin 2) (m : X3 × Y2) : KC :=
  t.mendW z m.1 e w p b fun l =>
    spanD f (Function.update (z.hit e m.1) p m.2) (skip p l)

def mendDebt (i : d.Leg k) (a b : Fin 2) (f : X3 × Y2 → KC)
    (c : Fin 2) (m : X3 × Y2) : KC :=
  t.mendK z m.1 i a b c fun l => debtD f m (l, [])

end Tail

/-! Variables still active in a frozen input. -/
namespace Active

abbrev Span (d : Dim) (k : Kind) (P : Type) :=
  d.Edge k → (d.Part → Fin 2) → P → (d.Part → Y2) → KC

abbrev Open (d : Dim) (k : Kind) (P : Type) :=
  d.Leg k → Fin 2 → Fin 2 → P → X3 × Y2 → KC

abbrev Bulk (P : Type) :=
  Fin 4 → Fin 4 → P → X3 → KC

end Active

namespace Tail

variable (t : Tail d k v) {P : Type}

def stress (z : Stamp d k v)
    (w : d.Edge k → (d.Part → Fin 2) → (d.Part → Y2) → KC)
    (g : d.Leg k → Fin 2 → Fin 2 → X3 × Y2 → KC)
    (h : Fin 4 → Fin 4 → X3 → KC)
    (μ ν : Fin 4) (x : X3) : KC :=
  (∑ e, ∑ o, t.paySpan z e o (w e o) μ ν x) +
  (∑ i, ∑ a, ∑ b, t.payDebt z i a b (g i a b) μ ν x) +
   ∑ a, ∑ b, t.payMetric z a b (h a b) μ ν x

def lack (z : Stamp d k v)
    (w : d.Edge k → (d.Part → Fin 2) → (d.Part → Y2) → KC)
    (g : Fin 2 → X3 × Y2 → KC)
    (i : d.Leg k) (a c : Fin 2) (m : X3 × Y2) : KC :=
  (∑ e, ∑ o : d.Part → Fin 2, if d.On e i ∧ o (d.part i) = a then
    t.mendSpan z e o (w e o) (d.part i) c m else 0) +
   ∑ b, t.mendDebt z i a b (g b) c m

def payActive (z : P → Stamp d k v)
    (w : Active.Span d k P) (g : Active.Open d k P) (h : Active.Bulk P) :
    Active.Bulk P :=
  fun μ ν p => t.stress (z p)
    (fun e o => w e o p) (fun i a b => g i a b p) (fun a b => h a b p) μ ν

def mendActive (z : P → Stamp d k v)
    (w : Active.Span d k P) (g : Active.Open d k P) :
    Active.Open d k P :=
  fun i a c p => t.lack (z p) (fun e o => w e o p) (fun b => g i a b p) i a c

/-- Stress operator, diagonal in passive variables. -/
def pay (z : P → Stamp d k v)
    (w : Joint.Span d k P) (g : Joint.Open d k P) (h : Joint.Bulk P) :
    Joint.Bulk P :=
  fun μ ν p x => t.stress (z p)
    (fun e o y => w e o p fun j => (y j, x.2))
    (fun i a b m => g i a b p ((m.1, x.2), (m.2, x.2)))
    (fun a b v => h a b p (v, x.2)) μ ν x.1

/-- Missing leg operator. The passive argument can vary independently
on the open leg. -/
def mend (z : P → Stamp d k v)
    (w : Joint.Span d k P) (g : Joint.Open d k P) :
    Joint.Open d k P :=
  fun i a c p z' => t.lack (z p)
    (fun e o y => w e o p fun j => (y j, if j = d.part i then z'.2.2 else z'.1.2))
    (fun b m => g i a b p ((m.1, z'.1.2), (m.2, z'.2.2)))
    i a c (z'.1.1, z'.2.1)

end Tail

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil
