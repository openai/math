module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Mixed cylinders and the angular gauge

Canonical slots of the **source cylinder**:
`(θ,ψ,u; I,L,P)` = (fast angle, longitude angle, radial displacement;
total action, axial momentum, radial momentum). Use
`c = -L/I`, `p = P/I`, and work at `I = 1`.
There is also time `t`, and a passive phase `v`.

Gauge corrections to the optical chart (cf. ADS `roptic`) are taken
in this cylinder itself, generated *affine* in normal slots.
The convention mixes source positions and target momenta.
In particular the inclination coordinate in a generator is already
the **target** inclination. This will make cutoffs, width accounting
and splicing particularly clean; also, we can use target normal
coordinates without needing any implicit change of normal variables
to evaluate the jet invariant.

Here are the formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set

/-- Label: inclination `c`, passive phase `v`, angles `θ, ψ`, compact time `t`. -/
abbrev Label (A : Type) := A × A × (A × A) × A

/-- With normal slots. -/
abbrev Cylinder (A : Type) := Label A × (A × A)

namespace Label

variable {A : Type}

abbrev c (x : Label A) := x.1
abbrev v (x : Label A) := x.2.1
abbrev ang (x : Label A) := x.2.2.1
abbrev θ (x : Label A) := x.ang.1
abbrev ψ (x : Label A) := x.ang.2
abbrev t (x : Label A) := x.2.2.2

abbrev atAng (x : Label A) (θ ψ : A) : Label A := (x.c, x.v, (θ, ψ), x.t)
abbrev atC (x : Label A) (c : A) : Label A := (c, x.2)
abbrev atV (x : Label A) (v : A) : Label A := (x.c, v, x.2.2)
abbrev atT (x : Label A) (t : A) : Label A := (x.c, x.v, x.ang, t)

variable [Zero A] [One A]

abbrev dc : Label A := (1,0,(0,0),0)
abbrev dv : Label A := (0,1,(0,0),0)
abbrev dθ : Label A := (0,0,(1,0),0)
abbrev dψ : Label A := (0,0,(0,1),0)
abbrev dt : Label A := (0,0,(0,0),1)

end Label

variable [Zoom]

abbrev NK := K × K
abbrev NM := NK × NK

abbrev Cylinder.du : Cylinder K := (0, 1, 0)
abbrev Cylinder.dp : Cylinder K := (0, 0, 1)

/-- The reference point away from the crossings, used to pin gauge. -/
abbrev Label.anchor (x : Label K) : Label K := x.atAng (K.pi / 2) 0

def slab (D : Set K) : Set (Label K) := {x | x.c ∈ D}

/-! ## Frequency -/

/-- E.g., a toric frequency `f` means normal form Hamiltonian `I f(t,c)`. -/
abbrev Note := Label K → K

namespace Note

variable (f : Note)

def toric (x : Label K) : Prop :=
  ∀ θ ψ, f (x.atAng θ ψ) = f x

def ω (x : Label K) : K := f x - x.c * difZ f x Label.dc
def Ω (x : Label K) : K := -difZ f x Label.dc

def X (x : Label K) : Label K := (0,0,(f.ω x, f.Ω x),1)

end Note

/-! ## Normal matrix helpers -/

namespace NM

variable (m : NM)

/-- J times the given matrix. -/
def matrix : NM := (m.2, -m.1)

/-- Star = transpose of J times matrix (i.e., `(J m)ᵀ`). -/
def star : NM :=
  ((m.2.1, -m.1.1), (m.2.2, -m.1.2))

def mul (v : NK) : NK :=
  (m.1.1 * v.1 + m.1.2 * v.2, m.2.1 * v.1 + m.2.2 * v.2)

def diag : NM :=
  (K.sqrt 27)⁻¹ • (((-1 / 3, 0), (0, 3)) : NM)

end NM

/-! ## Cylinder graph -/

/-- E.g. the time-root energy on cylinder phase space (at `I = 1`). -/
abbrev Graph := Cylinder K → K

namespace Graph

variable (g : Graph)

def slope (z : Cylinder K) : NK :=
  (difZ g z Cylinder.du, difZ g z Cylinder.dp)

def jet (x : Label K) : K × NK :=
  (g (x,0), g.slope (x,0))

def toric (f : Note) (x : Label K) : Prop :=
  g.jet x = (f x,0)

/-- Hessian (columns differentiate the slopes). -/
def hess (x : Label K) : NM :=
  let h := difZ g.slope (x,0)
  (((h Cylinder.du).1, (h Cylinder.dp).1), ((h Cylinder.du).2, (h Cylinder.dp).2))

def matrix (x : Label K) (v : NK) : NK := (g.hess x).matrix.mul v
def star (x : Label K) (v : NK) : NK := (g.hess x).star.mul v

end Graph

/-- Three coefficient fields on mixed labels.
These encode an affine-normal homogeneous correction to `p · q`:
specifically, add `I(a + bu + dp)`, a function of source
positions `(θ,ψ,u)` and target momenta `(I,L,P)`. -/
abbrev Gauge := Label K → K × NK

namespace Gauge

variable (C : Gauge)

abbrev a (x : Label K) := (C x).1
abbrev b (x : Label K) := (C x).2.1
abbrev d (x : Label K) := (C x).2.2

def anchored (x : Label K) : Prop := C.a x.anchor = 0

def eval (jet : K × NK) (u p : K) : K :=
  jet.1 + jet.2.1 * u + jet.2.2 * p

def aff (x : Label K) (u p : K) : K := eval (C x) u p

/-!
Mixed argument `z = (x, U, p)`: `x` has source angles,
while `U,p` are target-normal phase slots.
-/

/-- Source normal position. -/
def u (z : Cylinder K) : K := z.2.1 - C.d z.1

def value (z : Cylinder K) : K := C.aff z.1 (C.u z) z.2.2

/-- Partial derivative on the labels, holding source `u` and target `p` fixed. -/
def diff (z : Cylinder K) (v : Label K) : K :=
  eval (difZ C z.1 v) (C.u z) z.2.2

/-- Source `I`. -/
def scale (z : Cylinder K) : K := 1 + C.diff z Label.dθ

/-- Phase on source cylinder. -/
def source (z : Cylinder K) : Cylinder K :=
  (z.1.atC ((z.1.c - C.diff z Label.dψ) / C.scale z), C.u z, (z.2.2 + C.b z.1) / C.scale z)

/-- Label on target cylinder. -/
def dest (z : Cylinder K) : Label K :=
  z.1.atAng (z.1.θ + (C.value z - z.1.c * C.diff z Label.dc - z.2.2 * C.d z.1))
    (z.1.ψ - C.diff z Label.dc)

def face (x : Label K) : Label K := C.dest (x,0)

/-- Transform the graph into target cylinder, still in mixed slots.
No implicit steps; direction `dc` not even used here. -/
def push (g : Graph) : Graph :=
  fun z => C.diff z Label.dt + C.scale z * g (C.source z)

end Gauge

/-! ## Wage vocabulary for the field solver

A common regularity predicate over a domain: liftability, probe-arc
tests, symmetries. E.g., in the cohomological step this lets us
track analyticity through a move of the grazing angle.
-/

/-- A wage schedule lists acceptable probes (among arcs in the domain)
and a payout parity rule on the domain. -/
structure ScheduleZ (A : Type) where
  dom : Set A
  probe : (K → A) → Prop
  rel : A → A → Prop

variable {A B C R S T : Type}

namespace ScheduleZ

/-- Actually engaged probes and parity pairs. -/
structure Trial [Arcs A] (P : ScheduleZ A) (x : K → A) : Prop where
  arc : Arc x
  maps : MapsTo x delta P.dom
  probe : P.probe x

structure Pair (P : ScheduleZ A) (a b : A) : Prop where
  left : a ∈ P.dom
  right : b ∈ P.dom
  rel : P.rel a b

/-- Drop parity. -/
def free (P : ScheduleZ A) : ScheduleZ A := { P with rel := fun _ _ => False }

/-- Isotropic width tests; no parity. -/
def iso [Sub A] [Prices A] (w : ℝ) (s : Set A) : ScheduleZ A where
  dom := s
  probe x := MapsTo x delta (disc w (x 0))
  rel _ _ := False

/-- Disc thickness. -/
def Buffered [Sub A] [Prices A] (w : ℝ) (s : Set A) : Prop :=
  ∀ ⦃a⦄, a ∈ s → disc w a ⊆ s

/-- Tests and symmetries contain and persist through a given width. -/
structure Open [AddCommGroup A] [Prices A] [Arcs A] (P : ScheduleZ A) (w : ℝ) : Prop where
  buffered : Buffered w P.dom
  tiny {a : A} {x : K → A} : a ∈ P.dom → Arc x → MapsTo x delta (disc w a) → P.Trial x
  around {x y : K → A} :
    P.Trial x → Arc y → (∀ t ∈ delta, y t ∈ disc w (x t)) → P.Trial y
  along {a b d} : P.Pair a b → High w d → P.Pair (a+d) (b+d)

/-- Pullback condition. -/
structure Map [Arcs A] [Reps A R] [Arcs B] [Reps B S]
    (P : ScheduleZ A) (Q : ScheduleZ B) (f : A → B) : Prop where
  lifts : LiftsOn f P.dom
  maps : MapsTo f P.dom Q.dom
  trial {x} : P.Trial x → Q.Trial (fun t => f (x t))
  pair {a b} : P.Pair a b → Q.Pair (f a) (f b)

end ScheduleZ

export ScheduleZ (Buffered)

/-- Honoring a schedule. -/
structure Wage [Arcs A] [Reps A R] [Arcs B] [Reps B S]
    (P : ScheduleZ A) (f : A → B) : Prop where
  lifts : LiftsOn f P.dom
  arc {x} : P.Trial x → Arc (fun t => f (x t))
  eq {a b} : P.Pair a b → f a = f b

/-- Liftability and isotropic width tests (only for arcs *in* the domain;
typically we have a `Buffered` domain). -/
abbrev Paid [Sub A] [Prices A] [Arcs A] [Reps A R] [Arcs B] [Reps B S]
    (w : ℝ) (s : Set A) (f : A → B) :=
  Wage (.iso w s) f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
