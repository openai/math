module

public import OAI.MathematicalPhysics.NewtonianGravity.StickDefs

/-!
# Travelling binary, stops, separate site coordinates (Paper I)

In the positive-volume construction, the same binary visits single bodies
("stations"), alternating between the base station and leaves. `Train`
specifies all these labels; `Train.dock` picks the encounter triple with
its station assignment and ordering as required for Papers II and III.
The mass ordering is a separate condition to accommodate small perturbations;
it is possible by choosing two intermediate bodies and using a lightest body
as base.

We use mass-normalized Jacobi coordinates (as in Paper II) also for the binary
outside the encounters. In particular the binary variables `Bin` are
`(y, ẏ)`: both include the factor square root of reduced mass. For all other
degrees of freedom we use `Y`. All five sites of the six-body example thus use
the same velocity units (stations and binary center; here there are four
stations plus one travelling center).

Unless specified otherwise:
* Physical states, binary variables, and time use encounter units.
* `Y` uses flight units (multiply positions by ε; velocities unchanged).

This file contains definitions. `read`, `write` convert between physical
states and the separate site coordinates (`Bin × Y`); `depart` takes
triple and sticking data to these coordinates without writing the physical
state in between.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {ι κ : Type} {d : ℕ}

/-- Binary position and velocity in mass-normalized Jacobi coordinates. -/
abbrev Bin (d : ℕ) := V d × V d

namespace Bin

/-- Angular momentum. -/
def G (z : Bin d) := wedge z.1 z.2

/-- Unit direction. -/
def n (z : Bin d) := ‖z.1‖⁻¹ • z.1

/-- Angular cotangent pair **at a radial extremum**. -/
def ray (z : Bin d) := (z.n, ‖z.1‖ • z.2)

/-- Kepler energy. -/
def H (k : ℝ) (z : Bin d) := ‖z.2‖ ^ 2 / 2 - k / ‖z.1‖

def scale (a b : ℝ) : Bin d →L[ℝ] Bin d := prodMap (a • 1) (b • 1)

end Bin

/-- Choice of the travelling binary and stations. -/
structure Train (ι κ : Type) where
  lab : Fin 2 ⊕ Option κ ≃ ι

namespace Train

variable (T : Train ι κ)

/-- Binary labels, oriented in this order. -/
def bin (a : Fin 2) := T.lab (.inl a)

/-- Station labels, `none` for the base station. -/
def sta (i : Option κ) := T.lab (.inr i)

/-- Jacobi split of the encounter triple: station alone versus binary. -/
def split : Option κ → Triple.Split
  | none => .B
  | some _ => .A

/-- Sign of the outer Jacobi vector relative to traveler minus station;
+1 at base, -1 at leaves. -/
def sign (i : Option κ) := -(split i).sign

/-- Encounter indexing. Triple order: station first at base, last at leaves. -/
def dock (i : Option κ) : StickIdx ι κ where
  lab :=
    let tri : Fin 3 ≃ Fin 2 ⊕ Unit :=
      (finSuccEquiv' (split i).c).trans (Equiv.optionEquivSumPUnit _)
    let st : Unit ⊕ κ ≃ Option κ :=
      ((Equiv.sumComm ..).trans (Equiv.optionEquivSumPUnit _).symm).trans (Y.swap i)
    (((Equiv.sumCongr tri (.refl κ)).trans (Equiv.sumAssoc ..)).trans
      (Equiv.sumCongr (.refl _) st)).trans T.lab
  visit := i

def Ordered (m : Mass ι) : Prop := ∀ i, Monotone ((T.dock i).triple m)

def bodies {α : Type} (b : Fin 2 → α) (s : Option κ → α) (j : ι) : α :=
  Sum.elim b s (T.lab.symm j)

/-- Site of each body. -/
def site : ι → Option (Option κ) :=
  T.bodies (fun _ => Y.traveler) Y.station

/-- Raw binary displacement dotted with relative velocity (radial cut function). -/
def rad (z : Phase ι d) : ℝ :=
  ⟪z.1 (T.bin 1) - z.1 (T.bin 0), z.2 (T.bin 1) - z.2 (T.bin 0)⟫

variable (m : Mass ι)

def M := m (T.bin 0) + m (T.bin 1)

def μ := m (T.bin 0) * m (T.bin 1) / T.M m

/-- Kepler coefficient. -/
def k := m (T.bin 0) * m (T.bin 1) * Real.sqrt (T.μ m)

/-- Masses of the separate sites (traveler and stations). -/
def sep : Mass (Option (Option κ)) :=
  Y.labelCases (T.M m) (m ∘ T.sta)

/-- Multiply outer Jacobi vector by this for displacement traveler minus station. -/
def rel (i : Option κ) :=
  sign i / Real.sqrt (Y.red (T.sep m) i)

/-- Offset coefficient of each body within its site.
The position equals site position plus this times y. -/
def offset : ι → ℝ :=
  T.bodies
    (fun a => (if a = 0 then -m (T.bin 1) else m (T.bin 0)) / T.M m / Real.sqrt (T.μ m))
    (fun _ => 0)

/-- Binary Jacobi vector. -/
def relBin : Config ι d →L[ℝ] V d :=
  Real.sqrt (T.μ m) • Y.delta (T.bin 1) (T.bin 0)

/-- Binary center. -/
def center : Config ι d →L[ℝ] V d :=
  (T.M m)⁻¹ • (m (T.bin 0) • proj (T.bin 0) + m (T.bin 1) • proj (T.bin 1))

/-- Site centers. -/
def sites : Config ι d →L[ℝ] Config (Option (Option κ)) d :=
  pi (Y.labelCases (T.center m) (fun i => proj (T.sta i)))

def binary : Phase ι d →L[ℝ] Bin d :=
  prodMap (T.relBin m) (T.relBin m)

def insert : V d →L[ℝ] Config ι d :=
  pi fun j => T.offset m j • 1

def spread : Config (Option (Option κ)) d →L[ℝ] Config ι d :=
  pi fun j => proj (T.site j)

variable [Fintype κ]

def read (ε : ℝ) : Phase ι d →L[ℝ] (Bin d × Y (Option κ) d) :=
  (T.binary m).prod <|
    (Y.ofPhase (T.sep m)).comp (prodMap (ε • T.sites m) (T.sites m))

/-- Reconstruct a centered state (ε ≠ 0). -/
def write (ε : ℝ) : (Bin d × Y (Option κ) d) →L[ℝ] Phase ι d :=
  (prodMap (T.insert m) (T.insert m)).comp (fst ℝ _ _) +
    ((prodMap (ε⁻¹ • T.spread) T.spread).comp (Y.phase (T.sep m))).comp (snd ℝ _ _)

/-- Convert triple and sticking data to separate data. -/
def depart (i : Option κ) (ε : ℝ) (p : Triple.Pt d × Y κ d) :
    Bin d × Y (Option κ) d :=
  (Triple.binary d p.1,
    Y.split (T.sep m) i p.2 ((ε * T.rel m i) • p.1.1.1) (T.rel m i • p.1.2.1))

end Train

end OAI.MathematicalPhysics.NewtonianGravity.One
