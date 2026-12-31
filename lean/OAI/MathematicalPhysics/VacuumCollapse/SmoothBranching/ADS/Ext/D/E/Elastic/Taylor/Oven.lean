module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame

/-!
# Axial transactions: local equation receipts

F §D5, adapted for ADS annular phase/chirp convention.
On one patch, with passive data fixed, after stripping phases.
This is the low-level vocabulary shared between the analytic wave construction
and the universal compact transaction. A receipt describes wave equations
on separated inputs; the response is computed by the density formulas below.
We do *not* need here to know how the solutions were obtained.

* One aperture (`Patch`), possibly many momentum labels (`Freq`).
* Each oscillatory amplitude is a field of $(b,X,s)$.
  Physical derivatives use $b=Z-\nu U$.
* Singleton solutions (`Primary`), virtual labels, and the missing (secular)
  labels.
* Fields and densities here are **raw**; rescalings by powers of frequency
  will be made separately for the transaction law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Oven

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

abbrev Pnt := KV 3
abbrev Wave := Pnt → SW.Mat KC
abbrev Freq := Pnt → SW.Vec K

structure Patch where
  area : Set Pnt
  ν : K
  Λ : K
  g : Pnt → SW.Mat K

abbrev Probe := Pnt → SW.Lane KC

def axis {R : Type} [Zero R] [One R] : SW.Vec R := Pi.single 0 1

/-- The density coefficient, convention like `Tree.current`
but ordinary derivatives inserted (no plane-wave minus sign extracted). -/
def cook {R σ : Type} [Field R] [CharZero R] [Finite σ] (Λ μ : R)
    (y : Finset σ → SW.Mat R)
    (dy : Fin 4 → Finset σ → SW.Mat R)
    (ddy : Fin 4 → Fin 4 → Finset σ → SW.Mat R)
    (I : Finset σ) : SW.Mat R :=
  μ • Series.mat
    (EE.density (Series.C Λ) (Tree.vol y) (Tree.series y) (Tree.inv y)
      (fun a => Tree.series (dy a))
      (fun a b => Tree.series (ddy a b)))
    (MI.mark I)

namespace Patch

variable (b : Patch)

def bg : Wave := fun x => (b.g x).map KC.ofK

def vol (x : Pnt) : K := K.sqrt (-(b.g x).det)

def partials : Fin 4 → Pnt :=
  ![Pi.single 0 (-b.ν), Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]

/-- Derivative on the label after stripping. -/
def der (p : Freq) (i : Fin 4) (f : Wave) : Wave :=
  fun x => difZ f x (b.partials i) + (KC.I * ↑(p x i)) • f x

def lin (p : Freq) (f : Wave) : Wave := fun x =>
  EE.linDensity b.Λ (b.vol x) (b.bg x) (b.bg x)⁻¹
    (fun i => b.der 0 i b.bg x)
    (fun i j => b.der 0 i (b.der 0 j b.bg) x)
    (f x)
    (fun i => b.der p i f x)
    (fun i j => b.der p i (b.der p j f) x)

section
variable {σ : Type} [Finite σ]

def density (p : σ → Freq) (f : Finset σ → Wave) (I : Finset σ) : Wave :=
  let d J := b.der (∑ i ∈ J, p i)
  fun x =>
    cook b.Λ (b.vol x) (fun J => f J x)
      (fun i J => d J i (f J) x)
      (fun i j J => d J i (d J j (f J)) x) I

open scoped Classical in
/-- Density source at I from strict subsets.
`f ∅` ignored; we supply the background here. -/
def src (p : σ → Freq) (f : Finset σ → Wave) (I : Finset σ) : Wave :=
  b.density p (fun J => if J = ∅ then b.bg else if J ⊂ I then f J else 0) I

/-- Equation at I. -/
def pnl (p : σ → Freq) (f : Finset σ → Wave) (I : Finset σ) : Wave :=
  b.lin (∑ i ∈ I, p i) (f I) + b.src p f I
end

/-- Coefficient from two waves, for stress. -/
def quad (p q : Freq) (f g : Wave) : Wave :=
  b.src (σ := Bool) (fun i => if i then q else p)
    (fun I => if false ∈ I then f else g) Finset.univ

end Patch

/-! ## Single-point frame -/

/-- Model transverse probe (and laboratory TT readout).
All terms here will admit expansion, including Gram normalization. -/
structure Bench where
  g : SW.Mat K
  p : SW.Vec K

namespace Bench

variable (z : Bench)

/-- Covector normalized on axis, and null-projected inverse metric. -/
def q := (z.p 0)⁻¹ • z.p

def u : SW.Mat K :=
  z.g⁻¹ - SW.sq z.g⁻¹ z.q • Matrix.vecMulVec axis axis

def k := z.u *ᵥ z.q

def screen (i : Fin 4) : SW.Vec K :=
  Pi.single i 1 - Pi.single 3 (z.k i / z.k 3)

def normalize (a : SW.Vec K) := (K.sqrt (SW.sq z.u a))⁻¹ • a

def co : Fin 2 → SW.Vec K :=
  let a := z.normalize (z.screen 1)
  let b := z.screen 2
  ![a, z.normalize (b - (a ⬝ᵥ (z.u *ᵥ b)) • a)]

def complexQ : SW.Vec KC := KC.ofK ∘ z.q
def complexU : SW.Mat KC := z.u.map KC.ofK
def h (i : Fin 2) : SW.Mat KC := (SW.pols z.co i).map KC.ofK

def read (f : SW.Mat KC) : SW.Lane KC := SW.readTT z.complexU z.h f
def test (L : SW.Mat KC) : SW.Lane KC := fun i => EE.pair (z.h i) L
def rest (L : SW.Mat KC) : SW.Mat KC :=
  SW.complement z.complexU⁻¹ z.complexQ axis L

structure Setup : Prop where
  rules : SW.Setup z.complexU⁻¹ z.complexU z.complexQ axis
  null : SW.sq z.complexU z.complexQ = 0
  frame : SW.Frame z.complexU z.complexQ axis z.h

end Bench

namespace Patch
variable (b : Patch)

def bench (p : Freq) (x : Pnt) : Bench := ⟨b.g x, p x⟩

def lab (p : Freq) (f : Wave) : Probe := fun x => (b.bench p x).read (f x)

def test (p : Freq) (L : Wave) : Probe := fun x => (b.bench p x).test (L x)

/-! ## Receipts

These assert *local equations only* (and, for singleton waves, liftability
needed for the transport estimate); input TT traces can be compared to a
specific launch/prescription separately.
-/

/-- Width control, some bound, and gauge. -/
structure Control (w : ℝ) (f : Wave) : Prop where
  hol (x) : x ∈ b.area → Hol f (disc w x)
  bound : ∃ q, ∀ x ∈ b.area, Price q (f x)
  slice (x) : x ∈ b.area → SW.Slice axis (f x)

/-- Six tested equations. -/
def Six (L : Wave) : Prop :=
  ∀ x ∈ b.area, SW.test axis axis (L x) = 0

/-- Four complementary equations at the probe.

Here and in missing-label readouts the probe momentum `p` is that of the
would-be missing **primary**, not the momentum of the coefficient. -/
def Four (p : Freq) (L : Wave) : Prop :=
  ∀ x ∈ b.area, (b.bench p x).rest (L x) = 0

structure Primary (w : ℝ) (p : Freq) (f : Wave) : Prop extends b.Control w f where
  solves : b.Six (b.lin p f)
  lifts : LiftsOn (b.lab p f) b.area

/-- Just the opposite wave in a prescribed-debt term.
Its momentum is minus the probe momentum, shifted by the common offset. -/
structure Debt (w : ℝ) (p q : Freq) (f : Wave) : Prop extends b.Control w f where
  solves : b.Four p (b.lin q f)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Wedge interaction, open on one leg. We only need the subsets avoiding
that leg. (For stress use all these receipts, one per leg.) -/
structure Open (w : ℝ) (p : σ → Freq) (i : σ) (f : Finset σ → Wave) : Prop where
  primary (j : σ) (hne : j ≠ i) : b.Primary w (p j) (f {j})
  control (I : Finset σ) (hi : i ∉ I) (hn : 2 ≤ I.card) : b.Control w (f I)
  virtual (I : Finset σ) (hI : I ⊂ Finset.univ.erase i) (hn : 2 ≤ I.card) :
    b.Six (b.pnl p f I)
  missing : b.Four (p i) (b.pnl p f (Finset.univ.erase i))
  lab (x) : x ∈ b.area → b.lab (p i) (f (Finset.univ.erase i)) x = 0

end Patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Oven
