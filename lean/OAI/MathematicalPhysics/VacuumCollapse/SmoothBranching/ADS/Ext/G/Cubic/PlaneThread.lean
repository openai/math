module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# G iteration: Rosen plane kernel

Conventions and interface for the plane computation. Black-hole manuscript,
`gfast`: plane constraints, flat four-wave coefficient, ruling inversion.
In the Penrose limit the proper slots obey the corresponding equations on a
Rosen plane metric. We'll compute the screen stress of gravitational
triads on that plane metric.

* `ZeroTheory`: linear uniqueness (needed to eliminate poles reaching the limit).
* `KernelData` + `KernelTheory`: memory-kernel formula for the cubic response
  as a function of offset frequency.
* `Solver`: right inverse for width synthesis (an ODE on the ray).
  Fourier synthesis in the exterior argument will supply these widths to
  the kernel via `KernelTheory`.

All of this is per-ray (per thread), with parameter estimates for the
inverse. We only need three fixed tilt directions for this step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

/-! ## Ray coordinates -/

/-- Screen indices are 2 and 3 in ray coordinates. -/
def yyIx (i : Fin 2) : Fin 4 := Fin.natAdd 2 i

def yy {α : Type} (g : Sq 4 α) : Sq 2 α :=
  g.submatrix yyIx yyIx

/-- (retarded coordinate, radial coordinate, two screen coordinates). -/
def point {α : Type} (U z : α) (Y : Col 2 α) : Col 4 α :=
  Fin.cons U (Fin.cons z Y)

section
variable [Zoom]

def chi (z : K) : K := K.pi / 2 - z

/-- Reference screen size. -/
def Lt (z : K) : K := chi z / z.sin

end

namespace Plane
section
variable [Zoom]

/-! ## The plane metric -/

structure Thread where
  /-- conformal screen metric -/
  H : K → Sq 2 K
  /-- compact shift (sign convention: compact cross component is `-D`) -/
  D : K → K

structure Gloss {A R : Type} [Reps A R] [Arcs A] (Z : K) (f : K → A) : Prop where
  lift : LiftsOn f (Icc 0 Z)
  hol : ∀ z ∈ Icc 0 Z, HolAt f z

namespace Thread

variable (t : Thread)

def dH (z : K) : Sq 2 K := difZ t.H z 1

structure Span (Z : K) : Prop where
  ok : 0 < Z ∧ Z < K.pi / 2
  HGloss : Gloss Z t.H
  DGloss : Gloss Z t.D
  lift_dH : LiftsOn t.dH (Icc 0 Z)
  Hsym : ∀ z ∈ Icc 0 Z, (t.H z).IsSymm
  h00 : ∀ z ∈ Icc 0 Z, 0 < t.H z 0 0
  hdet : ∀ z ∈ Icc 0 Z, 0 < (t.H z).det
  dne : ∀ z ∈ Icc 0 Z, t.D z ≠ 0

/-- Angular kinetic energy. -/
def eta (z : K) (e : Col 2 K) : K :=
  dotProduct e ((t.H z)⁻¹ *ᵥ e) / 2

/-- Width coordinate, determined by completing the phase to an eikonal. -/
structure Lens (Z : K) (e : Col 2 K) (W : K → K) : Prop where
  gloss : Gloss Z W
  zero : W 0 = 0
  der : ∀ z ∈ Icc 0 Z, difZ W z 1 = t.eta z e * t.D z / chi z ^ 2

/-- Rosen metric (physical). -/
def metric (x : Col 4 K) : Sq 4 K :=
  let z := x 1
  let d := -(t.D z / z.sin ^ 2)
  let B := Lt z ^ 2 • t.H z
  !![0, d, 0, 0;
     d, 0, 0, 0;
     0, 0, B 0 0, B 0 1;
     0, 0, B 1 0, B 1 1]

end Thread

/-! ## Triads -/

def freq (e : Col 2 K) (k : K) (i : Fin 3) : Col 4 K :=
  point (lambda i) 0 ((slope i * k.sqrt) • e)

abbrev Sound := Col 4 K → Sq 4 KC
abbrev Amp := K → Sq 4 KC
abbrev Slopes := Fin 3 → Sq 2 K

/-- A compact amplitude determines a physical perturbation in a given mode. -/
def play (v : Col 4 K) (h : Amp) : Sound := fun x =>
  KC.wave (dotProduct v x) • (((x 1).sin ^ 2)⁻¹ • h (x 1))

structure FairAmp (Z : K) (h : Amp) : Prop where
  gloss : Gloss Z h
  symm : ∀ z ∈ Icc 0 Z, (h z).IsSymm
  /-- gauge -/
  slice : ∀ z ∈ Icc 0 Z, ∀ i, h z 0 i = 0
  val : yy (h 0) = 0

def slopeAt (h : Amp) : Sq 2 KC :=
  yy (difZ h 0 1)

def singles (e : Col 2 K) (k : K) (s : Fin 3 → Amp) (i : Fin 3) : Sound :=
  play (freq e k i) (s i)

/-- Pairs indexed by the *missing* letter; their frequency is minus
the frequency of that letter. -/
def pairs (e : Col 2 K) (k : K) (p : Fin 3 → Amp) (i : Fin 3) : Sound :=
  play (-freq e k i) (p i)

/-! ## Einstein variations at `(0,z,0)` -/

def testAt (z : K) (g : Col 4 K → Sq 4 K) : Sq 4 K :=
  EE.Spot.einstein 0 g (point 0 z 0)

variable (t : Thread)

def e₁ (f : Sound) (z : K) : Sq 4 KC :=
  var1 (testAt z) t.metric f

def e₂ (f g : Sound) (z : K) : Sq 4 KC :=
  var2 (testAt z) t.metric f g

def e₃ (f g h : Sound) (z : K) : Sq 4 KC :=
  var3 (testAt z) t.metric f g h

def duo (s p : Fin 3 → Sound) (i : Fin 3) (z : K) : Sq 4 KC :=
  e₁ t (p i) z + e₂ t (s (i + 1)) (s (i + 2)) z

def trio (s p : Fin 3 → Sound) (z : K) : Sq 4 KC :=
  e₃ t (s 0) (s 1) (s 2) z + ∑ i, e₂ t (s i) (p i) z

def Trial (Z : K) (B : K → Sq 4 KC) : Prop :=
  ∀ z ∈ Ioc 0 Z, ∀ i, i ≠ 1 → ∀ j, j ≠ 1 → B z i j = 0

/-- Proper slots solve the projected equations, with compact wall slopes as specified. -/
structure Played (Z : K) (e : Col 2 K) (k : K) (sl : Slopes) (s p : Fin 3 → Amp) : Prop where
  sfair : ∀ i, FairAmp Z (s i)
  pfair : ∀ i, FairAmp Z (p i)
  sslope : ∀ i, slopeAt (s i) = Tint.wash (sl i)
  pslope : ∀ i, slopeAt (p i) = 0
  sTrial : ∀ i, Trial Z (e₁ t (singles e k s i))
  pTrial : ∀ i, Trial Z (duo t (singles e k s) (pairs e k p) i)

def stress (e : Col 2 K) (k : K) (s p : Fin 3 → Amp) (z : K) : Sq 2 KC :=
  yy (trio t (singles e k s) (pairs e k p) z)

end

/-- Uniqueness on a proper harmonic in this gauge, and TT of the wall slope. -/
class ZeroTheory : Prop where
  slopeKill [Zoom] {t : Thread} {Z : K} {e : Col 2 K} {W : K → K} {k : K}
    (i : Fin 3) {v : Col 4 K} {h : Amp} :
    t.Span Z → t.Lens Z e W → 0 ≤ k → v = freq e k i ∨ v = -freq e k i →
    FairAmp Z h → slopeAt h = 0 → Trial Z (e₁ t (play v h)) →
    ∀ z ∈ Icc 0 Z, h z = 0
  trace_at [Zoom] {t : Thread} {Z : K} {e : Col 2 K} {W : K → K} {k : K}
    (i : Fin 3) {v : Col 4 K} {h : Amp} :
    t.Span Z → t.Lens Z e W → 0 ≤ k → v = freq e k i ∨ v = -freq e k i →
    FairAmp Z h → Trial Z (e₁ t (play v h)) →
    (Tint.wash ((t.H 0)⁻¹) * slopeAt h).trace = 0

/-! ## Memory kernel -/

abbrev Cell := Fin 2

section
variable [Zoom]

structure Kernel where
  c : K → Sq 2 K
  b : K → Sq 2 K
  A : K → Cell → Sq 2 K
  B : K → Cell → Sq 2 K
  h : K → Cell → K

namespace Kernel
variable (m : Kernel)

structure Lift (Z : K) : Prop where
  c : LiftsOn m.c (Icc 0 Z)
  b : LiftsOn m.b (Icc 0 Z)
  A : LiftsOn m.A (Icc 0 Z)
  B : LiftsOn m.B (Icc 0 Z)
  h : LiftsOn m.h (Icc 0 Z)

/-- Kernel applied to width and width derivative (in the W coordinate).
This is before restoring exterior factor `sin²/L²`. -/
def say (f₀ f₁ : K → K) (z : K) : Sq 2 K :=
  f₀ z • m.c z + (f₁ z / Lt z) • m.b z +
    ∑ j : Cell,
      ((Lt z * integralZ (boxZ 0 z) (fun y => m.h y j * f₀ y)) • m.A z j +
        integralZ (boxZ 0 z) (fun y => m.h y j * f₁ y) • m.B z j)

/-- Same, complexified and evaluated on a Fourier mode. -/
def tone (W : K → K) (k z : K) : Sq 2 KC :=
  let d : KC := 2 * K.pi * KC.I * k
  KC.wave (k * W z) • Tint.wash (m.c z) +
    (d / Lt z * KC.wave (k * W z)) • Tint.wash (m.b z) +
    ∑ j : Cell,
      integralZ (boxZ 0 z) (fun y => m.h y j * KC.wave (k * W y)) •
        (Lt z • Tint.wash (m.A z j) + d • Tint.wash (m.B z j))

end Kernel
end

class KernelData where
  kernel [Zoom] : Thread → Col 2 K → Slopes → Kernel

export KernelData (kernel)

/-- Eliminating the proper slots gives a kernel *independent of*
the offset frequency k. -/
class KernelTheory [KernelData] : Prop where
  lift [Zoom] {t : Thread} {Z : K} :
    t.Span Z → ∀ e sl, (kernel t e sl).Lift Z
  stress_eq [Zoom] {t : Thread} {Z : K} {e : Col 2 K} {W : K → K} {k : K}
    {sl : Slopes} {s p : Fin 3 → Amp} :
    t.Span Z → t.Lens Z e W → 0 ≤ k → Played t Z e k sl s p →
    ∀ z ∈ Ioc 0 Z, stress t e k s p z = (KC.I / (Lt z : KC) ^ 2) • (kernel t e sl).tone W k z

/-! ## Right inverse -/

section
variable [Zoom]

/-- Uniform geometry of the Rosen thread, up to the endpoint.
N a standard bound throughout. -/
structure Thread.Bound (t : Thread) (Z : K) (N : ℕ) : Prop where
  H : ∀ z ∈ Icc 0 Z, Cart.size (t.H z) ≤ N
  det : ∀ z ∈ Icc 0 Z, 1 ≤ N * (t.H z).det
  D : ∀ z ∈ Icc 0 Z, |t.D z| ≤ N
  lo : ∀ z ∈ Icc 0 Z, 1 ≤ N * |t.D z|
  dH : ∀ z ∈ Icc 0 Z, Cart.size (t.dH z) ≤ (N : K) / chi z

abbrev Palette (V : Type) := Fin 3 → V → Sq 2 K

variable {V : Type}

def gram [Fintype V] (s : V → Sq 2 K) : Sq 2 K :=
  let p := Matrix.of fun i v => s v 0 i
  p * pᵀ

/-- Available launch slopes for one frequency. They span quantitatively
(the first row determines a TT tensor). -/
structure Polar [Fintype V] (N : ℕ) (H : Sq 2 K) (s : V → Sq 2 K) : Prop where
  symm : ∀ v, (s v).IsSymm
  trace : ∀ v, (H⁻¹ * s v).trace = 0
  bound : ∀ v, Cart.size (s v) ≤ N
  minor : 1 ≤ N * (gram s).det

abbrev ColId (V : Type) := Fin 3 × (Fin 3 → V)

def direction (i : Fin 3) : Col 2 K :=
  ![![1, 0], ![0, 1], ![1, 1]] i

def ink (sl : Palette V) (c : ColId V) : Slopes :=
  fun i => sl i (c.2 i)

/-- Input data, including desired compact output T. -/
structure Need [Fintype V] (N : ℕ) (Z a : K)
    (t : Thread) (sl : Palette V) (T : K → Sq 2 K) : Prop where
  span : t.Span Z
  bound : t.Bound Z N
  polar : ∀ i, Polar N (t.H 0) (sl i)
  symm : ∀ z ∈ Icc 0 Z, (T z).IsSymm
  early : ∀ z ∈ Icc 0 Z, z ≤ a → T z = 0

abbrev Width (V : Type) := K → ColId V → K

/-- Widths solving the synthesis problem. `f₁` is the derivative
of `f₀` in the corresponding W coordinate. -/
structure Fill [Fintype V] [KernelData] (Z a : K)
    (t : Thread) (sl : Palette V) (T : K → Sq 2 K) (f₀ f₁ : Width V) : Prop where
  early : ∀ z ∈ Icc 0 Z, z ≤ a → f₀ z = 0 ∧ f₁ z = 0
  silent : (∀ z ∈ Icc 0 Z, T z = 0) → ∀ z ∈ Icc 0 Z, f₀ z = 0 ∧ f₁ z = 0
  der : ∀ z ∈ Ioo 0 Z, ∀ c : ColId V,
    difZ (fun y => f₀ y c) z 1 =
      f₁ z c * (t.eta z (direction c.1) * t.D z / chi z ^ 2)
  eqn : ∀ z ∈ Ioc 0 Z, T z = (z.sin ^ 2 / Lt z ^ 2) •
    ∑ c : ColId V,
      (kernel t (direction c.1) (ink sl c)).say (fun y => f₀ y c) (fun y => f₁ y c) z

/-- Regularity in z at disc width r, jointly with parameter regularity. -/
def strip {X : Type} (I : Pad X) (r : ℝ) (Z : K) :=
  I.prod (Mesh.disc r (Icc 0 Z)).pad

structure Calls [Fintype V] {X R : Type} [Reps X R]
    (N : ℕ) (I : Pad X) (r p : ℝ) (Z : K)
    (t : X → Thread) (sl : X → Palette V) (T : X → K → Sq 2 K) : Prop where
  width : r ∈ Ioc 0 1
  ok : 2 * mon r ≤ Z ∧ Z < K.pi / 2
  sep : ExactPrice 0 (chi Z)
  need : ∀ x ∈ I.s, Need N Z (mon r) (t x) (sl x) (T x)
  H : Fringe (strip I r Z) 0 (fun q => (t q.1).H q.2)
  D : Fringe (strip I r Z) 0 (fun q => (t q.1).D q.2)
  dH : Fringe (strip I r Z) 0 (fun q => (t q.1).dH q.2)
  palette : Fringe I 0 sl
  target : Fringe (strip I r Z) p (Function.uncurry T)

end

/-- The solver, with quantitative regularity. Price loss controlled in terms
of the standard geometry and polarization budget and number of controls. -/
class Solver [KernelData] : Prop where
  solve (V : Type) [Fintype V] (N : ℕ) : ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ [Zoom] {X R : Type} [Reps X R] (I : Pad X) (r p : ℝ) (Z : K)
      (t : X → Thread) (sl : X → Palette V) (T : X → K → Sq 2 K),
    Calls N I r p Z t sl T →
    ∃ f₀ f₁ : X → Width V,
      Fringe (strip I r Z) (p - fee * r) (Function.uncurry f₀) ∧
      Fringe (strip I r Z) (p - fee * r) (Function.uncurry f₁) ∧
      ∀ x ∈ I.s, Fill Z (mon r) (t x) (sl x) (T x) (f₀ x) (f₁ x)

end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
