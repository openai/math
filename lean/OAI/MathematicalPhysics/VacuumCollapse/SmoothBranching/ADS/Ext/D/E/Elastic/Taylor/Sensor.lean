module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Oven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Chirp

/-!
# Axial transactions: geometric data

Parameters used in the expansion, F §D5.
All x-dependent quantities here, in the sense of active-variable
derivatives, are functions of $(b,X,s)$; phase gradients, background
metric and geometric coefficients in fact only need depend on $X,s$.

$τ^5$ is the dilation parameter as in `Place.Lamp`. Accuracy
will be measured in terms of `d`, its price. `w` is any common fee
sufficient for all the active-variable width charges, coefficient/bound
charges as below; it can be arbitrarily smaller than `d`.

* Germ data give the geometric expansion.
* Use one `Scene`, then one `Rail` per momentum.
* Phase gradient formula: plane momentum + chirp gradient,
  times the frequency and weight; plus infinitesimal shear.
  We incorporate $τ^{13}$ **into** the shear variables.
* Aperture hypotheses include reaching the reference section
  in the straight-line direction for transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix
open Oven Place

/-- Variables for coefficients of the launch stencil. These do not
need to see the geometry or knobs of any other momentum. -/
inductive LegKnob
  | germ (v : Touch.GermVar)
  | tau
  | x | z | weight | invWeight
  | shearA | shearX
  | curve (r : ℕ) (v : Song.Multi)

def germFee : Touch.GermVar → ℕ
  | none => 1
  | some i => i.1.1 + 1

variable [Zoom]

/-- Shared geometry. -/
structure Scene extends Patch where
  d : ℝ
  w : ℝ
  τ : K
  ζ : K
  germ : Touch.GermVar → K
  sRef : K

namespace Scene
variable (s : Scene)

/-- Reciprocal frequency. -/
def t (N : ℕ) := s.τ ^ (5*N)

def offset : Freq := fun _ => Pi.single 0 s.ζ

def xs (x : Pnt) : Fin 2 → K := ![x 1, x 2]

def Fits (P : Glass.Pattern) (metric : Pnt → SW.Mat K) : Prop :=
  ∀ (n : ℕ) x, x ∈ s.area → ∀ i j,
    Price ((n:ℝ) * (s.d/5 - 10000*s.w)) (metric x i j -
      ∑ k ∈ Finset.range n, s.τ^k *
        MvPolynomial.eval (xs x) (P.specialize s.germ k i j))

variable [FrameTheory]

def form : Song.Form K := fun n => Matrix.of (FrameTheory.copattern.specialize s.germ n)

structure Sound : Prop where
  width : 0 ≤ s.w
  tau : ExactPrice (s.d/5) s.τ
  zeta : Price (-s.w) s.ζ
  germ (i) : Price (-(germFee i * s.w)) (s.germ i)
  cosmo : s.Λ = s.τ^20 * s.germ none
  shift : s.ν = s.τ^3
  box (x) (hx : x ∈ s.area) : Price 0 x
  wide (x) (hx : x ∈ s.area) : disc s.w x ⊆ s.area
  symm (x) (hx : x ∈ s.area) : (s.g x).IsSymm
  hol (x) (hx : x ∈ s.area) : Hol s.g (disc s.w x)
  fits : s.Fits FrameTheory.pattern s.g
  cofits : s.Fits FrameTheory.copattern (fun x => (s.g x)⁻¹)

end Scene

structure Rail where
  x : K
  z : K
  weight : K
  curve : Song.Line K
  shearA : K
  shearX : K
  /-- Phase gradient in the active patch. -/
  p : Freq

namespace Rail
variable (l : Rail)

def knows (s : Scene) (N : ℕ) : LegKnob → K
  | .germ v => s.germ v
  | .tau => s.τ
  | .x => l.x
  | .z => l.z
  | .weight => l.weight
  | .invWeight => l.weight⁻¹
  | .shearA => l.shearA
  | .shearX => l.shearX
  | .curve r v => if 1 ≤ r ∧ r ≤ 10*N then (l.curve r).coeff v else 0

def cost := (l.z ^ 2 + l.x ^ 2)/2

def shear : SW.Vec K :=
  ![l.shearA, 0, l.shearX, -l.cost * l.shearA - l.x * l.shearX]

def tilt (s : Scene) := l.z - s.ν * l.cost

def ray (s : Scene) : Pnt := ![l.tilt s, l.x, 1]

def Y (s : Scene) (x : Pnt) : KV 2 :=
  ![x 1 - l.x * x 2, x 0 - l.tilt s * x 2]

def atRef (s : Scene) (y : KV 2) : Pnt :=
  ![y 1 + l.tilt s * s.sRef, y 0 + l.x * s.sRef, s.sRef]

def formula (s : Scene) (N : ℕ) : Freq := fun x =>
  ((s.t N)⁻¹ * l.weight) •
    Song.cov (10*N) s.τ l.x l.z l.curve (Scene.xs x) + l.shear

structure Valid [FrameTheory] (s : Scene) (N : ℕ) : Prop where
  x : Price 0 l.x
  z : Price 0 l.z
  weight : Price (-s.w) l.weight
  low : Low s.w l.weight
  shearA : Price (-s.w) l.shearA
  shearX : Price (-s.w) l.shearX
  curve {r} (hr : 1 ≤ r) (hle : r ≤ 10*N) (v) : Price (-s.w) ((l.curve r).coeff v)
  degree {r} (hr : 1 ≤ r) (hle : r ≤ 10*N) : (l.curve r).totalDegree ≤ Song.cap r
  null {r} (hle : r ≤ 10*N) : Song.eik s.form l.x l.z l.curve r = 0
  formula : Set.EqOn l.p (l.formula s N) s.area
  setup (x) (hx : x ∈ s.area) : (s.bench l.p x).Setup
  through (x) (hx : x ∈ s.area) (t : K) (ht : t ∈ Set.Icc (0 : K) 1) :
    x + (t * (s.sRef - x 2)) • l.ray s ∈ s.area

end Rail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
