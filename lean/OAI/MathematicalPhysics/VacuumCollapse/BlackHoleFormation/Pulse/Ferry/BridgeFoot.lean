module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-!
# Footprint of a pulse in an ambient Tab

A Ferry is represented by two charts. Their *footprint* consists of
closed sets S, D: S is everything through the Kerr handoff seam, including
the regular Cauchy horizon itself. Only in the later set D do we also include
a full depth wall.

For S we provide a local criterion with weak one-sided clocks, to recognize
the retained part/core chamber through all seams. We also provide causal
exit facts which account for spatial infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Kerr

open SmoothBranching

structure Foot (b : Ferry) (X : Glue.Tab) where
  pp : OpenPartialHomeomorph (V 4) X.N
  ff : OpenPartialHomeomorph (V 4) X.N

/-- Nonzero weak clock differential. -/
def WeakAt {N : Mfd 4} (h : Lor N) (f : N → ℝ) (p : N) : Prop :=
  h.WTimeAt f p ∧ jac N line f p ≠ 0

namespace Foot

variable {b : Ferry} {X : Glue.Tab} (r : Foot b X)

def S := r.pp '' b.earlyP ∪ r.ff '' b.earlyF
def D := r.ff '' deck
def K := r.S ∪ r.D

def B := r.pp '' b.bottom
def T := r.ff '' b.top
def M := r.pp '' b.minus
def CH := r.pp '' b.ch

def v (p : X.N) := r.pp.symm p 0
def t (p : X.N) := r.ff.symm p 0
def lag (p : X.N) := b.lag (r.pp.symm p)

/-- Union membership at the three sides B, T, CH. -/
structure Sides (p q : X.N) : Prop where
  mem : q ∈ r.S ↔
    0 ≤ X.Ω q ∧ (p ∈ r.B → b.v0 ≤ r.v q) ∧ (p ∈ r.T → r.t q ≤ 0) ∧
    (p ∈ r.CH → 0 ≤ r.lag q)
  bottom : p ∈ r.B → q ∈ r.S → (q ∈ r.B ↔ r.v q = b.v0)
  top : p ∈ r.T → q ∈ r.S → (q ∈ r.T ↔ r.t q = 0)
  ch : p ∈ r.CH → q ∈ r.S → (q ∈ r.CH ↔ r.lag q = 0)
  minus : p ∈ r.M → q ∈ r.S → (q ∈ r.M ↔ X.Ω q = 0)

structure Fit : Prop where
  chartP : IsChart X.N 41 r.pp.symm
  chartF : IsChart X.N 41 r.ff.symm
  srcP : b.allP ⊆ r.pp.source
  srcF : b.allF ⊆ r.ff.source
  metricP : EqOn (X.h.inChart r.pp.symm).cone b.hP.cone r.pp.source
  metricF : EqOn (X.h.inChart r.ff.symm).cone b.hF.cone r.ff.source
  omegaP {z} : z ∈ r.pp.source → X.Ω (r.pp z) = x z / b.R
  omegaF {z} : z ∈ r.ff.source → X.Ω (r.ff z) = x z / b.R
  overlap {z y} : z ∈ r.pp.source → y ∈ r.ff.source →
    (r.pp z = r.ff y ↔ z ∈ strip ∧ b.toF z = y)
  closedK : IsClosed r.K

structure Geometry : Prop extends r.Fit where
  closedS : IsClosed r.S
  closedD : IsClosed r.D

  compactB : IsCompact r.B
  compactT : IsCompact r.T
  closedM : IsClosed r.M
  compactCH : IsCompact r.CH
  subB : r.B ⊆ r.S
  subT : r.T ⊆ r.S
  subM : r.M ⊆ r.S
  subCH : r.CH ⊆ r.S
  BD : Disjoint r.B r.D
  MD : Disjoint r.M r.D
  interD : r.S ∩ r.D = r.T
  edge : r.CH ∩ r.D = r.ff '' b.topCH

  sides {p} : p ∈ r.S → ∀ᶠ q in 𝓝 p, r.Sides p q
  deck {p} : p ∈ r.T → ∀ᶠ q in 𝓝 p, q ∈ r.D ↔ 0 ≤ X.Ω q ∧ 0 ≤ r.t q

  omegaS {p} : p ∈ r.S → 0 ≤ X.Ω p
  omegaM {p} : p ∈ r.M → X.Ω p = 0
  omegaCH {p} : p ∈ r.CH → 0 < X.Ω p
  /-- The whole F-face. -/
  scri : {p ∈ r.K \ r.M | X.Ω p = 0} = r.ff '' face
  clockB {p} : p ∈ r.B → WeakAt X.h r.v p
  clockT {p} : p ∈ r.T → X.h.TemporalAt r.t p
  clockCH {p} : p ∈ r.CH → WeakAt X.h.reverse r.lag p
  clockM {p} : p ∈ r.M → WeakAt X.h X.Ω p

  -- coordinate membership, also near the seams
  sP {z} : z ∈ r.pp.source → (r.pp z ∈ r.S ↔ z ∈ b.earlyP)
  sF {z} : z ∈ r.ff.source → (r.ff z ∈ r.S ↔ z ∈ b.earlyF)

structure Yes : Prop extends r.Geometry where
  shape : b.Shape
  /-- Inside S the missing boundary M is strictly on the incoming side. -/
  past : X.h.PastSet r.S r.M
  /-- Every causal path through S except paths in M has a future endpoint in S. -/
  future (p) : ¬ X.h.Ray (r.S \ r.M) p
  receive (p) : X.h.reverse.Ray r.S p → ¬ 0 < X.Ω (p 0)
  curvature {p} : p ∈ r.S → 0 < X.Ω p → |X.g.kretsch p| ≤ b.Kmax

def map {Y : Glue.Tab} (e : OpenPartialHomeomorph X.N Y.N) : Foot b Y :=
  ⟨r.pp.trans e, r.ff.trans e⟩

end Foot

/-- Gluing interface. Works in any eventual host with the indicated patch. -/
def Available (b : Ferry) : Prop :=
  ∃ (X : Glue.Tab) (r : b.Foot X),
    X.Ok 0 40 univ ∧ X.h.Regular 1 univ ∧ r.Yes ∧
    ∀ (Y : Glue.Tab) (e : OpenPartialHomeomorph X.N Y.N),
      X.Patch Y 40 r.K e → Y.Ok 0 40 univ → Y.h.Regular 1 univ → (r.map e).Yes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
