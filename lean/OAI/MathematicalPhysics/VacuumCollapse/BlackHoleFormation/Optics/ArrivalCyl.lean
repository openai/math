module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

/-!
# Conformal cylinder

The cylinder is **closed**, including both walls `x=0` (scri), `x=w`, and times usually
`[0,∞)` or `ℝ`. For a `Good` cylinder the metric is regular in an open neighborhood,
the four-coordinates are temporally sliced, scri is a null future exit, and the other
wall is spacelike (either orientation). The cap on slice zero is the region from the
specified edge to the inner wall.

This file collects basic definitions; see `Defs` for regularity and optical concepts.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

open SmoothBranching

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

structure Cyl where
  g : V 4 → Mat 4 4
  w : ℝ
  times : Set ℝ

namespace Cyl

variable (c : Cyl)

def dom : Set (V 4) := {z | z 0 ∈ c.times ∧ x z ∈ Icc 0 c.w}

abbrev lor := Lor.ofSlice c.g

abbrev Causal : V 4 → V 4 → Prop := c.lor.Causal c.dom

abbrev Chron : V 4 → V 4 → Prop := c.lor.Chron c.dom

abbrev future : Set (V 4) → Set (V 4) := c.lor.future c.dom

abbrev chronFuture : Set (V 4) → Set (V 4) := c.lor.chronFuture c.dom

/-- Maximal open region of ambient C¹ regularity and temporal slicing. -/
def ambient : Set (V 4) := {z | ContDiffAt ℝ 1 c.g z ∧ ∀ᶠ p in 𝓝 z, Sliced (c.g p)}

def Outflow : Prop :=
  ∀ z ∈ c.dom, x z = c.w → (Cone.ofSlice (c.g z)).temporal (grad x z)

def Inflow : Prop :=
  ∀ z ∈ c.dom, x z = c.w → (Cone.ofSlice (c.g z)).temporal (-grad x z)

def cap (f : V 3 → ℝ) : Set (V 4) :=
  {z ∈ c.dom | z 0 = 0 ∧ f (ang z) ≤ x z}

structure Edge (k : ℕ) (f : V 3 → ℝ) : Prop where
  out : c.Outflow
  time : 0 ∈ c.times
  val : ∀ n, rad n = 1 → f n ∈ Ioo 0 c.w
  smooth : ∀ n, rad n = 1 → ContDiffAt ℝ k f n

end Cyl

def edgePt (f : V 3 → ℝ) (n : V 3) : V 4 := polar 0 (f n) n

def edgeMom (f : V 3 → ℝ) (n : V 3) : V 3 :=
  sp (grad (fun z => x z - f (ang z)) (edgePt f n))

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
