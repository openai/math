module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelForce
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAir

/-!
# Forced Jordan construction interface (V H4.1, J6)

Target: bend the *augmented* solution by a given affine defect per echo,
with a *conserved* source (mod terms that pair out). For use in the
adjoint PBH test at twist z with |z| ≥ 1.

`CanBend` is proved in Narrows and used in Reverse. The solution on
a wedge (`Bend`) has seam data regular enough for the unstable projection,
with echo law perturbed by an arbitrary given unstable orbit. It is
`Fed` by two echoes of a short seed force F on the cylinder, allowing
us to read this seam jump on a single block using the retarded coefficient
of F on the cylinder.

F is the sum of a gauge term (`Colorless`; invisible to an adjoint dark
mode) and the image of a smooth flat stress f on a possibly different
wedge. f is conserved in the relevant region modulo a telescoping term
(`Kept`).

Coordinates: wedge and stress in alignment coordinates, F on the cylinder
in the lab; `labFromStress` includes coordinate conversion. Real pairs
(false, true) for complex forcing and solution. The time shift `shift L`
evaluates at time t+L.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false

open scoped ContDiff
open Filter Topology

open Aug ER Wedge Kernel

/-- Pair up two consecutive echoes of a compact-time seed; the resulting
acceleration is used only on one block. -/
def pair (z : ℂ) (L : ℝ) (F : Bool → TenF) (i : Bool) : TenF :=
  F i + spin z (fun j => shift (-L) (F j)) i

variable {c : Source.Config}

/-- A prescribed affine echo defect as in H4.1. We can use an arbitrary pair
of unstable vectors here; neither unstable defect needs to be in a specified
generalized eigenspace. -/
structure Bend (s : Station c) (D : Drum) (z : ℂ)
    (b : Bool → s.U) (x : Bool → Run c ℝ) : Prop where
  reg (i) : (s.deckPlay D).Reg Set.univ c.W (x i)
  has (i) : ((s.deckPlay D).linSnap 0 (x i) 0).Has
    ((s.deckPlay D).slice 0) (work c)
  twist (i) : (s.deckPlay D).Same Set.univ ((x i).shift s.L)
    (spin z x i + s.orbit.continued (b i))

/-- Seed realizes this equation on a block, and has the right time support. -/
structure Fed (p : Play c) (z : ℂ) (x : Bool → Run c ℝ)
    (F : Bool → TenF) : Prop where
  block (i) : p.Lin p.block (.ofForce (pair z p.L F i)) (x i)
  transient (i) : Transient c (F i)
  during (i) : During (Set.Icc (-p.L) p.L) (F i)

/-- Stress seed conserved (mod echo differences) in the required interior. -/
structure Kept (s : Station c) (E : Drum) (z : ℂ)
    (f : Bool → TenF) (d : Bool → VecF) : Prop where
  stress (i) : Flat E (f i)
  current (i) : Flat E (d i)
  div (i) (x) : x ∈ E.wedge → x ∈ E.punct → s.airGap x ≤ 0 → ∀ᶠ y in 𝓝 x,
    divPhys (fun z => -z 0) s.orbit.pull (f i) y =
      d i y - spin z (fun j => shift (-s.L) (d j) y) i

/-- Acceleration is a gauge force. -/
structure Colorless (s : Station c) (F : TenF) (a : VecF) : Prop where
  transient : Transient c F
  reg : COn 500 a (Cyl.tube 1)
  start : ∃ t, ∀ x ∈ Cyl.tube 1, x 0 ≤ t → a x = 0
  eq (x) : x ∈ Cyl.tube 1 →
    F x = toAccel (s.orbit.g x) (s.orbit.law.B s.orbit.g a x)

/-- Forced Jordan construction property. -/
def CanBend (s : Station c) : Prop :=
  ∀ (z : ℂ), 1 ≤ ‖z‖ → ∀ b : Bool → s.U, ∃ D E, s.Deck D ∧ s.Deck E ∧
    ∃ x F, Bend s D z b x ∧ Fed (s.deckPlay D) z x F ∧
    ∃ f d, Kept s E z f d ∧
      ∀ i, ∃ a, Colorless s (F i - s.labFromStress (f i)) a

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
