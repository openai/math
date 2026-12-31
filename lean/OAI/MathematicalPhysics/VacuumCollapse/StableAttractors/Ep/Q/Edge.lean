module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap.ThirdPacketGap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Flare

/-!
# Edge reading interface

Transfer in two stages:

1. Dark-pair flight measurements see the physical generator's drift after
   subtracting changes of emission frames.
2. On the edge probe grid these readings control a slow phase-space symbol,
   thus determining its low jets and the resulting frame gap (`Gap`).

This file separates the two. We state (1)'s output parametrically: for
any given solution of the short physical transport equation, with only a
coarse upper bound `d` on the mismatch near this probe's point
(at time 0), the selected column is pointwise controlled with
a gain (down to a fixed threshold).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Edge

set_option autoImplicit false

open Packet PS ER Fifth Gap
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- Tube for the edge calculation (short journey only). -/
def tube (P : Probe) (Z : ℋ Z4) : Prop :=
  K.Bd (-0.05*q) (X.tail Z.1 - (probeRay P (Z.1 0)).1) ∧
  K.Bd (0.95*q) (Z.2 - (probeRay P (Z.1 0)).2) ∧
  Ev (Z.1 0 ∈ Set.Icc (-1.01*Δ) (0.01*Δ))

section
variable [Cur]

def point (P : Probe) : Z4 :=
  (X.cons 0 (probeRay P 0).1, (probeRay P 0).2)

def mismatch (h : TenF) (i : ℤ) (S : Symb) : Symb :=
  S - reset q i (linLowLF h) 1

end

/-- Symbol for comparing current reset at time 0 (`mismatch`)
with the previous one via propagation. `d` can be any preliminary
cost for the mismatch in the tube. -/
structure Test (h : ℋ TenF) (i : ℋ ℤ) (P : Probe)
    (S : ℋ Symb) (d : ℝ) : Prop where
  sym {Z : ℋ Z4} : tube P Z → K.ASym Gap.cap 200 S Z
  evolve {Z : ℋ Z4} : tube P Z → K.Bd (-1)
    (pd (.inl 0) S Z -
      ((qScope.plan.prod 1 (base 1) S Z - qScope.plan.prod 1 S (base 1) Z) +
        delta i h 1 Z))
  start {Z : ℋ Z4} : tube P Z → Ev (Z.1 0 = -Δ) → K.Bd (-1)
    (S Z - reset q (i - 1) (linLowLF h) 1 (X.cons 0 (X.tail Z.1), Z.2))
  finish {Z : ℋ Z4} : tube P Z → Ev (Z.1 0 = 0) →
    K.Bd d (mismatch h i S Z)

/-- Intermediate measurement of the mismatch column. -/
def Measured (h : ℋ TenF) (i : ℋ ℤ) : Prop :=
  ∀ (P : Probe), P.trip = false → ∀ (S : ℋ Symb) (d : ℝ), Test h i P S d →
    K.Bd (max (d - 0.02*q) (-0.434))
      ((mismatch h i S (point P)).mulVec (Pi.single (index P) 1))

/-- Stage (2). -/
def Recovery : Prop :=
  ∀ (h : ℋ TenF) (i : ℋ ℤ), Clean h → Measured h i →
    K.Bd (-0.42) (frameGap h i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Edge
