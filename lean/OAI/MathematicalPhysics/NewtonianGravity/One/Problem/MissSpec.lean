module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Turn
public import OAI.MathematicalPhysics.NewtonianGravity.One.LinkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs

/-!
# Physical realization of steps

Paper I §§Q, ZD, M. Specification (see also `CanTurn`).

We consider a departure anywhere in the full track. After its flight
it arrives at the next processor; on that processor's success set
consider the output tile. If this output is also in track, we have all
the properties of the physical through step. Instead, if the output
*after unshifting* is in track, we get a miss on the future
side.

For the past miss consider instead *shifting* on arrival: if this
makes a successful input yielding an output in track, the output
is the point enjoying the scattered past. The shift preserves
flux.

These dynamics conclusions are conditional on no collision at
the relevant cut (for a through step, either end suffices).

We use digital execution guarantees here; not correctness (for
matching purposes) of the installed program. The latter is used
separately downstream, starting from the core.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Set Filter
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord
set_option maxSynthPendingDepth 3

variable {P : Problem}

open Miss
open Volume (err OnLine)

lemma station_name (P : Problem) (k : Stations (P.t.bin 0) (P.t.bin 1)) :
    ∃ j, (k : P.D.Body) = P.t.sta j := by
  obtain ⟨i | j, h⟩ := P.t.lab.surjective k.1
  · fin_cases i
    · exact False.elim (k.2.1 h.symm)
    · exact False.elim (k.2.2 h.symm)
  · exact ⟨j, h.symm⟩

/-- Physical properties at a departure query.
`ε` is the exponent loss allowed in the recession conclusion. -/
structure PhysicalAt (ε C : ℝ) (q : P.Query) : Prop where
  sweep : q.i = 0 →
    CentralSweep P.m q.x.c C (q.song.T 0) (q.song.D 0) q.flux (P.link.track q) q.point
      (P.m.vol (.joint q.x.E q.x.J))
  visit ⦃x⦄ : x ∈ P.link.track q →
    CallsAt (P.t.bin 0) (P.t.bin 1) (P.t.sta q.site) (err q.h) (err q.h)⁻¹ (q.point x).1
  segment ⦃x⦄ : x ∈ P.link.track q → P.link.arrive q x ∈ q.next.success →
    let y := q.next.exec (P.link.arrive q x)
    let T := q.song.T q.i
    y ∈ P.link.track q.next →
    (NoCollision P.m (q.point x) ∨ NoCollision P.m (q.next.point y)) →
    ∃ t ∈ Icc (T / C) (C * T),
      Segment P.m C (q.song.D q.i) t (q.point x) (q.next.point y) ∧
      |t / T - x.delay * q.time| ≤ err q.h ∧
      ∃ e : V P.D.d, ‖e‖ = 1 ∧
      ∀ u ∈ Icc 0 t, OnLine P.m ε (P.t.bin 0) (P.t.bin 1) (err q.h) e
        ((P.m.vf P.D.d).flow u (q.point x))
  signal ⦃x⦄ : x ∈ P.link.track q → P.link.arrive q x ∈ q.next.success →
    q.next.unshift (q.next.exec (P.link.arrive q x)) ∈ P.link.track q.next →
    NoCollision P.m (q.point x) →
    Miss.Signal P.m .future C (q.song.T q.i) q.V (q.point x)
  shift_carries : Carries q.next.flux q.next.flux q.next.shiftPast univ
  shift_eligible ⦃x⦄ : x ∈ P.link.track q →
    q.next.shiftPast (P.link.arrive q x) ∈ q.next.eligible
  signalPast ⦃x⦄ : x ∈ P.link.track q →
    let z := q.next.shiftPast (P.link.arrive q x)
    let y := q.next.exec z
    z ∈ q.next.success →
    y ∈ P.link.track q.next →
    NoCollision P.m (q.next.point y) →
    Miss.Signal P.m .past C (q.next.song.T q.next.i) q.next.V (q.next.point y)

def Physical (P : Problem) : Prop :=
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ B : P.Outer → ℝ,
    ∀ᶠ q in P.queries, ∀ C, B q.o ≤ C → PhysicalAt ε C q

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
