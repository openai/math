module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Screen

/-!
# Carrier/venue interface

The linear theory proofs are split in two. `ChamberTheory` gives
what is needed on carriers for the full leading solver; then
`VenueTheory` includes harmonics and the required price estimates.
Other (especially sharp) estimates on carriers are also used without
going through the full venue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]

open Camp

/-- Qualitative regularity on the data for asking for existence.
At each point there is a price that works for all angular steps. -/
def Reachable {T : Troupe} (U : Tray T) (y : Vars) :=
  U.Room 1 y ∧ ∃ A, ∀ a : Slide thin, a.Pays 1 →
    Money U (a.test haze_le_thin) 1 A A A (fun _ => y)

class ChamberTheory : Prop where
  unique {T : Troupe} {p : Camp T} {D k} {U : Tray T} {lock y z z'} :
    p.Pace D → p.RegularStatic k → lock ≤ !T.primary →
    U.Answer p lock y z → U.Answer p lock y z' → z = z'
  /-- Pointwise a priori estimate (including step differences). -/
  fee {T : Troupe} {p : Camp T} {k} {U : Tray T} {lock y z}
      {a : Slide thin} {q E A} :
    p.Pace 1 → p.RegularStatic k → lock ≤ !T.primary →
    a.Pays 1 → Market U (a.test haze_le_thin) (fun _ => p) q E →
    U.Answer p lock y z →
    Money U (a.test haze_le_thin) q A A (A*p.eps) (fun _ => y) →
    let B := A*E^60
    Money U (a.test haze_le_thin) q B (B*p.eps) B (fun _ => z)
  /-- Existence, including joint liftability on a test family. -/
  reach {T : Troupe} {P R : Type} [Reps P R] {p : P → Camp T}
      {k} {U : Tray T} {lock y} :
    Camp.Joint p → (∀ x, (p x).Pace 1) →
    (∀ x, (p x).RegularStatic k) → lock ≤ !T.primary →
    Vars.Joint y Set.univ → (∀ x, Reachable U (y x)) →
    let z x := U.answer (p x) lock (y x)
    (∀ x, U.Answer (p x) lock (y x) (z x)) ∧ Vars.Joint z Set.univ

class VenueTheory : Prop where
  head {T : Troupe} {p : Camp T} {s M} :
    p.Licensed s M → s.Head M T.noise
  arc {T : Troupe} {p : K → Camp T} {s M} :
    Tour p s M → Seat.HeadArc s M T.noise
  /-- Jointness; a single static Green kernel suffices for
  our use here even though we allow the meter to vary. -/
  joint {T : Troupe} {P R : Type} [Reps P R] {p : P → Camp T} {s M S} {k} :
    (∀ x ∈ S, (p x).Accord (s x) (M x)) →
    (∀ x ∈ S, (p x).RegularStatic k) →
    Seat.Joint s S →
    (∀ g : Test S, Camp.Joint (fun x => p (g.app x))) →
    Seat.HeadJoint s M S T.noise
  /-- For probe data and other carrier responses. -/
  page {T : Troupe} {p : Camp T} {s} {d : Dress} {y lock} :
    p.Licensed s d.M → T.noise = true → lock ≤ !T.primary →
    Page d T y →
    let z := s.resolvent lock y
    Page d T z ∧ T.all.Answer p lock y z

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

theorem Reachable.answer [ChamberTheory] {T : Troupe} {p : Camp T}
    {k} {U : Tray T} {l y} (r : Reachable U y)
    (a : p.Pace 1) (g : p.RegularStatic k) (b : l ≤ !T.primary) :
    U.Answer p l y (U.answer p l y) := by
  obtain ⟨_,h⟩ := r.2
  let s : Slide thin := dry.run
  have m := h s (by change 1*0 ≲ₖ[thin] 0; rw [one_mul])
  exact (ChamberTheory.reach (joint_const _ _ a.toStandard) (fun _ => a)
    (fun _ => g) b (m.joint fun _ => r.1.toTwist.toHolds) (fun _ => r)).1 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
