module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Preamble.Morning
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Shoulder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Admit

/-!
# Rooted calendars

At any daylight, all the horizontal geometrical parameters
can be settled together. We use as other inputs the year readiness
for the climate argument, as well as seating and a shoulder stabilization
law for basic tide-readiness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission Regional

theorem sapling [StandardLaw] [HasDonors g W.T.K] (L : Daylight g.setup)
    (years : W.Executed)
    (sky : W.toPallas.YearReady) (arm : Gig.Shoulder W.toPalace)
    (r : ∀ {I : Type} {U : UFrame I} {c x} {d : Deck U} {m s j},
      RRoom W c x d m s j → (W.rSeat c x d m).Seated)
    (gen : ∀ {I : Type} {U : UFrame I} {S u x} {d : Deck U} {m s j},
      GRoom W S u x d m s j → (W.gSeat S u x d m).Seated) :
    ∃ α : Preamble W, α.Rooted L := by
  obtain ⟨donor, good, -, split⟩ := HasDonors.exists g W.T.K 1 g.S₀ 0
  obtain ⟨_, short⟩ := Spark.exists_short g 0
  obtain ⟨back, -, -, adequate⟩ := Backdrop.issue
    (slotPrice g L W.scope) ⟨donor, good, split⟩ _ short
  let α : Preamble W := ⟨back, Regional.cradle g _, Sunup.base back.q.p⟩
  have gu : α.GU := years.gUp subset_rfl α.s
  refine ⟨α, rfl, rfl, adequate, years.rUp, gu, years.seal, ?_, ?_, ?_⟩
  · intro I U x good
    obtain ⟨t,books⟩ := (α.primary_hot adequate good).books sky α.pole.good
    exact ⟨t,books.fits,books.climate⟩
  · intro I U N x p lit d
    have room := lit.room d zero_lt_one
    exact (arm.ready (r room) (α.pair_good d) room.covers).1
  · intro d
    have room := Preamble.hall_room gu d zero_lt_one
    exact (arm.ready (gen room) (α.pair_good d) room.covers).1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
