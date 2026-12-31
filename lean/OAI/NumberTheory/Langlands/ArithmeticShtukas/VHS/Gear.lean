module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Axis

/-!
# Shared contact thresholds of a vertical campaign

The pair captures choice data only. A gear can be ready on its own
for the spark, and ordered high enough to qualify each sponsor's
campaign (defined later).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)


structure Gear (g : Config F) where
  D : Domain g.clock
  t : TariffCard

structure Gear.Ready (e : Gear g) (b : Spark g) : Prop where
  zone : Zone b e.D
  ordered : Ordered e.D e.t

theorem Gear.after {I : Type*} [Finite I] (hs : b.Short)
    (h : Domain g.clock → I → ℝ) :
    ∃ e : Gear g, e.Ready b ∧ ∀ i, h e.D i ≤ e.t.g := by
  obtain ⟨D, z⟩ := zone b hs
  obtain ⟨t, c, le⟩ := Ordered.after_all z.good (h D)
  exact ⟨⟨D, t⟩, ⟨z, c⟩, le⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
