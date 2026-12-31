module

public import OAI.NumberTheory.Langlands.BlochKato.Cutting
public import OAI.NumberTheory.Langlands.BlochKato.Forge

/-! # Castability from a valid kit -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section

variable
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [Fam.SweepAPI] [StabilizeAPI]
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

theorem pressCast : CastAPI where
  castable k :=
    letI := k.cart.sound
    { close := fun h _ hc => h.close_admit k hc
      cast := fun h _ hc => h.cast_admit k hc
      decoupled := fun h _ _ hl => h.decoupled hl
      rel := fun h _ hc _ he =>
        (h.accurate hc he).mono (fun n a => (h.valid n).accurate_rel k hc a) }

end OAI.NumberTheory.Langlands.BlochKato.Kit
