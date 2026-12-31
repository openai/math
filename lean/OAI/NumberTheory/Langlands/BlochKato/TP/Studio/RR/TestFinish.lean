module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Grip
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tray

/-!
Kernel identity API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable (K) [T2Space K] [HaveEdgeGeometry]

theorem testAPI : TestAPI K where
  rect {E} {X} h _ _ ne p hp hb d := by
    let Y := Tray.fromPlate X h
    have hz := Y.rectPlate.mpr h
    have z := congrArg Pebble.sub (hz.sieve_profile (B := d) ne p hp hb)
    unfold soak at z
    rw [Tray.jPlate, Tray.jPlate] at z
    exact z

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
