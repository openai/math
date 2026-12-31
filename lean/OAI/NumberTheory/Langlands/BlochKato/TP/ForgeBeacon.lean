module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Beacon
import OAI.NumberTheory.Langlands.BlochKato.TP.Beam.Flight

/-! # From beacon criterion to witnesses (closure) -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem ForgeBeacon.proved : ForgeBeacon := by
  intro torque B _ _ T _ _ crit
  exact Beam.law torque crit (Beam.flight T.K)

end OAI.NumberTheory.Langlands.BlochKato.TP
