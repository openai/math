module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Anniversary
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Return
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.TreasuryClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.KeeperClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.LowerClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.AviationClosure

/-! Returning at full rank. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K] [StabProjection K] [ArtinContact K]
  [PeriodRings] [LocalWDData]

open Capstone

public theorem anniversary (R : Rates K) [R.Valid] : Anniversary R := by
  constructor
  intro i ep p _ Δ I d _ _ _ _ _ _ _ _ c H ι V U n _ w t u r C pw air header s
  obtain ⟨T⟩ := Wire.shift C.D.E
  obtain ⟨Ω⟩ := pw.zoom (epoch := ep) T.target
  have coffer := Crown.treasury (epoch := ep) R
  have wire := Wire.warranty C.B T C.fixture.equipped C.ok air.extra.scalar C.scions C.all_sm
  refine settle (W := C.W) (B := C.B) coffer.troupe coffer.certified header
    (Palace.keeper R) pw Ω s.festal (air.lights _) ⟨_, _, C.works, C.bal⟩ ?_
  intro S safe ch sy win a
  have pl := C.D.baseline_plays win
  have ry := s.festal.legal.rate
  refine ⟨Visit.apparent pw ch sy ry air.extra C.scions pl, ?_⟩
  have good := s.festal.solos.good 0
  exact MX.lower pw ch s wire C.S ⟨good.sound, good.lesser⟩ sy good.rate ry safe Ω a

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
