module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.WaveHeight

/-! Applying the spectrum result at Lie levels. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable [HaveTapeTransfer] [ModesTheory.{0}]
  {R : Arith} [Arith.Ambient R] {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion P G}

theorem PrimeMotion.IsLevel.spectrum (h : m.IsLevel) :
    IsSpectrum m.retainedᶜ m.law := by
  obtain ⟨_, _, _, hp⟩ := h.exists_witness
  exact hp.spectral_energy.spectrum

theorem Tape.Label.Phase.mode_height {L : ℝ} {t : Tape P L} {l : t.Label G} (hp : l.Phase m) :
    HasAffineHeight l.source.height (modeEnergy m.retainedᶜ m.law) :=
  hp.affine.modeEnergy hp.spectral_energy

end OAI.NumberTheory.Langlands.ArithmeticIntersections
