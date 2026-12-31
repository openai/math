module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HasHeightLaw.HeightLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Height transfer API

`Tape.Label.Phase.affine` is the stabilized affine formula in the
*original* tape. `Phase.spectral_energy` includes the energy results
and the mixed inequality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
open scoped ENNReal

/-- The energy determined by the affine formula.
Arbitrary values off nonnegative signals as in `IsEnergy`.

Using choice here avoids off-domain agreement issues; on nonnegative
signals in a phase the value can be computed from the height at a single
width by `Phase.affine`. -/
noncomputable def Tape.Label.energy (l : t.Label G) : (TimeGroup G → ℝ) → ℝ≥0∞ :=
  Classical.epsilon fun E => IsEnergy E ∧ HasAffineHeight l.source.height E

class HaveTapeTransfer : Prop where
  result {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {m : PrimeMotion P G} (h : l.Phase m) :
    HasHeightLaw l.source.height l.energy ∧
    IsSpectralEnergy l.energy m.retainedᶜ m.law ∧
    ∀ f : Profile G, l.energy f.signal ≠ ∞ ↔ l.Regular f

variable [Arith.Ambient R] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable [HaveTapeTransfer]

namespace Tape.Label.Phase

theorem height_law (h : l.Phase m) : HasHeightLaw l.source.height l.energy :=
  (HaveTapeTransfer.result h).1

theorem spectral_energy (h : l.Phase m) :
    IsSpectralEnergy l.energy m.retainedᶜ m.law :=
  (HaveTapeTransfer.result h).2.1

theorem energy_ne_top (h : l.Phase m) (f : Profile G) :
    l.energy f.signal ≠ ∞ ↔ l.Regular f :=
  (HaveTapeTransfer.result h).2.2 f

theorem affine (h : l.Phase m) : HasAffineHeight l.source.height l.energy :=
  h.height_law.affine

theorem isEnergy (h : l.Phase m) : IsEnergy l.energy :=
  h.spectral_energy.toIsEnergy

end Tape.Label.Phase
end OAI.NumberTheory.Langlands.ArithmeticIntersections
