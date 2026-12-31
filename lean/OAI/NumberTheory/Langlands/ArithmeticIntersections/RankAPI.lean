module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Interpolates

/-!
# Interpolation API

The rank theorem and the pre-horizon probe test. The latter probes
the value at the **identity label**. If the kernel of a continuous
profile at width w still evaluates onto small slots on far bands
beginning at Y, then that profile integrates to at most w on the
corresponding distant window (along Y).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

def Tape.Label.Probe (l : t.Label G) (m : PrimeMotion P G) : Prop :=
  ∀ {w : ℝ}, 0 < w → ∀ {f : Profile G}, Continuous f.toFun →
    ∀ {F : Filter ℝ}, F ≤ atTop →
      (∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ y in F, ∀ B : Box L,
        B.band.lo = y → B.band.len = x → B.age = b →
        (t.evG B w).push (l.kernel w f) = ⊤) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in F, horizonSum m.measure (fun z => f z⁻¹) y ≤ w + ε

class HaveTapeRank : Prop where
  result {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {m : PrimeMotion P G} (h : l.PrePhase m) :
    l.Probe m ∧ (m.Horizon → l.Interpolates)

variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable [HaveTapeRank]

theorem Tape.Label.PrePhase.probe (h : l.PrePhase m) : l.Probe m :=
  (HaveTapeRank.result h).1

theorem Tape.Label.Phase.interpolates (h : l.Phase m) : l.Interpolates :=
  (HaveTapeRank.result h.toPrePhase).2 h.horizon

end OAI.NumberTheory.Langlands.ArithmeticIntersections
