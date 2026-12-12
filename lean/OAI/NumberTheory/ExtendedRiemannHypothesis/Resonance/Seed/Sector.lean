module

public import OAI.NumberTheory.Transcendence.Tensor.Price

/-!
# High seed / sector data

Part of the interface between the pulse and the high-digit upgrade.
See Definition a:seed and section "The angular clock" (~8247).
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

/-- A non-degenerate slope interval. -/
structure ClockSector where
  lo : ℝ
  hi : ℝ
  sep : lo < hi

namespace ClockSector

/-- Open sector in the right half-plane. -/
def interior (I : ClockSector) (P : Plane) : Prop :=
  0 < P 0 ∧ P 1 / P 0 ∈ Set.Ioo I.lo I.hi

/-- Magnitude bound on both endpoints. -/
def MBound (I : ClockSector) (M : ℝ) : Prop :=
  -M ≤ I.lo ∧ I.hi ≤ M

end ClockSector

/-- Geometry of one packet: only the endpoint bounds on the ratios relative
to `Ix.hi`, `Iy.lo` are recorded. `q` is the fixed prime (cast), `M` a common
large positive scale for all packets. -/
structure ClockTriple (q M : ℝ) (Ix Iy Iw : ClockSector) : Prop where
  Mx : Ix.MBound M
  My : Iy.MBound M
  Mw : Iw.MBound M
  mg : 1 / M ≤ Iy.lo - Ix.hi
  nx : Ix.hi - Ix.lo ≤ (Iy.lo - Ix.hi) / q^2
  ny : Iy.hi - Iy.lo ≤ (Iy.lo - Ix.hi) / q^2
  fw : ∀ a ∈ Set.Icc Iw.lo Iw.hi,
    (a - Ix.hi) / (Iy.lo - Ix.hi) ∈ Set.Icc (1 - 2 / q) (1 - 1 / (2 * q))

end OAI.NumberTheory.ExtendedRiemannHypothesis
