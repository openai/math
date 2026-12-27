module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Point
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Panel.SegmentTest

/-!
# Turning prime-matrix estimates into discrepancy

See `Point.lean` for signatures. For `cone_dual`, use a long grid with a
sinc-windowed pulse (`cone`). A large dual peek at the prime matrix
turns into a bounded Lipschitz test. The masks allow killing any sparse
locations.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

theorem segmentLaw : SegmentLaw := by
  exact segment_rate Target.radio

theorem gain_dual : GainDual := by
  exact Panel.ofPair Target.radio

theorem cone_dual : ConeDual := GainDual.cone gain_dual

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
