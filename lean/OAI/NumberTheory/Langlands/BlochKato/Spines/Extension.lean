module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Hinge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalReindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMaker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.ChartReindex

/-!
# Extension across reindexing

Reconstruct the divisor upstairs from one representative, using epoch detection.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

public theorem extension [ArrowTheory] : Extension where
  lift b _ hj D _ h := by
    obtain ⟨Q,a,r⟩ := D.exists_rep h
    exact Slots.Represents.exists_divisor b
      ⟨b.good_of_reindex hj r.good, by simpa using r.pos, by simpa using r.width, r.ker⟩
      ((b.inv_reindex_iff hj).mp ((D.invariant _).inv rfl))

end OAI.NumberTheory.Langlands.BlochKato.Spines
