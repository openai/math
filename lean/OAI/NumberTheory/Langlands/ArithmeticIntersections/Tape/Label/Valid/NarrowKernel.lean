module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Narrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab

/-!
# Tape kernels are unchanged by narrowing
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid

variable {L M : ℝ} {R : Arith} {P : PrimePlaces R} {t : Tape P M}
variable {G : Type} [Group G] [MeasurableSpace G]
  [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} [LengthComplete R.G]

theorem narrow_kernel (hl : l.Valid) (ht : t.Valid) (h : L ≤ M) (hL : 0 < L)
    {w} (hw : 0 ≤ w) (f) :
    (l.narrow h).kernel w f = l.kernel w f := by
  refine Box.cover_induction hL
    (P := fun f ↦ (l.narrow h).kernel w f = l.kernel w f) ?_ ?_ f
  · intro B f hb
    rw [(hl.narrow h).kernel_fit (ht.narrow h hL) hw hb,
      narrow_slotK, hl.kernel_fit ht hw (B := B.relax h) hb]
    rfl
  · intro f g _ hf hg
    rw [((hl.narrow h).kernel_laws (ht.narrow h hL) hw).sup, (hl.kernel_laws ht hw).sup,
      hf, hg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid
