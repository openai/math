module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeOverlap
import OAI.NumberTheory.Langlands.Profile.Mass
/-!
# Overlap after a common prior

Its elementary continuity properties. For applying the upper density
argument, shift the width to its residual.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open FundamentalCurve.Contact

variable {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v)

private theorem shrink {L : Type} [Lattice L] [OrderTop L] [Ranked L]
    {x y : L} (h : x ≤ y) (z : L) :
    gap ⊤ (x ⊔ z) - gap ⊤ (y ⊔ z) ≤ gap ⊤ x - gap ⊤ y := by
  simp only [gap, top_inf_eq, sub_sub_sub_cancel_left]
  have h' := gap_anti_right h z
  rw [gap_eq, gap_eq, sup_comm z x, sup_comm z y] at h'
  linarith

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {P : PrimePlaces R} {r} {t : Tape P r}
  (l : t.Label G) (H : Profile G)

def afterOverlap : Overlaps G :=
  fun w d A E => e.tapeOverlap s l (w + H.mass) d (H + A) (H + E) -
    e.tapeOverlap s l (w + H.mass) d H H

variable [RankQuotients.{0}] [ChamberGrade] [s.Good] [EvalRank]

set_option backward.isDefEq.respectTransparency.types false in
theorem after_base {l : t.Label G} (hr : l.RankedPackets) :
    OverlapBase t.mult (e.afterOverlap s l H) := by
  have h (w) (hw : 0 ≤ w) := add_nonneg hw H.mass_nonneg
  have hH (A : Profile G) : H ≤ H + A := fun _ => le_add_of_nonneg_right (A.nonneg _)
  have hb := e.tapeOverlap_base s hr
  constructor
  · intro w d hw hd A E
    exact sub_nonneg.mpr (hb.mono (h _ hw) hd (hH A) (hH E))
  · intro w d hw hd A E
    rw [afterOverlap, sub_le_iff_le_add]
    refine (hb.bound (h _ hw) hd _ _).trans ?_
    rw [tapeOverlap, e.overlap_self, max_eq_left hd, hr.codim _ (h _ hw),
      min_eq_right (le_add_of_nonneg_left hw), Profile.mass_add]
    exact le_of_eq (by ring)
  · intro w d hw hd _ _ _ _ ha he
    rw [afterOverlap, afterOverlap]
    exact sub_le_sub (hb.mono (h _ hw) hd (add_le_add le_rfl ha)
      (add_le_add le_rfl he)) le_rfl
  · intro w hw A E d _ u _ hu
    dsimp only [afterOverlap, tapeOverlap]
    have hh : d ≤ width (-u) 0 := hu.trans (by simp [width])
    rw [e.overlap_prefix _ _ _ _ _ _ _ hh, e.overlap_prefix _ _ _ _ _ _ _ hh,
        e.overlap_eq, e.overlap_eq, sup_idem]
    exact shrink (sup_le (e.specCut_mono _ _ _ _ (hr.anti _ (h _ hw) (hH A)))
      (e.specCut_mono _ _ _ _ (hr.anti _ (h _ hw) (hH E)))) _
  · intro w d hw hd
    exact ((hb.continuous (h _ hw) hd).comp ((continuous_const.add continuous_fst).prodMk
      (continuous_const.add continuous_snd))).sub continuous_const
  · intro w hw A E
    exact (hb.continuous_time (h _ hw) _ _).sub (hb.continuous_time (h _ hw) _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
