module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.StepBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab

/-!
# Kernel equality from cell evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace DualSpindle

open Price

variable {B : Base} (d : DualSpindle B) {F : GField}

theorem kernel_of_cell (h : d.Good) (ht : d.etape.Turns d.r B.P)
    (hc : (d.color F).Valid) {w} (hw : 0 ≤ w)
    (he : ∀ (H : Box 0.54) {s} (hs : MeasurableSet s),
      (d.etape.evG H w).push ((d.color F).cell H w s) = d.s.slot w F (H.bar hs)) (f) :
    (d.label F).kernel w f = d.r.cut (d.s.slot w F f) := by
  let := h.primal
  have l : (d.label F).Valid := ht.label hc
  have kl := l.kernel_laws ht.valid hw
  have sl := ((h.spindle.holds hw).active (Set.mem_univ F)).toIsSlots
  have cs : Continuous (d.s.slot w F) := by
    suffices LipschitzWith 1 (d.s.slot w F) from this.continuous
    exact LipschitzWith.of_dist_le_mul fun _ _ => sl.rdist_le_mul _ _
  let P (f) := (d.label F).kernel w f = d.r.cut (d.s.slot w F f)
  have cp : IsClosed {f | P f} := isClosed_eq kl.continuous (d.r.isometry_cut.continuous.comp cs)
  have sup f g (hf : P f) (hg : P g) : P (f ⊔ g) := by
    unfold P at *
    rw [kl.sup, sl.slot_sup, d.r.cut_sup, hf,hg]
  refine Box.cover_induction (L := 0.54) (by norm_num) (P := P) ?_
    (fun f g _ => sup f g) f
  intro H x hx
  refine Box.bar_induction (P := P) ?_ ?_ (fun f g _ _ _ => sup f g) hx
  · exact cp.preimage (continuous_id.inf continuous_const)
  · intro C _ s hs
    exact (ht.kernel_bar hc hw C hs).trans (congrArg _ (he C hs))

end DualSpindle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
