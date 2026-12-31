module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height

/-!
# Side lemmas for reading the profiles section

* Signed value of the cost.
* Kernel identification also for varying thickness boxes covering a
  profile.
* Horizon law side conditions for `PrimeMotion`, including
  integrability in vague convergence and the mixture over primes.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith TimeGroup Profile Set _root_.MeasureTheory
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace Tape.Label

lemma earned (l : t.Label G) (ht : t.Valid) {w : ℝ} (hw : 0 ≤ w)
    (f : Profile G) :
    (t.T w).d (l.kernel w f) =
      -((t.mult : EReal) * l.source.height w f) := by
  have eq : ENNReal.ofReal t.mult * l.source.height w f =
      (t.T w).height (l.kernel w f) := by
    rw [KernelSource.height_of_nonneg _ hw,Bundle.height]
    exact ENNReal.mul_div_cancel (ENNReal.ofReal_ne_zero_iff.mpr ht.mult_pos)
      ENNReal.ofReal_ne_top
  rw [← (ht.neutral hw).neg_height, ← eq, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_ofReal,max_eq_left ht.mult_pos.le]

lemma Valid.kernel_boxes [LengthComplete R.G] {l : t.Label G}
    (hl : l.Valid) (ht : t.Valid) {w : ℝ} (hw : 0 ≤ w)
    (s : Finset (Box L)) {f : Profile G} (fit : f ≤ s.sup (fun B => B.profile (G := G))) :
    l.kernel w f = s.inf fun B => (t.evG B w).pull (l.slotK B w f) := by
  simp only [← hl.kernel_clip ht hw, ← (hl.kernel_laws ht hw).finset_sup,
    ← Finset.sup_inf_distrib_left,inf_eq_left.mpr fit]

end Tape.Label

namespace PrimeMotion.Valid

variable {m : PrimeMotion P G} (v : m.Valid)
variable {f : TimeGroup G → ℝ} (cf : Continuous f)

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
include v in
lemma prob_law (p) : IsProbabilityMeasure (m.law p) := by
  rw [m.law_eq_map p (v.measurable p).aemeasurable]
  exact (Measure.isProbabilityMeasure_map_iff (v.measurable p).aemeasurable).mpr inferInstance

include cf

lemma integrable_target (k : HasCompactSupport f) : Integrable f (kappa G) :=
  cf.integrable_of_hasCompactSupport k

omit [Group G] [IsTopologicalGroup G] in
lemma integrable_bin (x : Multiplicative ℝ) (p) :
    Integrable (fun g => f (x,g)) (m.measure p) :=
  (cf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end PrimeMotion.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections
