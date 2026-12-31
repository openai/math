module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox
import OAI.NumberTheory.Langlands.Profile.Weight

/-! Even though transfer is stated independently of fullness,
under fullness its energy on a profile fitting a slot is simply
the origin quotient price plus an elementary moment term. Thus the
affine price of the slot agrees exactly with the kernel height at
all widths strictly above mass. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

open Filter Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable [Ambient R] [T2Space G] [SecondCountableTopology G] [HaveTapeTransfer]
variable (h : l.Phase m) {f : Profile G} {B : Box L} {w : ℝ}
include h

lemma height_energy (reg : l.Regular f) (hw : f.mass < w) :
    (l.source.height w f).toReal =
      (w-f.mass) * f.moment + (l.energy f.signal).toReal := by
  rw [h.affine _ _ hw,energyHeight,ENNReal.toReal_add ENNReal.ofReal_ne_top
    ((h.energy_ne_top _).mpr reg),ENNReal.toReal_ofReal
      (mul_nonneg (sub_nonneg.mpr hw.le) (moment_nonneg f))]

lemma energy_fit (full : t.Full) (reg : l.Regular f) (fit : f ≤ B.profile) :
    (l.energy f.signal).toReal = l.qdeg B 0 f + f.mass * f.moment := by
  rw [← sub_eq_iff_eq_add]
  refine tendsto_nhds_unique ?_ (reg.tendsto_height_sub h.label h.tape full fit)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop f.mass] with w hw
  rw [h.height_energy reg hw]
  ring

lemma price_exact (full : t.Full) (reg : l.Regular f) (fit : f ≤ B.profile)
    (hw : f.mass < w) :
    (l.source.height w f).toReal = l.qdeg B w f := by
  rw [h.height_energy reg hw,h.energy_fit full reg fit]
  refine Eq.trans ?_ (reg.runs_qdeg h.label h.tape B w).symm
  dsimp only
  rw [inf_eq_left.mpr fit]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase
