module

public import OAI.NumberTheory.Langlands.ArtinWitness
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.BaseAmbient

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# The finite-level separator calculated from field pricing
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open Filter
open scoped Topology

public theorem Priced.separation {R : Arith} [LengthComplete R.G]
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {F : GField} {l : t.Label F.G}
    (h : Priced F l) (ht : t.Valid) (hl : l.Valid) :
    l.Separation := by
  intro K U _ ho hku
  refine ⟨L, ht.pos, fun x _ _ => ?_⟩
  let c (a : ℝ) := (haarProb F.G).real U * (Real.exp x - 1) * (a * Price.rate F x)
  have lim : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous c := by unfold c; fun_prop
    simpa [c] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨c, lim, fun B e =>
    ⟨B.openBar ho.measurableSet, ?_, B.openBar_lsc _ ho, B.interiorBar_mono hku, le_rfl, ?_⟩⟩
  · have hb : l.Regular (B.bar ho.measurableSet) := by
      refine hl.regular_of_fit ht (w := 0) (Box.bar_le_profile _) ?_
      rw [hl.slot_bar_self ht]
      exact h.rational ..
    exact hb.congr hl ht (B.openBar_ae_eq _).symm
  · rw [qdeg, (hl.slot_laws ht B 0).of_ae_eq (B.openBar_ae_eq _), hl.slot_bar_self ht]
    refine (div_le_iff₀ ht.mult_pos).mpr ((h.price B 0 U).trans ?_)
    have upper : B.band.upper = Real.exp x * B.band.lower := by
      rw [← e, FBand.len, FBand.lower, ← Real.exp_add, sub_add_cancel]
      rfl
    rw [Box.quote, e, Box.moment, FBand.moment, upper]
    unfold c
    exact le_of_eq (by ring)

public theorem artinAPI_of [Arith.HaveGroupingKit] [HaveHorizonFrob] :
    ArtinAPI where
  separation := by
    intros; rename_i ht hl hp
    exact hp.separation ht hl
  phase {B} _ _ _ {F} _ h := by
    have valid : B.P.ValidOn Set.univ := h.uses ▸ h.tape.places
    exact {
      tape := h.tape
      motion := (B.artinColors F).valid valid
      label := h.label
      separation := h.priced.separation h.tape h.label
      subset := by rw [h.uses]; exact Set.subset_univ _
      localAt := h.localAt
      horizon := B.horizon_artin F
    }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
