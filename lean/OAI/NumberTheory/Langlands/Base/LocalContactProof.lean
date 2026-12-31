module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.LocalContact
import OAI.NumberTheory.Langlands.ThinEstimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IdealCheck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toll
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.SplitMean
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace

public section

namespace OAI.NumberTheory.Langlands.Base

open _root_.MeasureTheory ArithmeticIntersections Arith Profile TimeGroup Filter Set

variable {B : Base} {F : GField}

private theorem of_pre {m : PrimeMotion B.P F.G} (h : m.IsLevel)
    {L} {t : Tape B.P L} {l : t.Label F.G} {n}
    (full : t.Full) (p : l.PrePhase n) (e : ∀ᶠ q in cosparse, n.h q = m.h q) : l.Speaks m := by
  have g (a : PrimeMotion B.P F.G) (u : ∀ q, Measurable (a.h q)) q :
      (a.measure q).real univ ≤ 1 := by
    by_cases x : q ∈ a.retained
    · rw [a.measure_of_mem x, Measure.real, a.law_eq_map q (u q).aemeasurable,
        Measure.map_apply (u q) MeasurableSet.univ, preimage_univ]
      simp
    · simp [a.measure_of_notMem x]
  have he : ∀ᶠ q in cosparse, m.measure q = n.measure q := by
    filter_upwards [e,h.retained_mem,mem_cosparse.mpr p.motion.sparse] with q eq x y
    rw [m.measure_of_mem x,n.measure_of_mem y, PrimeMotion.law, PrimeMotion.law, eq]
  exact ⟨full,_,⟨p,HorizonLaw.congr_sparse h.horizon (g m h.measurable_h)
    (g n p.motion.measurable) (mem_cosparse.mp he) (fun _ => not_not.mp)⟩,e⟩

section
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

lemma finite_kernelMeasures (i) : (range (B.kernelMeasure F i)).Finite := by
  cases i with
  | none =>
    exact (finite_range (archLambda (G := F.G))).subset
      (by rintro _ ⟨e,rfl⟩; exact ⟨_,rfl⟩)
  | some p =>
    exact (finite_range (fun v : AbovePrime F p => v.val.primeLambda)).subset
      (by rintro _ ⟨e,rfl⟩; exact ⟨⟨_, B.p_sector p e F⟩,rfl⟩)

lemma GreenFormula.lasts {L} {t : Tape B.P L} {l : t.Label F.G} {w H A C}
    (g : B.GreenFormula F l w H A C) (i)
    (h : i = none → Disjoint (tsupport A) (tsupport C)) :
    ∃ s, 0 ≤ s ∧ ∀ e : (B.compact i).Eval, e.Done (l.slots.braid w H A C).range.quot s := by
  let := TraceKit.proved B.R
  obtain ⟨s,u⟩ := ((finite_kernelMeasures (B := B) (F := F) i).image
    (fun μ => ∫ z, roof (Profile.upper A C) z ∂μ)).bddAbove
  exact ⟨max 0 s,le_max_left _ _,fun e => le_trans (g.upper i e h).2
    (ENNReal.ofReal_le_ofReal (e.trace_mono _ ((u ⟨_,mem_range_self e,rfl⟩).trans (le_max_right ..))))⟩

end

open FundamentalCurve in
theorem LocalContact.collect (B : Base) [B.Valid] [HaveGroupingKit] [HaveTiltTrick]
    [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}]
    [ArtinLevelAPI] [ContactTheory] [MomentTheory] [GreenTheory] : B.LocalContact := by
  have k := ArtinLevelAPI.level B
  have c F := contactLaw (k F)
  have eq := B.momentLaw.intensity
  refine {
    B.momentLaw with
    contact := c
    green := B.greenLaw
    exists_tape := GreenTheory.exists_artin_tape B
    speaks F := of_pre (k F)
    lasts F _ _ _ _ _ _ _ p ok := ((B.greenLaw F p).braid ok).lasts
    average F _ _ _ _ _ _ _ p ok := by rw [← eq]; exact average_swap (c F) p ok
    contract F := by rw [← eq]; exact (c F).ideal.contract
    check F := ?_
    thin F := thin_estimate (c F) (eq F)
    path := ?_
  }
  · obtain ⟨_,_,full,phase⟩ := (k F).exists_witness
    have g : (B.artin F).Voice := ⟨_,_,_,full,phase⟩
    rw [← eq]
    intro b
    exact (c F).cone_check g.waveLaw.map_inv_eq
  · intro b hb d
    have u := measurable_archSet GField.qi.G
    have v := restrict_artinLambda_archSet (K := GField.qi)
    have hd : InCone (artinLambda GField.qi) d :=
      ⟨indicator_nonneg (fun z _ => hb.nonneg z), (integrable_indicator_iff u).mpr
        (by change Integrable b _; rw [v]; exact hb.integrable)⟩
    refine ⟨hd,?_⟩
    rw [← eq] at hd
    rw [B.momentLaw.qi hd (fun z hz => indicator_of_notMem (show z ∉ archSet _ from fun h => h hz) _),eq]
    unfold d
    rw [integral_indicator u, v]

end OAI.NumberTheory.Langlands.Base
