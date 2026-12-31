module

public import OAI.NumberTheory.Langlands.ED.VH.RenewalVH
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.VHCombined
import OAI.NumberTheory.Langlands.ED.AnomalyProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

/-! # Renewal closure: VH -/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections

theorem VH.proof [Division] [Division.Laws] [PencilExtension.{0}] : VH := by
  let := Arith.DeviationAPI.proof
  let := anomalyAPI
  apply VH.of_chord
  intro R _ d e _ _ D s A B hs ha hb x u y v
  have h := (ha.family hs).isBox (hb.family hs)
  rw [chordTerm, ha.vh_dxy hs hb h, ha.vh_dxy_cross hs hb h,
    ← hb.conj_gram hs y v, Complex.neg_re, Complex.neg_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re]
  rw [neg_mul, mul_add, neg_add_rev]
  rfl

end OAI.NumberTheory.Langlands.ED
