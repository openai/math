module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Drift
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# Tangent bounds at compact windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    [RankQuotients.{0}] (χ : L.CompactPt) {U : B.R.N}

def soak (d : ℝ) (x y : L.unary.pred U) : ℝ :=
  gap ⊤ ((χ.read d).sp x ⊔ (χ.read d).sp y)

lemma soak_overlap (d) (x y : L.unary.pred U) :
    soak χ d x y = χ.eval.overlap (B.compact χ.label).canSpec d (B.R.ofN U)
      (L.D.sub.incl x) (L.D.sub.incl y) :=
  (χ.eval.overlap_eq ..).symm

variable [L.CompactLaws] [L.CompactReadLaws]

lemma soak_eq {d} (hd : 0 < d) (x y : L.unary.pred U) :
    soak χ d x y = d * L.unary.mass U - rk ((χ.read d).sp x ⊔ (χ.read d).sp y) := by
  rw [soak,gap,top_inf_eq,tint_read_size ((L.compactCalendar.tangent χ).good d) hd]

lemma soak_rev {d} (hd : 0 < d) (x y : L.unary.pred U) :
    rk (rev ((χ.read d).sp x ⊔ (χ.read d).sp y)) =
      soak χ d x y / (d * L.unary.mass U) := by
  rw [rk_rev, soak_eq χ hd,tint_read_size ((L.compactCalendar.tangent χ).good d) hd]

lemma soak_full {d} (hd : 0 < d) (x y : L.unary.pred U)
    (h : soak χ d x y = d * (L.unary.mass U - rk x)) :
    (χ.read d).sp y ≤ (χ.read d).sp x := by
  apply sup_eq_left.mp
  symm
  refine eq_of_le_of_rk_ge le_sup_left ?_
  rw [soak_eq χ hd] at h
  rw [((L.compactCalendar.tangent χ).good d).rk_sp,max_eq_left hd.le]
  linarith

open Filter Topology

lemma soak_div (x y : L.unary.pred U) :
    Tendsto (fun d => soak χ d x y / d) (𝓝[>] 0)
      (𝓝 (L.unary.mass U - rk (χ.residue x ⊔ χ.residue y))) := by
  have h := (L.compactCalendar.tangent χ).term_rk (.sup (.var x) (.var y)) (V := L.unary.pred) id
  simp only [PPTerm.eval,id_eq] at h
  refine (h.const_sub (L.unary.mass U)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [soak_eq χ hd, sub_div, mul_div_cancel_left₀ _ hd.ne']

lemma drift_compact [EvalRank] [ChamberGrade] [(B.compact χ.label).canSpec.Good] :
    Drift χ.read L.constants χ.residue := by
  refine ⟨L.compactCalendar.tangent χ, ?_⟩
  intro d hd V x y
  have h := soak_div χ x y
  simp_rw [soak_overlap] at h
  have w := χ.eval.overlap_le_of_deriv _ d _ _ _ h hd.le
  rw [← soak_overlap,soak_eq χ hd] at w
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
