module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Room
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail

/-!
# Portable: bundles copied through a passage

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open Probability.Langlands


open Filter
open scoped Ac

variable {R S : Arith} {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S}
  {A : R.Bundle} {B : S.Bundle} [Coherent R]

theorem has_copy (p : Passage U (fun _ => R) S) (A : R.Bundle) :
    ∃ B, Nonempty (Bridge p (fun _ => A) B) :=
  ⟨_, ⟨p.bridge (UI.const U A)⟩⟩

theorem law_copy [Coherent S] (b : Bridge p (fun _ => A) B) : B.slope = A.slope :=
  measure_ext_of_callPayoff B.degree.hn_l1 A.degree.hn_l1 fun t => by
    rw [← Degree.profit_eq_callPayoff, ← Degree.profit_eq_callPayoff]
    exact tendsto_nhds_unique (b.tendsto_profit tendsto_const_nhds) tendsto_const_nhds

omit [Coherent R] in
theorem neutral_copy (b : Bridge p (fun _ => A) B) (h : A.Neutral) :
    B.Neutral ∧ B.rank = A.rank :=
  ⟨b.neutral (Eventually.of_forall fun _ => h), tendsto_nhds_unique b.tendsto_rank tendsto_const_nhds⟩

theorem Sizes.copy (h : Sizes R) (p : Passage U (fun _ => R) S) : Sizes S := by
  rintro t ht
  obtain ⟨A,a,rfl⟩ := h t ht
  obtain ⟨B,⟨b⟩⟩ := has_copy p A
  exact ⟨B,neutral_copy b a⟩

omit [Coherent R] in
theorem Accessible.copy [IsDense R] [Trimmed R] [DiagonalAPI] (h : Accessible A)
    (b : Bridge p (fun _ => A) B) : Accessible B := by
  obtain ⟨M,N,m,h1,n,X,i,q,hi,hq⟩ := h
  obtain ⟨k,⟨d⟩⟩ := DiagonalAPI.diag p
  obtain ⟨m',r⟩ := neutral_copy (d.bridge M) m
  let e := Bundle.mapIso _ _ ((d.bridge (A.tensor M)).comp (b.tensor (d.bridge M)))
  exact ⟨_, _, m', r.trans h1, (neutral_copy (d.bridge N) n).1, k.g X, k.g.map i,
    k.g.map q ≫ₐ e.hom, k.exactG.map_monic hi, (k.exactG.map_epic hq).seq e.hom_epic⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
