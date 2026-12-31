module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Desk.Tag
public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Separate
public import OAI.NumberTheory.Langlands.Mor.SatMono

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-! # Wire density input -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open ArithmeticIntersections Arith Tower Vertical Desk
open scoped Ac
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    (S : Scene y L .bare)

abbrev wire := S.F.toAF.seq S.R.obj

def Cover : Prop :=
  ∀ M : S.R.C, ∃ (X : B.R.N) (V : S.R.Bundle) (i : Mor V.obj (W S X)) (p : Mor V.obj M), i.SatMono ∧ p.Epic

structure Lamp : Prop where
  cover : Cover S
  horizon : Detect S.seat.wire.toAF S.R.C
  vertical : Detect (wire S) S.R.C

variable {S}

private theorem tag_span {X} (V U : S.R.Bundle) (i : Mor V.obj (W S X))
    (f : Mor (W S X) U.obj) (h : (i ≫ₐ f).SatMono) :
    ∃ x, Tag S i.range x := by
  let P := S.bundle X
  refine ⟨_, _, V.rational_range P i, rfl,
    (Bundle.eq_sat_of_d_le (V.fiber_range P i) ?_).symm⟩
  apply le_trans ((P.integral_map U f).d_le_d_push_of_inf _ ?_)
  · rw [← Mor.range_seq, ← Bundle.map_seq,V.d_range U h,S.R.deg_range_of_monic h.monic.of_seq]
    exact le_rfl
  · rw [inf_comm, ← Mor.push_pull, ← Mor.ker_seq, ← Bundle.map_seq,
      ((V.monic_map_iff U _).mpr h.monic).ker, Mor.push_bot]

theorem tag_mono {X} (V : S.R.Bundle) (i : Mor V.obj (W S X)) (h : i.SatMono) :
    ∃ x, Tag S i.range x :=
  tag_span V (S.bundle X) i (aid _) (by rwa [Mor.seq_aid])

/-- Even non-saturated subobjects are reached just by pushing a saturation. -/
theorem Cover.tag (h : Cover S) {Y} (q : Sb (W S Y)) :
    ∃ (X : B.R.N) (f : Mor X Y) (p : _) (x : _), Tag S p x ∧ (S.cf f).push p = q := by
  obtain ⟨X,V,i,e,m,ep⟩ := h q.obj
  let j := bip.lift i (e ≫ₐ q.incl) ≫ₐ ((wire S).bipIso X Y).inv
  have k : (j ≫ₐ (wire S).map bip.fst).SatMono := by
    rw [Mor.seq_assoc, AF.bipIso_inv_fst,bip.lift_fst]
    exact m
  obtain ⟨x,t⟩ := tag_span V (S.bundle X) j _ k
  refine ⟨_, bip.snd, _, _, t, ?_⟩
  change ((wire S).map _).push _ = _
  rw [← Mor.range_seq, Mor.seq_assoc, AF.bipIso_inv_snd, bip.lift_snd,
    ep.range_seq, Sb.range_incl]

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
