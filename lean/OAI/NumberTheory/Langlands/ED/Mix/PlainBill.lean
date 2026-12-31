module

public import OAI.NumberTheory.Langlands.ED.Mix.Panel
public import OAI.NumberTheory.Langlands.ED.Mix.ThetaDegree
public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixLands

/-! # Circuit price, trivial event -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

theorem Circuit.Laws.trivial_worth {O S M T : R.Bundle} {D : Circuit O S M T}
    (h : D.Laws) (he : D.e = aid _) :
    R.rank D.cut.obj = brank O.inB ∧ M.d D.cut = (bdeg O.inB : EReal) := by
  constructor
  · rw [h.rank, he, Mor.range_aid, (O.fiber_top_iff_rk _).mp O.fiber_top]
    exact rk_obj O.inB
  · rw [h.cut_eq, O.d_push_sat M (h.km.seq h.fm), he, Mor.range_aid, O.fiber_top, O.d_top]
    rfl

variable [Division] {s : Scalar R}

section
variable {d e : Type} [Fintype d] [Fintype e]
  {A : Diagram d R.B} {B : Diagram e R.B} {J : Diagram (d ⊕ e) R.B}

@[instance_reducible] def lone (h : s.Product A B J) : Panel A B where
  J := J
  split := h.splitting
  p := aid _
  q _ := aid _
  E _ := aid _

variable (ha : s.Horizontal A) (hb : s.Horizontal B) (h : s.Product A B J)
include ha hb

theorem lone_laws : (lone h).Laws s := by
  refine ⟨ha.pencil, (ha.product hb h).pencil, Mor.aid_seq _, Mor.aid_seq _,
    fun _ => Mor.aid_seq _, ?_, ?_, ?_, Diagram.Natural.aid⟩
  all_goals simp [Panel.atSplit, lone, h.splitting.inv_hom trivial trivial]
  all_goals rfl

variable {L : Shape d e}
omit ha hb in
def Panel.rank (F : Panel A B) (T : Pattern L) :=
  R.rank (F.grid T).circuit.cut.obj

omit ha hb in
def Panel.fee (F : Panel A B) (T : Pattern L) :=
  Bundle.d _ (F.grid T).circuit.cut

theorem lone_worth [PencilExtension.{0}] (hs : s.Valid) (T : Pattern L) :
    (lone h).rank T = brank (A 0) * brank (B 0) ∧
    (lone h).fee T = (bdeg (J L.cost) : EReal) := by
  rw [← Scalar.Product.rank_zero h, ← (ha.product hb h).rank hs L.cost]
  exact ((lone_laws ha hb h).grid T hs.effective s.preservesTensor).circuit.trivial_worth rfl

end

variable [Division.Laws] [PencilExtension.{0}]

theorem lone_bill {A B : Diagram Unit R.B} {J : Diagram Two R.B}
    (hs : s.Valid) (ha : s.Horizontal A) (hb : s.Horizontal B)
    (h : s.Product A B J) {neg} (t : Test neg) :
    (lone h).rank t.pattern = brank (A 0) * brank (B 0) ∧
    (lone h).fee t.pattern = (bill s neg A B : EReal) := by
  obtain ⟨a,b⟩ := lone_worth ha hb h hs t.pattern
  refine ⟨a, b.trans <| congrArg _ ?_⟩
  change bdeg (J (theta 1 1 neg)) = _
  have r : rowC (1 : Unit → GaussRat) = 1 := by ext; simp [rowC]
  rw [theta_degree hs ha hb h, single_degree hs ha, single_degree hs hb, r, bill]
  cases neg <;> simp [multiplier] <;> ring

end OAI.NumberTheory.Langlands.ED.Mix
