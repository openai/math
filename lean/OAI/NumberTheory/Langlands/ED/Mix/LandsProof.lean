module

public import OAI.NumberTheory.Langlands.ED.Mix.PlainBill
public import OAI.NumberTheory.Langlands.ED.Mix.PipeRecover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftOps

/-!
# Plain test soundness, proof of Lands API
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable [Division] [Division.Laws] [PencilExtension.{0}] [RelAPI]
  {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {s : Scalar S}

omit [Division] [Division.Laws] [PencilExtension.{0}] in
private theorem lifts_id {X A} (a : Bridge p X A) :
    a.Lifts a (fun _ => (aid _).asRel) (aid _) := by
  have h := a.arrives_aid.lifts
  change a.Lifts a (fun i => ((X i).map _ (aid _)).asRel) (aid _) at h
  simpa only [Bundle.map_aid] using h

omit [Division.Laws] in
theorem plain_sound (hs : s.Valid)
    {d e : Type} [Fintype d] [Fintype e] {L : Shape d e}
    {X : ∀ i, RelDiagram d (R i)} {Y : ∀ i, RelDiagram e (R i)}
    {A : Diagram d S.B} {B : Diagram e S.B} {J : Diagram (d ⊕ e) S.B}
    (ha : s.Horizontal A) (hb : s.Horizontal B)
    (hX : Lands p X A) (hY : Lands p Y B)
    (hj : s.Product A B J) (T : Pattern L)
    {r v : ℝ} (price : (lone hj).rank T = r ∧ (lone hj).fee T = v) :
    Patch.Sound U (fun i => (Pipe.plain L (X i) (Y i)).patch T) r v := by
  have h := lone_laws ha hb hj
  have k := (h.grid T hs.effective s.preservesTensor).circuit
  obtain ⟨x⟩ := hX
  obtain ⟨y⟩ := hY
  rw [← price.1, ← EReal.coe_eq_coe_iff.mp (k.degree.symm.trans price.2), Panel.rank, k.rank]
  apply h.sound hs.effective s.preservesTensor T
    (fun i => Pipe.plain L (X i) (Y i)) x y
  · exact lifts_id _
  · dsimp only [lone]
    rw [sub_self, AF.map_zero]
    exact Bridge.lifts_zero _ _

theorem Test.sound {neg} (t : Test neg) (hs : s.Valid)
    {X Y : ∀ i, RelDiagram Unit (R i)} {A B : Diagram Unit S.B}
    (hX : Lands p X A) (hY : Lands p Y B)
    (ha : s.Horizontal A) (hb : s.Horizontal B) :
    Patch.Sound U (fun i => (Pipe.plain (unary neg) (X i) (Y i)).patch t.pattern)
      (brank (A 0) * brank (B 0)) (bill s neg A B) :=
  plain_sound hs ha hb hX hY _ t.pattern
    (lone_bill hs ha hb (ha.product_cross hs hb) t)

theorem LandsAPI.of_rel : LandsAPI where
  test := by
    intro neg t I U R S p s hs X Y A B hx hy ha hb
    have h := t.sound hs hx hy ha hb
    simp only [Pipe.patch, Test.cut_plain] at h
    exact ⟨h.rank, h.degree⟩

end OAI.NumberTheory.Langlands.ED.Mix
