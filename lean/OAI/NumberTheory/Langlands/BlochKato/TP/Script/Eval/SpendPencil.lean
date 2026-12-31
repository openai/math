module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.SpendRate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Canonical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GenShort
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Evaluated matrix factors through positive twist
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticIntersections
open scoped Ac
variable [Division] [TorsionData] [TorsionLaws]
  {R : Arith} {s : Scalar R}
  {d e : Type} [Fintype d] [Fintype e]

variable [PencilExtension.{0}] {I : Type}

lemma eval_full (ht : s.target.Effective)
    {H : Diagram d R.B} (hp : IsPencil s.target Set.univ H)
    (W) (v : Vect d) (p : I → P → K0)
    (hs : ∀ i, Pattern.col i ∈ Set.range p)
    {X} (ev : Mor X (H W)) (he : (R.gen.map ev).Epic)
    (S : Sb (R.gen (H (W + twice v))))
    (h : ∀ i, (R.gen.map (ev ≫ₐ H.map (emit _ _ (pull v (p i))))).range ≤ S) :
    S = ⊤ := by
  have u (i) : (R.gen.map (H.map (emit W _ (rowPair v i)))).range ≤ S := by
    obtain ⟨j,hj⟩ := hs i
    rw [rowPair, ← hj, ← he.range_seq, ← AF.map_seq]
    exact h j
  have e := hp.sq_epic ht Upper.univ (gen_short s) (W := W) (x := v) trivial
  apply top_unique
  rw [← e.range, bip.range_desc, Mor.range_neg, ← emit_rowPair_false, ← emit_rowPair_true]
  exact sup_le (u true) (u false)

lemma spendPencil [R.Coherent] [Finite I] (ht : s.target.Effective)
    {A B U : R.B} (ha : (arre A).Neutral) (hb : (arre B).Neutral)
    {H : Diagram (d ⊕ e) R.B} (hp : IsPencil s.target Set.univ H)
    (v : Vect d) (w : Vect e)
    {W V} (hw : V - W = (quad v).sum (quad w))
    {p : I → P → K0} (hu : ∀ i, p i ∈ unary 2) (hs : ∀ i, Pattern.col i ∈ Set.range p)
    (m : I → I → Mor A B)
    (ev : Mor A (H W)) (he : (R.gen.map ev).Epic)
    (f : Mor B U) (out : Mor (H V) U)
    (h : ∀ i j, m j i ≫ₐ f =
      ev ≫ₐ H.map (emit _ _ (mixFn v w (p i) (p j))) ≫ₐ out)
    {Z} (hz : (arre B).Clear Z)
    (zero : Z ≤ (R.gen.map f).ker)
    {x : ℝ} (hx : x ≤ 0) :
    let C := H (W + twice (plusV v w))
    (-x) * (rate (fun j i => R.gen.map (m j i)) ⊤ Z + Nat.card I * rk Z) ≤
      bdeg C - x * brank C + Nat.card I * (arre B).kerCost (R.obj.map f) x := by
  let M := W + twice (plusV v w)
  let r i := ev ≫ₐ H.map (emit _ M (pull (plusV v w) (p i)))
  let q i := H.map (emit M _ (pull (minusV v w) (p i))) ≫ₐ out
  refine spendRate (C := arre (H M)) (U := arre U) hx ha hb
    (fun j i => R.obj.map (m j i)) (fun i => R.obj.map (r i))
    (fun i => R.obj.map (q i)) (R.obj.map f) ?_
    (eval_full ht hp W (plusV v w) p hs ev he) hz zero
  intro i j
  have hw' : V - M = twice (minusV v w) := by
    unfold M; rw [← sub_sub, hw, ← mix_sq, add_sub_cancel_left]
  have hl : pull (plusV v w) (p i) ∈ gamma (M - W) := by
    unfold M; rw [add_sub_cancel_left]; exact gamma_of_unary (hu i) _
  have hr : pull (minusV v w) (p j) ∈ gamma (V - M) := by
    rw [hw']; exact gamma_of_unary (hu j) _
  change m j i ≫ₐ f = r i ≫ₐ q j
  rw [h, mixFn, emit_mul hl hr, hp.comp trivial trivial trivial, Mor.seq_assoc]
  unfold r q
  rw [Mor.seq_assoc]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
