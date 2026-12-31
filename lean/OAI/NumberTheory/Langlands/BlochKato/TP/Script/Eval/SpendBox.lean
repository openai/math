module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.DuoSquare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.SpendPencil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Remove
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Spend in a product through an elliptic box
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open CategoryTheory.Langlands

open ED ED.Torsion ArithmeticIntersections
open scoped Ac
variable [Division] [TorsionData] [TorsionLaws]
  {R : Arith} {s : Scalar R}
  {d e : Type} [Fintype d] [Fintype e]

omit [Division] [TorsionData] [TorsionLaws] in
lemma gen_tensor {A B A' B' : R.B} (f : Mor A A') (g : Mor B B') :
    R.gen.map (f ⊗ₐ g) = R.gen.map f ⊗ₐ R.gen.map g :=
  Arith.Bundle.map_tensor A B A' B' (R.obj.map f) (R.obj.map g)

variable {I J : Type} {u : I → Width d} {v : J → Width e} {X : I → R.B} {Y : J → R.B}
  {a : Ray u X} {b : Ray v Y} {c : PairRay u v X Y}

omit [TorsionLaws] in
lemma Paired.gen (hp : Paired a b c) :
    Paired (a.post R.gen) (b.post R.gen) (c.post R.gen) := by
  intro p q f g hf hg
  rw [Ray.post_go, hp p q hf hg, gen_tensor]
  rfl

variable {A : Diagram d R.B} {B : Diagram e R.B} {H : Diagram (d ⊕ e) R.B}
  [Division.Laws] [PencilExtension.{0}] [R.Coherent]

lemma spendBox (ht : s.target.Effective) (hc : Paired a b c)
    {p q : I × J} {r : Vect d} {t : Vect e}
    (hw : blocks u v q - blocks u v p = (quad r).sum (quad t))
    (hp : (arre (X p.1 ⊗ₒ Y p.2)).Neutral)
    (hq : (arre (X q.1 ⊗ₒ Y q.2)).Neutral)
    (ha : IsPencil s.target Set.univ A) (hb : IsPencil s.target Set.univ B)
    (hk : IsBox s.target (tensorBi _) Set.univ Set.univ A B H)
    {F G} (hf : Reads a A F) (hg : Reads b B G)
    (ef : (R.gen.map (F p.1)).Epic) (eg : (R.gen.map (G p.2)).Epic)
    {Z} (hz : (arre (X q.1 ⊗ₒ Y q.2)).Clear Z)
    (zero : Z ≤ (R.gen.map (F q.1) ⊗ₐ R.gen.map (G q.2)).ker)
    {K : Type} [Finite K] {m : K → P → K0}
    (hm : ∀ i, m i ∈ unary 2) (hs : ∀ i, Pattern.col i ∈ Set.range m)
    {x : ℝ} (hx : x ≤ 0) :
    let C := H (blocks u v p + twice (plusV r t))
    (-x) * (rate ((c.post R.gen).mix r t m m p q) ⊤ Z + Nat.card K * rk Z) ≤
      bdeg C - x * brank C + Nat.card K *
        ((arre (X q.1)).tensor (arre (Y q.2))).kerCost
          (R.obj.map (F q.1) ⊗ₐ R.obj.map (G q.2)) x := by
  have ph := hk.pencil
  rw [joint_univ] at ph
  refine spendPencil ht hp hq ph r t hw hm hs
    (c.mix r t m m p q)
    (F p.1 ⊗ₐ G p.2 ≫ₐ hk.splitting.inv _ _) ?_
    (F q.1 ⊗ₐ G q.2) (hk.splitting.hom _ _) ?_ hz ?_ hx
  · erw [AF.map_seq, gen_tensor]
    exact (ef.tensor eg).seq (R.gen.map_isIso
      (hk.splitting.iso trivial trivial).inv_isIso).epic
  · intro i j
    erw [Mor.seq_assoc]
    apply hc.square ha hb hk hf hg
    rw [hw]
    exact mixFn_mem _ _ (hm i) (hm j)
  · rwa [gen_tensor]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
