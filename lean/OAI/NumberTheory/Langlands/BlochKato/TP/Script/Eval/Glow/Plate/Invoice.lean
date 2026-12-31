module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.ScanBill
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Invoice criterion for focus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script
open scoped Ac

attribute [local instance] scriptScalar tensorScalar stageSea openSea

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}


open ED.Torsion
variable [TorsionData] [TorsionLaws] [HaveManyScalars] [HaveDiffuse]

namespace Glow.Plate
variable {g : Glow q χ w} {line : Sb g.master.space} (P : g.Plate line.obj)


omit [TorsionData] [TorsionLaws] [HaveDiffuse] in
lemma passes (h : P.Cork line.incl) (Z : Sb g.master.space) :
    (P.scan (origin g)).push (line.tensor Z) = (tLeft line.obj).sub Z := by
  rw [Sb.tensor_eq_push_left, ← Mor.seq_push, P.cork_scan h, Mor.aid_push]

def face (g : Glow q χ w) (v : Vect d) :=
  (g.next g.root (-v), g.next g.root v)

def Fuse (f : Profile T.K) (line A U Z : Sb g.master.space) (ε : ℝ) : Prop :=
  gap (A.tensor U ⊔ line.tensor Z) (g.seam f (origin g)) ≤ (rk Z + ε) * rk line

variable [Framed.FlatProductLaw] [Division.Laws] [PencilExtension.{0}]

def Wash (f : Profile T.K) (line Z : Sb g.master.space) (v : Vect d) (ε : ℝ) : Prop :=
  ∀ p : Option Bool → ED.Torsion.P → K0, (∀ i, p i ∈ unary 2) →
    rate (g.pair.mix (-v) v p Pattern.col (origin g) (face g v)) (line.tensor Z)
      (g.seam f (face g v)) ≤ (rk Z + ε) * rk line

structure Invoice (f : Profile T.K) (line A U Z : Sb g.master.space)
    (m : ℕ) (ε : ℝ) : Prop where
  melt : Fuse f line A U Z ε
  wipe (i) : Wash f line Z (Eval.step m i) ε

lemma focused {A U Z : Sb g.master.space} {m : ℕ} {ε : ℝ} {f : Profile T.K}
    (kill : P.Masks f) (pass : P.Cork line.incl) (i : Invoice f line A U Z m ε) :
    P.platen.Focused m A U Z ε := by
  have eq : rk ((tLeft line.obj).sub Z) + ε * rk line = (rk Z + ε) * rk line := by
    rw [← Sb.top_tensor, Sb.rk_tensor, Sb.rk_top, add_mul,mul_comm (rk Z)]
    rfl
  refine ⟨?_,fun j => ?_⟩
  · have h := i.melt
    have l := gap_anti_right (show _ ≤ (P.scan (origin g)).pull ⊥ from kill (origin g))
      (A.tensor U ⊔ line.tensor Z)
    rw [← Mor.gap_gc, Mor.push_sup, P.passes pass, P.scan_root] at l
    rw [gap_eq, sub_le_iff_le_add']
    have v := (l.trans h).trans eq.ge
    simp only [gap,inf_bot_eq,Sb.rk_bot,sub_zero] at v
    exact v
  · have step v := (sub_zero _).symm.trans (g.step g.root v)
    exact P.billed_scan kill (P.passes pass Z).ge _ (face g _) (step _) (step _)
      (fun _ hp => (i.wipe j _ hp).trans eq.ge)

end Glow.Plate
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
