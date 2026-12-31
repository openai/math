module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Tensor products of paired collisions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith
open scoped Ac

section

variable {N C K : Ac} [Tensor N] [Abel C] [Tensor C] (f : TFun N C)
  [Abel K] [Tensor K] {X Y : N}

/-- Box sum in wire coordinates. -/
def box (a : Sb (f X)) (b : Sb (f Y)) : Sb (f (X ⊗ₒ Y)) :=
  (f.mul X Y).hom.push (a.boxPlus b)

variable [TensorRightExact C]

private theorem box_sup (a c : Sb (f X)) (b d : Sb (f Y)) :
    box f (a ⊔ c) (b ⊔ d) = box f a b ⊔ box f c d := by
  unfold box Sb.boxPlus
  rw [(tRight_rightExact _).sub_sup, (tLeft_rightExact _).sub_sup, sup_sup_sup_comm,
    Mor.push_sup]

omit [TensorRightExact C] in
private theorem sub_box [TensorRightExact K] (F : TFun C K) (h : F.toAF.RightExact)
    (a : Sb (f X)) (b : Sb (f Y)) :
    F.sub (box f a b) = box (f.seq F) (F.sub a) (F.sub b) := by
  unfold box Sb.boxPlus
  rw [h.sub_push, ← Sb.tensor_top, ← Sb.top_tensor, h.sub_sup, F.sub_tensor h,
    F.sub_tensor h, AF.sub_top, AF.sub_top, Sb.tensor_top, Sb.top_tensor,
    ← Mor.push_sup, ← Mor.seq_push]
  rfl


private theorem push_box {f g : TFun N C} (e : TI f g) (a : Sb (f X)) (b : Sb (f Y)) :
    (e.app _).hom.push (box f a b) =
      box g ((e.app X).hom.push a) ((e.app Y).hom.push b) := by
  unfold box Sb.boxPlus
  rw [← Mor.seq_push, e.mul, Mor.seq_push]
  congr 1
  rw [← Sb.tensor_top, ← Sb.top_tensor, Mor.push_sup, Sb.push_tensor, Sb.push_tensor,
    Mor.push_top, Mor.push_top, (e.app X).hom_epic.range, (e.app Y).hom_epic.range,
    Sb.tensor_top, Sb.top_tensor]

private theorem box_quot (a : Sb (f X)) (b : Sb (f Y)) :
    Nonempty (IsoA (box f a b).quot (a.quot ⊗ₒ b.quot)) := by
  refine ⟨((f.mul X Y).hom_epic.seq (box f a b).proj_epic).iso
    (a.proj_epic.tensor b.proj_epic) ?_⟩
  rw [Mor.ker_seq, Sb.ker_proj, box, (f.mul X Y).hom_monic.pull_push, Sb.boxPlus_eq_ker]

end

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}
  [Abel M] {c : Corner R m}

/-- Tensor product of pairs, describing collisions with all these relations. -/
@[instance_reducible]
def Pair.tensor (p p' : Pair c) : Pair c where
  w := p.w ⊗ₒ p'.w
  a := box c.coh p.a p'.a
  b := box m p.b p'.b

namespace Meeting

variable {j : Map R S} (D : Meeting c j)

theorem exact_read (h : D.low.Exact) : D.read.Exact :=
  h.seq S.exact_nObj

private theorem rel_tensor (h : D.low.Exact) (p p' : Pair c) :
    D.rel (p.tensor p') = box (c.coh.seq j.cT) (D.rel p) (D.rel p') := by
  simp only [rel, Pair.tensor, sub]
  rw [box_sup]
  congr 1
  · exact sub_box c.coh j.cT j.exactC.rightExact ..
  · rw [sub_box m D.read (D.exact_read h).rightExact, push_box]

theorem Q_tensor (h : D.low.Exact) (p p' : Pair c) :
    Nonempty (IsoA (D.Q (p.tensor p')) (D.Q p ⊗ₒ D.Q p')) := by
  rw [Q, D.rel_tensor h]
  exact box_quot ..

end Meeting

/-- Pair with no relations. -/
@[instance_reducible]
def Pair.free (c : Corner R m) (w : N) : Pair c := ⟨w,⊥,⊥⟩

namespace Meeting

variable {j : Map R S} (D : Meeting c j)

theorem Q_free (w : N) : Nonempty (IsoA (D.Q (.free c w)) (D.read (m w))) := by
  have h : D.rel (.free c w) = ⊥ := by simp [rel, Pair.free, sub]
  rw [Q, h]
  refine ⟨IsoA.trans ?_ (D.iso.app w).symm⟩
  exact ((Sb.proj_epic ⊥).iso (Mor.IsIso.aid _).epic (by simp))

/-- Turn into an atom if the low cut can be specified by an arrow. -/
theorem Q_atom (hex : D.low.Exact) (p : Pair c) (f : Mor (m p.w) (m p.w)) (hf : f.range = p.b) :
    ∃ a, D.Z a = D.Q p := by
  refine ⟨⟨_,p.w,p.w,p.a.incl,f⟩, ?_⟩
  simp only [Z, Q, rel, arrow, sub, bip.range_desc]
  rw [← hf, (D.exact_read hex).sub_range, (D.iso.app _).inv_epic.range_seq, Mor.range_seq]
  rfl

end Meeting
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
