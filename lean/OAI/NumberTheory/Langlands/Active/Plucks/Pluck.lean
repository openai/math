module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.Active.Rote
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Changing the wire category in a trial
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Active

open Law
open scoped Ac

variable {A K C N : Ac.{0}} [Tensor A] [Tensor K] [Abel C] [Measured C]
  {F : AF K C} {k : TFun A K} {a : Active (k.toAF.seq F)} {b : Active F}
  [Tensor N]

def Plucks (b : Active F) (k : TFun A K) (a : Active (k.toAF.seq F)) : Prop :=
  ∀ {x y : A} (f : Mor (F (k x)) (F (k y))) z,
    b.wr f (k z) ≫ₐ F.map (k.mul y z).hom = F.map (k.mul x z).hom ≫ₐ a.wr f z

variable (h : b.Plucks k a)
include h

omit [Abel C] [Measured C] in
lemma Plucks.trial (r : TFun N A) {x y : A} {n}
    (g : Fin n → Mor (F (k x)) (F (k y))) (q : Fmt N (Fin n)) :
    b.trial (r.seq k) g q ≫ₐ F.map (k.mul y (r q.tgt)).hom =
      F.map (k.mul x (r q.src)).hom ≫ₐ a.trial r (x := x) (y := y) g q := by
  unfold Active.trial
  change Mor.postHom _ _ = Mor.preHom _ _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (b.wr _ (k _) ≫ₐ _) ≫ₐ _ = _ ≫ₐ a.wr _ _ ≫ₐ F.map (k.map _)
  rw [← raₐ% h, Mor.seq_assoc, ← F.map_seq, ← F.map_seq, ← k.mul_nat, AF.map_aid]
  rfl

lemma Plucks.rk (r : TFun N A) {x y : A} {n}
    (g : Fin n → Mor (F (k x)) (F (k y))) (q : Fmt N (Fin n)) :
    (len C).rk (b.trial (r.seq k) g q) =
      (len C).rk (a.trial r (x := x) (y := y) g q) := by
  rw [← (len C).rk_seq_monic _ (F.iso (k.mul y (r q.tgt))).hom_monic]
  erw [h.trial, (len C).rk_epic_seq (F.iso (k.mul x (r q.src))).hom_epic]

variable {r : TFun N A} [Abel N] [Measured N]

lemma Plucks.restrictRote (l : b.Rote (r.seq k)) : a.Rote r := by
  intro x n g
  simpa only [h.rk] using! (l (x := k x) n g)

lemma Plucks.extendRote (s : Function.Surjective k.toAF.obj) (l : a.Rote r) :
    b.Rote (r.seq k) := by
  intro x
  obtain ⟨x,rfl⟩ := s x
  intro n g
  simp only [h.rk]
  exact l n g

end OAI.NumberTheory.Langlands.Active
