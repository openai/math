module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Replace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted

/-!
# Inversion criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Station.Works

variable {S : Station R B D} {k : Gate b I} {d e : T} {x y : α → Wrd I}
variable {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (x i)}
variable (hf : S.Works k d f) (hg : S.Works k e g)
include hf hg

lemma eval_comp_eq_relax_id (h : 0 ≤ d + e)
    (left : ∀ i p l, (k.key i).Labels l → (g i).mat p l * (f i).mat p l = 1) :
    (S.eval (k.cuts D) d f).comp (S.eval (k.cuts D) e g) = (Sat.id _).relax h := by
  rw [← hf.has.eval_comp hg.has, ← hf.has.src.eval_id, ← hf.has.src.id.eval_relax h]
  exact (hf.comp hg).has.eval_eq (hf.comp hg).single hf.wf
    (hf.has.src.id.relax h) (by simp) (by simpa)

lemma invertedBy (h : 0 ≤ d + e)
    (left : ∀ i p l, (k.key i).Labels l → (g i).mat p l * (f i).mat p l = 1)
    (right : ∀ i p l, (k.key i).Labels l → (f i).mat p l * (g i).mat p l = 1) :
    (S.eval (k.cuts D) d f).InvertedBy (S.eval (k.cuts D) e g) :=
  ⟨h, hf.eval_comp_eq_relax_id hg h left, hg.eval_comp_eq_relax_id hf _ right⟩

end Station.Works
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
