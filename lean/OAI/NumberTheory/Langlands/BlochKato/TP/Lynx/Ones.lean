module

public import OAI.NumberTheory.Langlands.Tensor.Law
import OAI.NumberTheory.Langlands.Tensor.Format.Legs
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Pure tensor of ones
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Tensor

variable {X K α : Type} [Field K] [Finite α] {p : Price X K}

/-- Ones on a full format have nonpositive price (trivial tariff). -/
lemma price_ones_le (hp : p.WeakLaw .trivial) {A : Format X α} (hA : A.IsFull) :
    p.eval A (fun _ => 1) ≤ 0 := by
  cases isEmpty_or_nonempty α
  · exact le_of_eq_of_le (hp.bot_iff.mpr (Subsingleton.elim ..)) bot_le
  classical
  let f : A.support → X := Subtype.val
  have cov : ∀ x ∈ A.support, x ∈ Set.range f := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  let e := Equiv.ofBijective (A.code f)
    ⟨A.code_injective f cov, hA.surjective_code f Subtype.val_injective⟩
  let t : ∀ i, A.Key (f i) → K := fun _ _ => 1
  calc
    _ = p.eval (Format.legs f) (tpi t) :=
      p.eval_equiv e (A.code_fmt f cov) (by simp [t, tpi])
    _ = ∑ i, p.eval (Format.single (f i)) (t i) := hp.pi _ t
    _ ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      rw [hp.single, Tariff.vec_le_nonarch _ rfl]
      simp [t]

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
