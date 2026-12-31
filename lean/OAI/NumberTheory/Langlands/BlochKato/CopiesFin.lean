module

public import OAI.NumberTheory.Langlands.BlochKato.Tone.Copies

/-!
# Repeats in coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

def repHalves (n : ℕ) : Fin (2^n) ⊕ Fin (2^n) ≃ Fin (2^(n+1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

/-- Flatten the repeated register. -/
def repFlatten (A : Lab finiteKit) :
    (n : ℕ) → Gate (rep n A) (.ofFinite (Fin (2^n) → A))
  | 0 => ⟨(Equiv.funUnique (Fin 1) A).symm, trivial⟩
  | n + 1 =>
    let e := (repFlatten A n).toEquiv
    ⟨(e.prodCongr e).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
        ((repHalves n).arrowCongr (.refl _))), trivial⟩

variable {A : Lab finiteKit}

lemma repFlatten_succ (n : ℕ) (x : rep (n+1) A) (i) :
    repFlatten A (n+1) x (repHalves n i) = i.elim (repFlatten A n x.1) (repFlatten A n x.2) := by
  rw [repFlatten]
  change ((repHalves n).symm (repHalves n i)).elim _ _ = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma Tone.copies_le (t : Tone A) (c : ℝ) (n : ℕ) (x y : rep n A) :
    (x ≠ y → copies n t x y ≤ c) ↔
    ∀ i, repFlatten A n x i ≠ repFlatten A n y i →
      t (repFlatten A n x i) (repFlatten A n y i) ≤ c := by
  induction n with
  | zero =>
    rw [repFlatten]
    exact ⟨fun h _ => h, fun h => h 0⟩
  | succ n ih =>
    by_cases h : x = y
    · simp [h]
    rw [imp_iff_right h, copies, product_le _ _ h, ih, ih,
      ← (repHalves n).forall_congr_right, Sum.forall]
    simp only [repFlatten_succ]
    rfl

end OAI.NumberTheory.Langlands.BlochKato
