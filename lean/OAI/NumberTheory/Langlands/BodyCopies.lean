module

public import OAI.NumberTheory.Langlands.Body

/-! Repeating a body on many independent copies. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

theorem log_card_fun (κ W : Type*) [Finite κ] [Finite W] [Nonempty W] :
    Real.log (Nat.card (κ → W)) = Nat.card κ * Real.log (Nat.card W) := by
  let := Fintype.ofFinite κ
  simp [log_card_pi, Nat.card_eq_fintype_card]

namespace Body

variable {W : Type*} [AddCommGroup W] (κ : Type*) (A B : Body W)

/-- Same body on independent copies. -/
def copies : Body (κ → W) := pi fun _ => A

@[simp] theorem mem_copies (x : κ → W) :
    x ∈ A.copies κ ↔ ∀ k, x k ∈ A := Iff.rfl

theorem copies_zero : (0 : Body W).copies κ = 0 := by
  ext x; rw [mem_copies, mem_zero, funext_iff]; simp

theorem copies_top : (⊤ : Body W).copies κ = ⊤ := by ext; simp

theorem copies_mono : Monotone (copies κ (W := W)) :=
  fun _ _ h _ hx k => h (hx k)

theorem copies_inf : (A ⊓ B).copies κ = A.copies κ ⊓ B.copies κ := by
  ext; simp [forall_and]

theorem copies_add : (A+B).copies κ = A.copies κ + B.copies κ :=
  (pi_add_pi (fun _ => A) (fun _ => B)).symm

theorem copies_meet : (A.meet B).copies κ = (A.copies κ).meet (B.copies κ) := by
  rw [meet, copies_inf, copies_add, copies_add]; rfl

variable [Finite W] [Finite κ]

theorem vol_copies : (A.copies κ).vol = Nat.card κ * A.vol := by
  let := Fintype.ofFinite κ
  simp [copies, vol_pi, Nat.card_eq_fintype_card]

theorem drift_copies : (A.copies κ).drift (B.copies κ) = Nat.card κ * A.drift B := by
  rw [drift, ← copies_add, vol_copies, vol_copies, ← mul_sub]; rfl

theorem err_copies : (A.copies κ).err = Nat.card κ * A.err :=
  A.drift_copies κ A

theorem gap_copies : (A.copies κ).gap (B.copies κ) = Nat.card κ * A.gap B := by
  rw [gap, drift_copies, drift_copies, ← mul_add]; rfl

end Body
end OAI.NumberTheory.Langlands
