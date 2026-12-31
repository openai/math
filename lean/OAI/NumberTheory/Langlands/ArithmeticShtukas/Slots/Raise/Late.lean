module

public import OAI.NumberTheory.Langlands.Wires.Offset
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Delay and kernel tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y Z : B.N}
local notation "R" => B.R.active.wr

local notation "Δ" => B.W.Delay
local notation "K" => B.W.coeff

variable {d : ℝ} {a b : B.W.Mat X Y}

lemma dNil : Δ (0 : B.W.Mat X Y) d := B.W.coeff_zero ..

lemma dL (h : Δ a d) (x : B.W.Mat Z X) : Δ (x ≫ₐ a) d := by
  unfold Wires.Delay at *
  rw [B.W.coeff_seq, h, Mor.seq_zero]

lemma dR (h : Δ a d) (x : B.W.Mat Y Z) : Δ (a ≫ₐ x) d := by
  unfold Wires.Delay at *
  rw [B.W.coeff_seq, h, Mor.zero_seq]

lemma dAdd (h : Δ a d) (k : Δ b d) : Δ (a + b) d := by
  unfold Wires.Delay at *
  rw [B.W.coeff_add, h, k, add_zero]

lemma dSub (h : Δ a d) (k : Δ b d) : Δ (a - b) d := by
  unfold Wires.Delay at *
  rw [B.W.coeff_sub, h, k, sub_self]

lemma dWr (h : Δ a d) (Z : B.N) : Δ (R a Z) d := by
  unfold Wires.Delay at *
  rw [B.R.coeff_wr, h, Active.wr_zero]

lemma delay_seq {x : B.W.Mat Z X} :
    Δ (x ≫ₐ a) d ↔ (K x d).range ≤ (K a d).ker := by
  rw [Wires.Delay, B.W.coeff_seq, Mor.range_le_ker_iff]

lemma ker_test {b : B.W.Mat X Z}
    (h : ∀ x : B.W.Mat X X, Δ (x ≫ₐ a) d → Δ (x ≫ₐ b) d) :
    (K a d).ker ≤ (K b d).ker := by
  obtain ⟨x,hx⟩ := B.W.column (K a d).ker
  rw [← hx, ← delay_seq]
  apply h
  rw [delay_seq, hx]

lemma ker_test_eq {b : B.W.Mat X Z}
    (h : ∀ x : B.W.Mat X X, Δ (x ≫ₐ a) d ↔ Δ (x ≫ₐ b) d) :
    (K a d).ker = (K b d).ker :=
  le_antisymm (ker_test (fun x => (h x).mp)) (ker_test (fun x => (h x).mpr))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
