module

public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.Corner

/-!
# Powers of an intertwining corner
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z B B' B'' : C}

namespace Stack

open Leg

theorem pack_power (f : Mor (X ⊗ₒ Z ⊗ₒ B) (X ⊗ₒ Z ⊗ₒ B)) (k : ℕ) :
    pack f ^ k = pack (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, pack, show (1 : Mor _ _) = aid _ from rfl]
    exact (by change aid _ = _ ≫ₐ aid _ ≫ₐ _; simp)
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    exact (pack_seq _ _).symm

omit [Tensor C] in
theorem nsmul_seq (n : ℕ) (a : Mor X Y) (b : Mor Y Z) :
    (n • a) ≫ₐ b = n • (a ≫ₐ b) := by
  induction n with
  | zero => simp
  | succ _ ih => rw [succ_nsmul, succ_nsmul, Mor.add_seq, ih]

omit [Tensor C] in
theorem pow_next (p : Mor B B) (n : ℕ) : (p ^ n) ≫ₐ p = p ^ (n+1) :=
  (pow_succ' _ _).symm

theorem power (p : Mor B B) (a : Leg B X Y)
    (h : X ◁ₐ p ≫ₐ a = a ≫ₐ Y ◁ₐ p) (k : ℕ) :
    (bip X Y ◁ₐ p + rise a)^(k+1) =
      bip X Y ◁ₐ (p^(k+1)) + rise ((k+1) • (X ◁ₐ (p^k) ≫ₐ a)) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, show (1 : Mor B B) = aid B from rfl,
      tMap_aid, Mor.aid_seq, one_smul]
  | succ k ih =>
    rw [pow_succ', ih]
    change (_+_) ≫ₐ (_+_) = _
    rw [Mor.add_seq, Mor.seq_add, Mor.seq_add, rise_kills, add_zero,
      ← rise_pre, ← rise_post, add_assoc, ← rise_add, nsmul_seq,
      Mor.seq_assoc, ← h, ← Mor.seq_assoc, ← wl_seq, ← wl_seq,
      pow_next, pow_next, add_comm (_ ≫ₐ _) (_ • _), ← succ_nsmul]

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic
