module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.DualityImpl.Catalyst

/-! Spectrum duality: strict comparisons imply actual conversion
with a catalyst, or conversion of all powers with bounded diagonal loss. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

variable [Finite P] [np : Nonempty P] [Field K]
include np

/-- A strict comparison on the spectrum admits an exact catalyst. -/
theorem strict_catalyst (R : Ten P K → Ten P K → Prop)
    (hres : ∀ {x y}, x ≤ y → R x y)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hadd : ∀ {x y}, R x y → ∀ z, R (x + z) (y + z))
    (hmul : ∀ {x y}, R x y → ∀ z, R (x * z) (y * z))
    (x y : Ten P K) (hy : y.NZ)
    (h : ∀ F : TF P K, F.Normalized → (∀ a b, R a b → F a ≤ F b) → F x < F y) :
    ∃ c, Ten.NZ c ∧ R (x*c) (y*c) := by
  exact DualityImpl.strict_catalyst R hres htrans hadd hmul x y hy h

omit [Finite P] np in
private theorem catalyst_pow (R : Ten P K → Ten P K → Prop)
    (hres : ∀ {x y}, x ≤ y → R x y)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hmul : ∀ {x y}, R x y → ∀ z, R (x * z) (y * z))
    (x y c : Ten P K) (h : R (x*c) (y*c)) (n : ℕ) :
    R (x^n*c) (y^n*c) := by
  let sh (a b c : Ten P K) : Ten.Iso (a*b*c) (a*c*b) :=
    (Ten.Iso.mulAssoc ..).trans (((Ten.Iso.refl a).mul (.mulComm ..)).trans
      (Ten.Iso.mulAssoc ..).symm)
  let sh' (a b c : Ten P K) : Ten.Iso (a*b*c) (b*c*a) :=
    (Ten.Iso.mulAssoc ..).trans (.mulComm ..)
  induction n with
  | zero =>
    exact hres (Ten.mul_le ((Ten.Iso.powZero x).trans (Ten.Iso.powZero y).symm).le le_rfl)
  | succ n ih =>
    apply htrans (hres (Ten.mul_le (Ten.Iso.powSucc x n).le le_rfl))
    apply htrans (hres (sh ..).le)
    apply htrans (hmul ih x)
    apply htrans (hres (sh ..).ge)
    apply htrans (hres (sh' ..).le)
    apply htrans (hmul h _)
    apply htrans (hres (sh' ..).ge)
    exact hres (Ten.mul_le (Ten.Iso.powSucc y n).ge le_rfl)

omit [Finite P] np in
theorem Ten.IsStack.diagonal_le {s : Finset P} [Finite L] {v : Ten P K}
    (h : IsStack s (fun _ : L => 1) v)
    (M : Type) [Finite M] (e : Nat.card L ≤ Nat.card M) :
    v ≤ Ten.diag K s M := by
  obtain ⟨f⟩ := embedding_of_card_le e
  exact h.mono_of_injection (Ten.isStack_diag K h.ne M) f f.injective (fun _ => le_rfl)

/-- A strict comparison on the spectrum yields all powers
with bounded auxiliary diagonal. -/
theorem strict_comparison (R : Ten P K → Ten P K → Prop)
    (hres : ∀ {x y}, x ≤ y → R x y)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hadd : ∀ {x y}, R x y → ∀ z, R (x + z) (y + z))
    (hmul : ∀ {x y}, R x y → ∀ z, R (x * z) (y * z))
    (x y : Ten P K) (hy : y.NZ)
    (h : ∀ F : TF P K, F.Normalized → (∀ a b, R a b → F a ≤ F b) → F x < F y) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, R (x^n) (y^n * Ten.diag K (full P) (Fin B)) := by
  obtain ⟨c,hc,he⟩ := strict_catalyst R hres htrans hadd hmul x y hy h
  have : Nonempty c.I := ⟨(c.nz_iff.mp hc).choose⟩
  refine ⟨Nat.card c.I,Nat.card_pos,fun n => ?_⟩
  apply htrans (hres (Ten.Iso.mulOne (x^n)).ge)
  apply htrans (hres (Ten.mul_le le_rfl hc.one_le))
  apply htrans (catalyst_pow R hres htrans hmul x y c he n)
  exact hres (Ten.mul_le le_rfl ((c.le_diag (full_nonempty P) c.on_full).trans
    ((Ten.isStack_diag K (full_nonempty P) _).diagonal_le _ (by simp))))

/-- Non-strict comparison allows arbitrarily low overhead rate. -/
theorem power_comparison (R : Ten P K → Ten P K → Prop)
    (hres : ∀ {x y}, x ≤ y → R x y)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hadd : ∀ {x y}, R x y → ∀ z, R (x + z) (y + z))
    (hmul : ∀ {x y}, R x y → ∀ z, R (x * z) (y * z))
    (x y : Ten P K) (hy : y.NZ)
    (h : ∀ F : TF P K, F.Normalized → (∀ a b, R a b → F a ≤ F b) → F x ≤ F y) (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ R (x^(k*n))
      (y^(k*n) * Ten.diag K (full P) (Fin (2^n))) := by
  let D := Ten.diag K (full P) Bool
  obtain ⟨B,hB,he⟩ := strict_comparison R hres htrans hadd hmul
    (x^(k*2)) (y^(k*2)*D) ((hy.pow _).mul (Ten.diag_nz _ _)) (by
      intro F hF hm
      refine lt_of_le_of_lt (b := F (y^(k*2))) ?_ ?_
      · rw [F.pow,F.pow]
        exact nsmul_le_nsmul_right (h F hF hm) _
      · rw [F.mul,F.diag,hF.2,← F.coe_real (hy.pow _),← WithBot.coe_add,WithBot.coe_lt_coe]
        simpa [Nat.card_eq_fintype_card] using log_two_pos)
  refine ⟨2*B,by omega,?_⟩
  rw [← mul_assoc]
  apply htrans (hres (Ten.Iso.powMul ..).le)
  apply htrans (he B)
  apply htrans (hres (Ten.mul_le (Ten.Iso.mulPow ..).le le_rfl))
  apply htrans (hres (Ten.Iso.mulAssoc ..).le)
  refine hres (Ten.mul_le (Ten.Iso.powMul ..).ge ?_)
  have hs := full_nonempty P
  have e := ((Ten.isStack_diag K hs Bool).pow B).ofIso (fun _ => .piOne P K _)
  apply ((e.mul (Ten.isStack_diag K hs (Fin B))).ofIso (fun _ => .oneMul _)).diagonal_le
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card], two_mul, pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
