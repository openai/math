module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Index

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Existence of EC extensions, at prescribed cardinal size bound. -/
class ExistsECAPI : Prop where
  exists_EC (R : Arith) [Full R] [Trimmed R] (Λ : Cardinal) (h : LargeCard Λ) (size : R.SizeLE Λ) :
    ∃ S : Arith, EC S Λ ∧ ∃ m : Map R S, m.Strong

/-- Small subsystem lemma. We include a lifting property on tokens for convenience. -/
class HullAPI : Prop where
  hull (R : Arith) [Full R] [Trimmed R] (κ : Cardinal) (h : 𝔠 ≤ κ) (pow : κ ^ ℵ₀ = κ)
      (X : Set R.Token) (hx : #X ≤ κ) :
    ∃ S : Arith, Full S ∧ Trimmed S ∧ S.SizeLE κ ∧ ∃ m : Map S R,
      m.Strong ∧ Injective m.token ∧ X ⊆ range m.token ∧
      (∀ {T} (f : Map T R), f.Strong → range f.token ⊆ range m.token →
        ∃ g : Map T S, g.Strong ∧ ∀ t, m.token (g.token t) = f.token t)

variable {κ : Cardinal.{0}}

theorem LargeCard.continuum_lt (h : LargeCard κ) : 𝔠 < κ :=
  h.cof_gt.trans_le (by simpa using κ.ord.cof_le_card)

open Saturation in
theorem LargeCard.power_aleph0 (h : LargeCard κ) : κ ^ ℵ₀ = κ := by
  rw [show κ ^ ℵ₀ = #(ℕ → Idx κ) by rw [← power_def, mk_nat, mk_idx]]
  refine le_antisymm ?_ ?_
  · have kinf := (aleph0_lt_continuum.trans h.continuum_lt).le
    let f : ((i : Idx κ) × (ℕ → Iio i)) → ℕ → Idx κ := fun p j => p.2 j
    have surj : Surjective f := by
      intro g
      obtain ⟨i, hi⟩ := idx_bound (by rw [mk_nat]; exact aleph0_lt_continuum.trans h.cof_gt) g
      exact ⟨⟨i, fun j => ⟨_, hi j⟩⟩, rfl⟩
    refine (mk_le_of_surjective surj).trans ?_
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) ?_).trans ?_
    · intro i
      rw [← power_def, mk_nat]
      refine (power_le_power_right (cantor _).le).trans ?_
      rw [← power_mul]
      exact (h.strongLimit.isStrongPrelimit (mul_lt_of_lt kinf
        (by simpa [Idx] using mk_Iio_lt i) (aleph0_lt_continuum.trans h.continuum_lt))).le
    · rw [sum_const, lift_id, lift_id, mk_idx, mul_eq_self kinf]
  · exact (mk_idx κ).ge.trans (mk_le_of_injective (f := fun i _ => i)
      (fun _ _ h => congrFun h 0))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
