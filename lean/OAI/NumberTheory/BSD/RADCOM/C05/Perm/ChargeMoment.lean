module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs

/-!
# Second moments of permutation sign charges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PermCharge
open scoped BigOperators

variable {I : Type*} {n : ℕ} (π : Equiv.Perm I)

def atom (x : Fin n × I) (z : Fin n → Signs I) : ℝ :=
  signVal ((z x.1).1 x.2) * signVal ((z x.1).2 (π x.2))

theorem atom_add (x : Fin n × I) (z z' : Fin n → Signs I) :
    atom π x (z + z') = atom π x z * atom π x z' := by
  simp only [atom, Pi.add_apply, Prod.fst_add, Prod.snd_add, signVal_add]
  ring

theorem atom_sq (x : Fin n × I) (z : Fin n → Signs I) : atom π x z ^ 2 = 1 := by
  simp [atom, mul_pow]

variable [Fintype I]

/-- Pooled charge restricted to some positions, retaining original normalization. -/
def partialPooled (s : Finset I) (z : Fin n → Signs I) : ℝ :=
  (∑ x ∈ Finset.univ ×ˢ s, atom π x z) / Real.sqrt (Fintype.card I)

theorem partialPooled_univ (z : Fin n → Signs I) :
    partialPooled π Finset.univ z = pooled π z := by
  rw [partialPooled, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul]
  rfl

variable [DecidableEq I]

theorem expect_atom_mul (x y : Fin n × I) :
    𝔼 z, atom π x z * atom π y z = if x = y then 1 else 0 := by
  by_cases h : x = y
  · rw [ite_eq_left h, h]
    simp_rw [← sq, atom_sq]
    rw [Finset.expect_const Finset.univ_nonempty]
  rw [ite_eq_right h]
  let e : Fin n → Signs I := fun t => (fun i => if (t, i) = y then 1 else 0, 0)
  have hx : atom π x e = 1 := by simp [atom, e, h]
  have hy : atom π y e = -1 := by simp [atom, e]
  apply neg_eq_self.mp
  rw [← Finset.expect_neg_distrib]
  refine Fintype.expect_equiv (Equiv.addRight e) _ _ fun z => ?_
  change _ = atom π x (z + e) * atom π y (z + e)
  rw [atom_add, atom_add, hx, hy]; ring

theorem expect_atom_sum_sq (s : Finset (Fin n × I)) :
    𝔼 z, (∑ x ∈ s, atom π x z) ^ 2 = (s.card : ℝ) := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.expect_sum_comm, expect_atom_mul]
  simp

theorem expect_partialPooled_sq (s : Finset I) :
    𝔼 z : Fin n → Signs I, partialPooled π s z ^ 2 =
      (n : ℝ) * s.card / Fintype.card I := by
  simp_rw [partialPooled, div_pow]
  rw [← Finset.expect_div, expect_atom_sum_sq, Real.sq_sqrt (by positivity)]
  simp

theorem expect_pooled_sq [Nonempty I] :
    𝔼 z : Fin n → Signs I, pooled π z ^ 2 = (n : ℝ) := by
  have h : 0 < Fintype.card I := Fintype.card_pos
  simp_rw [← partialPooled_univ]
  rw [expect_partialPooled_sq, Finset.card_univ,
    mul_div_cancel_right₀ _ (by positivity)]

theorem expect_single_sq [Nonempty I] :
    𝔼 z, single π z ^ 2 = (1 : ℝ) := by
  calc
    _ = 𝔼 z : Fin 1 → Signs I, pooled π z ^ 2 := by
      symm
      refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) _) _ _ fun z => ?_
      simp [pooled]
    _ = 1 := by rw [expect_pooled_sq, Nat.cast_one]

theorem expect_pooled_sq_le :
    𝔼 z : Fin n → Signs I, pooled π z ^ 2 ≤ (n : ℝ) := by
  cases isEmpty_or_nonempty I
  · simp_rw [← partialPooled_univ]
    rw [expect_partialPooled_sq]
    simp
  · exact (expect_pooled_sq π).le

end OAI.NumberTheory.BSD.RADCOM.PermCharge
