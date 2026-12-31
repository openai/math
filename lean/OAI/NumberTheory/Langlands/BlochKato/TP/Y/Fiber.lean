module

public import OAI.NumberTheory.Langlands.BlochKato.TP.J
import OAI.NumberTheory.Langlands.BlochKato.TP.J.Coeff

/-!
# Family of branches on a marked wall

For denominator m dividing M, index branches in J M by J m.
For m=M we can use all branches; for m smaller the [m]-multiple of the
branch point may be prescribed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

structure Fiber (m M : ℕ) where
  point : J m → J M
  inj : Function.Injective point

namespace Fiber

def full (M : ℕ) : Fiber M M where
  point := id
  inj := Function.injective_id

open ED ED.Torsion

theorem exists_shift {m M : ℕ} [NeZero m] [NeZero M] (h : m ∣ M) (b : J M) :
    ∃ f : Fiber m M, ∀ j, m • f.point j = m • b := by
  have killed (j : J m) : m • J.into m j = 0 := by
    rw [← map_nsmul, J.killed, map_zero]
  have up (j : J m) : ∃ k : J M, J.into M k = J.into m j := by
    refine J.mem_range_into_of_killed ?_
    obtain ⟨z, rfl⟩ := h
    rw [mul_comm m z, mul_smul, killed, smul_zero]
  choose k hk using up
  refine ⟨⟨fun j => b + k j, ?_⟩, ?_⟩
  · intro i j eq
    exact J.into_injective m (by rw [← hk, ← hk, add_left_cancel eq])
  · intro j
    change m • (b + k j) = _
    rw [smul_add]
    apply J.into_injective
    rw [map_add, map_nsmul, map_nsmul, hk, killed, add_zero]

end Fiber
end OAI.NumberTheory.Langlands.BlochKato.TP.Y
