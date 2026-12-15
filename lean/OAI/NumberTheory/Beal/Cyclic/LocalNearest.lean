module

public import OAI.NumberTheory.Beal.Cyclic.LocalRoot

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Finset

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z x : PadicAlgCl p} {b : Bool}

theorem Root.rotate_pow (hw : s.Root w) : (w^2) ^ s.n = 1 := by
  cases s <;> simp [n, Root, e] at * <;> grind

private def geom (s : Shape) (z y : PadicAlgCl p) :=
  ∑ j ∈ range s.n, z ^ j * y ^ (s.n - 1 - j)

private theorem sum_geom (hw : s.Root w) (z x : PadicAlgCl p) :
    ∑ i ∈ range s.n, geom s z (x * (w^2)^i) = s.n * z ^ (s.n - 1) := by
  cases s <;> norm_num [geom, n, sum_range_succ, Root, e] at * <;> grind

theorem exact_target (hx : x ^ s.n = ε b) : JExact x 0 (0 - 1) := by
  have h : JExact (x ^ s.n) 0 (0 - 0) := by
    rw [hx, sub_self]
    exact exact_eps p b
  have h' := h.of_pow (s.val_n p)
  rw [zero_div, sub_zero] at h'
  exact h'.mono (by linarith [s.wild_le p])

theorem nearest (hw : s.Root w) (hx : x ^ s.n = ε b)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ i : ℕ, JBound (z - x * (w^2)^i) (m - s.wild p) (m - s.wild p - 1) := by
  have ht := (exact_eps p b).val.add_of_lt hz.val ((s.wild_nonneg p).trans_lt hm)
  rw [add_sub_cancel] at ht
  have hunit := ht.of_pow s.n_pos.ne'
  rw [zero_div] at hunit
  have hn : (range s.n).Nonempty := ⟨0, mem_range.mpr s.n_pos⟩
  obtain ⟨i, _, hi⟩ := (le_sup'_iff hn).mp
    (hn.norm_sum_le_sup'_norm (fun j ↦ geom s z (x * (w^2)^j)))
  rw [sum_geom hw] at hi
  have hx' : (x * (w^2)^i) ^ s.n = ε b := by
    rw [mul_pow, hx, pow_right_comm, hw.rotate_pow, one_pow, mul_one]
  rw [← hx'] at hz
  refine ⟨i, hz.peel (exact_target hx') (s.val_n p) (s.wild_le p) ?_ hm⟩
  have hv := (s.val_n p).mul (hunit.pow (s.n - 1))
  rw [mul_zero, add_zero] at hv
  apply hv.cancel_left
  rw [add_sub_cancel]
  apply hz.val.of_norm_le
  rw [norm_mul, ← geom_sum₂_mul, norm_mul (∑ _ ∈ _, _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

end OAI.NumberTheory.Beal.Cyclic.Shape
