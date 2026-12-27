module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S.Level

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S

open Filter
variable {p : Nat.Primes} {J : Band} {n : ℕ}

theorem level_indY (h : Ready p J n)
    {P : S p J → Prop} (closed : IsClosed {x | P x})
    (monY : ∀ i, P (mon p J n i * (1 + X p J n)))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : ℚ_[p]) x, P x → P (c • x)) :
    ∀ x ∈ level p J n, P x := by
  intro x hx
  let y := Y p J n
  have t : P ((x * y⁻¹.val) * (1 + X p J n)) := by
    refine level_ind _ (mul_mem hx ?_) (closed.preimage (by fun_prop)) monY ?_ ?_
    · simpa [ypow] using ypow_mem h (-1)
    · intro a b ha hb; rw [add_mul]; exact add _ _ ha hb
    · intro c a ha; rw [smul_mul_assoc]; exact smul _ _ ha
  rwa [← Y_eq h, mul_assoc, Units.inv_mul, mul_one] at t

theorem indY {P : S p J → Prop} (closed : IsClosed {x | P x})
    (monY : ∀ᶠ n in atTop, ∀ i, P (mon p J n i * (1 + X p J n)))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : ℚ_[p]) x, P x → P (c • x)) : ∀ x, P x := by
  let N : Submodule ℚ_[p] (S p J) := {
    carrier := {x | P x}
    add_mem' := add _ _
    smul_mem' := fun _ _ => smul _ _
    zero_mem' := by
      obtain ⟨n, hn⟩ := monY.exists
      simpa using smul 0 _ (hn 0) }
  refine dense_test N closed ?_
  filter_upwards [Ready.eventually_ready p J, monY] with n h hy i
  exact level_indY h closed hy add smul _ (mon_mem n i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.S
