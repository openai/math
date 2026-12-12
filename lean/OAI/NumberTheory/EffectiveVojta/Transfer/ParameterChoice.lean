module

public import OAI.NumberTheory.EffectiveVojta.Transfer.JetTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic

/-!
# Selecting parameters

At scale `H`, points of height `O(H)`, jets of bounded degree and coefficients
of log size `o(H)`, we will use the transferred estimate. We allow the parameter
`n` to be as large as desired but standard-bounded. Then we can even use an
*unlimited* `c`, essentially by inverting `T` on unlimited arguments, so that

* the jets fit within the coefficient tolerance,
* the avoidance degree is standard-bounded, and
* the avoidances are only needed for log sizes `o(H)`.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u} (M : ManySortedModel C)

class TowerLaws : Prop where
  zero (x : M.R) : tower 0 x = x
  succ (k : M.N) (x : M.R) : tower (k + 1) x = M.exp (tower k x)

def towerLaws : ManySortedModel.Event (fun M : ManySortedModel C => TowerLaws M) := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · intro x; rfl
  · exact fun k x => Function.iterate_succ_apply' Real.exp k x

variable {M} [M.Basic] [TowerLaws M]
variable {H H' B L : M.R}

private theorem tower_limited (k : ℕ) {x : M.R} (hx : Limited x) :
    Limited (tower k x) := by
  induction k with
  | zero => rwa [Nat.cast_zero, TowerLaws.zero]
  | succ k ih =>
    rw [Nat.cast_succ, TowerLaws.succ]
    exact ih.exp

private theorem tower_inverse (k : ℕ) {y : M.R} (hy : Unlimited y) :
    ∃ x, Unlimited x ∧ tower k x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, hy, by rw [Nat.cast_zero, TowerLaws.zero]⟩
  | succ k ih =>
    obtain ⟨x, hx, e⟩ := ih hy.log
    exact ⟨x, hx, by rw [Nat.cast_succ, TowerLaws.succ, e, M.exp_log hy.pos]⟩

/-- Minorization criterion based on our parameter choices.
`H'` is a height bound, `B` a lower threshold for `n`, `L` a jet log size. -/
theorem minor_of_parameters {x : M.R}
    (hH : Unlimited H) (hHH : H ≤ H') (hH' : Modest H H')
    (hB : Limited B) (hL : Little H L)
    (bound : ∀ (n c : M.R) (D : ℕ), 10 ≤ n → B ≤ n → 1 ≤ c →
      T M (n + c) ≤ H' → T M n ≤ D →
      L ≤ H' / T M (n + c) → Little H (H' / c) → x ≤ H' / n) :
    Minor H x := by
  intro k
  have ⟨m, hm⟩ := id hH'
  let n := max (max 10 B) ((k : M.R) * m)
  have n₁ : 10 ≤ n := (le_max_left _ B).trans (le_max_left ..)
  have hn : Limited n :=
    ((Limited.ofNat 10).max hB).max ((Limited.natCast k).mul (Limited.natCast m))

  have eqn : T M = tower ((10 ^ 2 : ℕ) : M.N) := by rw [Nat.cast_pow, Nat.cast_ofNat, T]
  have ⟨D, hD⟩ : Limited (T M n) := eqn ▸ tower_limited (10 ^ 2) hn

  let L' := max L 1
  have L₁ : 1 ≤ L' := le_max_right ..
  have hu : Unlimited (H' / L') := by
    intro t
    rw [lt_div_iff₀ (zero_lt_one.trans_le L₁)]
    exact ((hL.max (Limited.one.little hH)).minor.lt hH.pos t).trans_le hHH
  obtain ⟨z, hz, ez⟩ := tower_inverse (10 ^ 2) hu
  let c := z - n
  have hc : Unlimited c := fun t => lt_sub_iff_add_lt.mpr (hz.gt ((Limited.natCast t).add hn))
  have e : T M (n + c) = H' / L' := by rw [eqn, show n + c = z by dsimp [c]; abel, ez]

  have hx : x ≤ H' / n := by
    refine bound n c D n₁ ((le_max_right 10 B).trans (le_max_left ..)) hc.one_lt.le
      ?_ ((le_abs_self _).trans hD) ?_ ?_
    · rw [e]; exact div_le_self (hH.nonneg.trans hHH) L₁
    · rw [e, div_div_cancel₀ (hH.pos.trans_le hHH).ne']
      exact le_max_left ..
    · rw [div_eq_mul_inv]
      exact hH'.mul_tiny hc.tiny_inv hH.nonneg

  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ ((by norm_num : (0 : M.R) < 10).trans_le n₁), mul_comm H]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hH.nonneg

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
