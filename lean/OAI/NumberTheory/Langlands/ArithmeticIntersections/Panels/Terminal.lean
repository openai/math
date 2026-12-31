module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels.Pulse

/-!
### Passing the band comparison to arbitrarily high orders

Part of a shortcut proof target for Paper 3 classical RH via Paper 1 KRIN.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels

open Real Set MeasureTheory Filter Topology
set_option autoImplicit false

def fees (X : ℝ) (S : Finset Nat.Primes) (j : Nat.Primes → ℕ) : ℝ :=
  ∑ p ∈ S, logPrime p * overlap (X - j p * logPrime p)

/-- Budget sufficient at orders m and n in fixed ratio window.
Two quadratic errors, measured at each band's own scale;
then the cross term (expense coefficient times entropy deficit). -/
def due (X C m n : ℝ) :=
  C * (m^2 + exp X * n^2) + ((exp u - 1) * (m + n * exp X)) * ((m+n) * u)

def Receipts (C : ℝ) : Prop :=
  ∀ (X : ℝ), 2 ≤ X → ∀ S : Finset Nat.Primes, ∀ j : Nat.Primes → ℕ, (∀ p, 0 < j p) →
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → b X * m ≤ 2 * n →
      n * ((m:ℝ) - n) * fees X S j ≤ due X C m n

lemma b_pos (X : ℝ) : 0 < b X := exp_pos _
lemma b_le {X : ℝ} (hX : 2 ≤ X) : b X ≤ 1 := exp_le_one_iff.mpr (by linarith)

private lemma fees_le {X C : ℝ} (h : Receipts C) (hX : 2 ≤ X)
    (S : Finset Nat.Primes) (j : Nat.Primes → ℕ) (hj : ∀ p, 0 < j p) :
    b X * (1 - b X) * fees X S j ≤ due X C 1 (b X) := by
  let n (m : ℕ) := ⌊b X * m⌋₊
  have hb := b_pos X
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  have hr : Tendsto (fun m => (n m:ℝ) / m) atTop (𝓝 (b X)) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop
  have hc₁ : Continuous (fun t : ℝ => t * (1-t) * fees X S j) := by fun_prop
  have hc₂ : Continuous (due X C 1) := by unfold due; fun_prop
  refine le_of_tendsto_of_tendsto (hc₁.continuousAt.tendsto.comp hr) (hc₂.continuousAt.tendsto.comp hr) ?_
  filter_upwards [hn.eventually (h X hX S j hj), eventually_gt_atTop 0,
    hr.eventually (lt_mem_nhds (half_lt_self hb))] with m hfee hm hratio
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hnle : n m ≤ m := by
    have hfloor := Nat.floor_le (mul_nonneg hb.le hm'.le)
    exact_mod_cast hfloor.trans (mul_le_of_le_one_left hm'.le (b_le hX))
  have hlo : b X * m ≤ 2 * (n m:ℝ) := by
    linarith [(lt_div_iff₀ hm').mp hratio]
  dsimp only [Function.comp_apply]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm')
  calc
    _ = n m * ((m:ℝ) - n m) * fees X S j := by field_simp
    _ ≤ _ := (hfee m hnle hlo).trans_eq (by unfold due; field_simp)

private lemma due_le {X C : ℝ} (hX : 2 ≤ X) :
    due X C 1 (b X) ≤ 2*C + 3*(u*(exp u - 1)) + exp (X/2) * (u*(exp u - 1)) := by
  have h1 : exp X * b X ^ 2 = 1 := by
    rw [b, sq, ← exp_add, ← exp_add, show X+(-X/2+ -X/2) = 0 by ring, exp_zero]
  have h2 : b X * exp X = exp (X/2) := by
    rw [b, ← exp_add, show -X/2+X = X/2 by ring]
  have hmu : 0 ≤ u * (exp u - 1) :=
    mul_nonneg u_pos.le (sub_nonneg.mpr (one_le_exp_iff.mpr u_pos.le))
  have h3 := mul_le_mul_of_nonneg_right (b_le hX) hmu
  unfold due
  rw [h1]
  linarith only [h3, congrArg (· * (u*(exp u - 1))) h1, congrArg (· * (u*(exp u - 1))) h2]

lemma comparison_of_receipts {C : ℝ} (hC : 0 ≤ C) (h : Receipts C) : Comparison := by
  have hmu : 0 ≤ u * (exp u - 1) :=
    mul_nonneg u_pos.le (sub_nonneg.mpr (one_le_exp_iff.mpr u_pos.le))
  refine ⟨2*C + 3*(u*(exp u - 1)), by positivity, fun X hX s hs => ?_⟩
  have inj : Set.InjOn Prod.fst (s : Set (Nat.Primes × ℕ+)) :=
    fun _ hm _ hn => prime_unique (hs _ hm) (hs _ hn)
  let j (p : Nat.Primes) := (Function.invFunOn Prod.fst (↑s : Set (Nat.Primes × ℕ+)) p).2
  refine le_trans ?_ ((fees_le h hX (s.image Prod.fst) (fun p => j p) (fun p => (j p).pos)).trans
    (due_le hX))
  rw [fees, Finset.sum_image inj]
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [primeTime, show j m.1 = m.2 from congrArg Prod.snd (inj.leftInvOn_invFunOn hm)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels
