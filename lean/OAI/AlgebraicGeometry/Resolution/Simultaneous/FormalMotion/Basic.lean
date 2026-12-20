module

public import Mathlib.RingTheory.PowerSeries.Basic
public import OAI.RingTheory.LogValuation.Basic

/-!
# Formal motions of a field

A `FormalMotion A` is a power series motion of the field `K` over `k` whose
constant term is the identity and whose Taylor coefficients preserve the
subalgebra `A`. A shift translates a single coordinate and fixes the others.

Given a logarithmic valuation and a cost (the log radius of the parameter),
`FormalMotion.Contracts` bounds the weighted values of all Taylor coefficients
by the value of the argument. In `FormalMotion.StrictlyContracts` the bound
is strict in positive orders for nonzero arguments.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

noncomputable section

variable {k K ι κ Γ Δ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

open PowerSeries

/-- A series motion preserving a subalgebra. -/
@[ext] structure FormalMotion (A : Subalgebra k K) where
  series : K →ₐ[k] PowerSeries K
  initial : ∀ x, constantCoeff (series x) = x
  preserves : ∀ j, ∀ ⦃x⦄, x ∈ A → coeff j (series x) ∈ A

variable {A : Subalgebra k K}

namespace FormalMotion

variable (σ : FormalMotion A)

attribute [simp] initial

/-- Taylor coefficient operator of order j. -/
def taylor (j : ℕ) : K →ₗ[k] K where
  toFun x := coeff j (σ.series x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by rw [map_smul, coeff_smul]; rfl

lemma taylor_apply (j : ℕ) (x : K) : σ.taylor j x = coeff j (σ.series x) := rfl

@[simp] lemma taylor_zero (x : K) : σ.taylor 0 x = x := by simp [taylor_apply]

lemma taylor_mem (j : ℕ) {x : K} (hx : x ∈ A) : σ.taylor j x ∈ A :=
  σ.preserves j hx

lemma taylor_mul (j : ℕ) (x y : K) :
    σ.taylor j (x * y) =
      ∑ ab ∈ Finset.antidiagonal j, σ.taylor ab.1 x * σ.taylor ab.2 y := by
  simp only [taylor_apply, map_mul, coeff_mul]

@[simp] lemma taylor_one (j : ℕ) : σ.taylor j 1 = if j = 0 then 1 else 0 := by
  simp [taylor_apply]

lemma series_algebraMap (a : k) :
    σ.series (algebraMap k K a) = C (algebraMap k K a) :=
  (σ.series.commutes a).trans PowerSeries.algebraMap_apply

lemma taylor_algebraMap (j : ℕ) (a : k) :
    σ.taylor j (algebraMap k K a) = if j = 0 then algebraMap k K a else 0 := by
  rw [taylor_apply, series_algebraMap, coeff_C]

/-- The letter shifts coordinate i by d times its parameter and fixes all others. -/
structure IsShift (x : ι → K) (i : ι) (d : K) : Prop where
  move : σ.series (x i) = C (x i) + C d * X
  fix : ∀ j, j ≠ i → σ.series (x j) = C (x j)

namespace IsShift

variable {σ} {x : ι → K} {i : ι} {d : K}

lemma taylor_move (h : σ.IsShift x i d) {j : ℕ} (hj : 0 < j) :
    σ.taylor j (x i) = if j = 1 then d else 0 := by
  simp [taylor_apply, h.move, coeff_C, hj.ne', coeff_X]

lemma taylor_one_move (h : σ.IsShift x i d) : σ.taylor 1 (x i) = d := by
  simpa using h.taylor_move Nat.zero_lt_one

lemma taylor_fix (h : σ.IsShift x i d) {l : ι} (hl : l ≠ i) {j : ℕ} (hj : 0 < j) :
    σ.taylor j (x l) = 0 := by
  rw [taylor_apply, h.fix l hl, coeff_C, ite_eq_right hj.ne']

lemma mem (h : σ.IsShift x i d) (hi : x i ∈ A) : d ∈ A := by
  rw [← h.taylor_one_move]
  exact σ.taylor_mem _ hi

end IsShift

/-! ## Contraction -/

/-- Each Taylor coefficient is non-increasing after adding the parameter cost. -/
def Contracts (m : LogValuation K Γ) (c : Γ) : Prop :=
  ∀ j x, m (σ.taylor j x) + ↑(j • c) ≤ m x

/-- StrictlyContracts decrease at positive orders. -/
def StrictlyContracts (m : LogValuation K Γ) (c : Γ) : Prop :=
  ∀ j, 0 < j → ∀ x, x ≠ 0 → m (σ.taylor j x) + ↑(j • c) < m x

variable {σ} {m : LogValuation K Γ} {c d : Γ}

lemma StrictlyContracts.contracts (h : σ.StrictlyContracts m c) : σ.Contracts m c := by
  intro j x
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hx : x = 0
  · simp [hx]
  exact (h j hj x hx).le

lemma Contracts.mono (h : σ.Contracts m c) (hd : d ≤ c) : σ.Contracts m d :=
  fun j x =>
    LE.le.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (nsmul_le_nsmul_right hd j))) (h j x)

lemma StrictlyContracts.mono (h : σ.StrictlyContracts m c) (hd : d ≤ c) : σ.StrictlyContracts m d :=
  fun j hj x hx =>
    lt_of_le_of_lt (add_le_add le_rfl (WithBot.coe_le_coe.mpr (nsmul_le_nsmul_right hd j)))
      (h j hj x hx)

lemma Contracts.strict (h : σ.Contracts m c) (hd : d < c) : σ.StrictlyContracts m d := by
  intro j hj x hx
  by_cases hbot : m (σ.taylor j x) = ⊥
  · rw [hbot, WithBot.bot_add]
    exact bot_lt_iff_ne_bot.mpr (m.ne_bot hx)
  exact lt_of_lt_of_le (WithBot.add_lt_add_left hbot
    (WithBot.coe_lt_coe.mpr (nsmul_lt_nsmul_right hj.ne' hd))) (h j x)

lemma Contracts.map (h : σ.Contracts m c) (g : Γ →+o Δ) : σ.Contracts (m.map g) (g c) := by
  intro j x
  have this := (OrderHomClass.monotone g).withBot_map (h j x)
  rwa [WithBot.map_add, WithBot.map_coe, map_nsmul] at this

lemma Contracts.value_le (h : σ.Contracts m c) {j : ℕ} {x : K} (hx : σ.taylor j x ≠ 0) :
    m.value (σ.taylor j x) + j • c ≤ m.value x := by
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_add, ← m.eq_value hx]
  exact (h j x).trans (m.le_value x)

lemma Contracts.shift_le (h : σ.Contracts m c) {x : ι → K} {i : ι} {dx : K}
    (hs : σ.IsShift x i dx) : m dx + ↑c ≤ m (x i) := by
  simpa only [hs.taylor_one_move, one_smul] using h 1 (x i)

end FormalMotion

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous
