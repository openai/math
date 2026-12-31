module

public import OAI.NumberTheory.Langlands.Geometry

/-!
# Counting full turns

When high legs are restored by per-leg integer turns, these are
multiples of the corresponding orbit lengths (`cyclesAt`).
We use both descriptions, turns (geometry) and laps
(determinant orbit).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Config

variable (g) (d : Donor K)

/-- Frobenius cycle length at a factor. -/
def cyclesAt (σ : g.Emb) : ℕ := Function.minimalPeriod (g.perm d.F) σ

/-- Convert turns to laps. -/
def lapsAt (k : g.d.High → ℤ) : g.d.High → ℤ :=
  fun i => k i / (g.cyclesAt d (g.d.highLetter i).factor : ℤ)

/-- Convert laps to turns. -/
def turnsAt (m : g.d.High → ℤ) : g.d.High → ℤ :=
  fun i => m i * g.cyclesAt d (g.d.highLetter i).factor

variable (m : g.d.High → ℤ)

lemma perm_zpow_iff (a : ℤ) (σ) :
    g.perm (d.F ^ a) σ = σ ↔ (g.cyclesAt d σ : ℤ) ∣ a := by
  rw [map_zpow]
  exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := g.perm d.F) (b := σ)

lemma cyclesAt_pos (σ) : 0 < g.cyclesAt d σ := by
  let a := orderOf (g.perm d.F)
  have : (g.cyclesAt d σ : ℤ) ∣ a := by
    rw [← g.perm_zpow_iff, map_zpow, zpow_natCast, pow_orderOf_eq_one]
    rfl
  exact Nat.pos_of_dvd_of_pos (Int.natCast_dvd_natCast.mp this) (orderOf_pos _)

lemma fixes_turnsAt : g.Fixes (d.frobs (g.turnsAt d m)) :=
  fun _ => (g.perm_zpow_iff ..).mpr (dvd_mul_left ..)

@[simp] lemma lapsAt_turnsAt : g.lapsAt d (g.turnsAt d m) = m :=
  funext fun _ => Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr (g.cyclesAt_pos ..).ne')

lemma turnsAt_lapsAt {k} (hk : g.Fixes (d.frobs k)) : g.turnsAt d (g.lapsAt d k) = k :=
  funext fun i => Int.ediv_mul_cancel ((g.perm_zpow_iff ..).mp (hk i))

lemma lapsAt_sub (k) : g.lapsAt d (k - g.turnsAt d m) = g.lapsAt d k - m := by
  funext i
  simp only [lapsAt, turnsAt, Pi.sub_apply]
  rw [sub_eq_add_neg, ← neg_mul, Int.add_mul_ediv_right, sub_eq_add_neg]
  exact Int.natCast_ne_zero.mpr (g.cyclesAt_pos ..).ne'

lemma fullTurns_lapsAt {k} (hk : g.Fixes (d.frobs k)) :
    g.d.fullTurns (g.perm d.F) (g.lapsAt d k) = (g.d.highFold k).turn := by
  funext i
  cases i with
  | inl => rfl
  | inr i => exact congrFun (g.turnsAt_lapsAt d hk) i

lemma turnsAt_single (i : g.d.High) (a : ℤ) :
    g.turnsAt d (Pi.single i a) =
      Pi.single i (a * g.cyclesAt d (g.d.highLetter i).factor) := by
  ext j
  by_cases h : j = i <;> simp [turnsAt, h]

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
