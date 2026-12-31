module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Jolt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowGrowth

/-!
# Fees and total budgets

In addition to Arc and Stream terms, we need a reserve fee in z;
noise fees are small relative to this reserve.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch}

open HB
open scoped Studio.Slices Studio.RowGrowth
variable (S : Finset (Place ℚ)) (x z : ℕ)

abbrev tab : HD I G := pike S x (natScale ^ 5)
abbrev purse : HD I G := pike S z (invScale ^ 90)
abbrev coin : HD I G := pike S z (invScale ^ 101)
abbrev ice : HD I G := coin S z + coin S z
abbrev low : HD I G := pike S x (natScale ^ 9)

theorem purse_nn : 0 ≤ (purse S z : HD I G) :=
  pike_nonneg S z (pow_nonneg invScale_nonneg _)

theorem tab_nn : 0 ≤ (tab S x : HD I G) :=
  pike_nonneg S x (pow_nonneg natScale_nonneg _)

theorem coin_nn : 0 ≤ (coin S z : HD I G) :=
  pike_nonneg S z (pow_nonneg invScale_nonneg _)

theorem toll_tab : toll S x ≤ (tab S x : HD I G) :=
  pike_mono S x (pow_le_pow_right₀ natScale_ge_one (by decide))

theorem toll_two : toll S x ≤ tab S x + (tab S x : HD I G) :=
  (toll_tab S x).trans (le_add_of_nonneg_right (tab_nn S x))

theorem ice_add : ice S z + ice S z ≤ (purse S z : HD I G) := by
  unfold ice coin
  rw [← pike_add, ← pike_add]
  exact pike_mono S z (by row_growth [])

variable (x' : ℕ)

/-- Cellar, written with root first. -/
abbrev portBoth (S : Finset (Place ℚ)) (x' x : ℕ) : HD I G :=
  -low S x' - low S x

theorem low_nn : 0 ≤ (low S x : HD I G) :=
  pike_nonneg S x (pow_nonneg natScale_nonneg _)

theorem due_tab :
    portBoth S x' x + (tab S x' + tab S x') ≤ (bay S x' : HD I G) := by
  apply le_trans (add_le_add_left (sub_le_self _ (low_nn S x)) _)
  unfold bay tab low
  rw [add_comm, ← sub_eq_add_neg, sub_le_iff_le_add, ← sub_eq_neg_add,
    le_sub_iff_add_le, ← pike_add, ← pike_add]
  exact pike_mono S x' (by row_growth [])

theorem haul_low : low S x ≤ (haul S x : HD I G) :=
  pike_mono S x (pow_le_pow_right₀ natScale_ge_one (by decide))

theorem due_basin :
    basin S x' + ((fare S x' - haul S x) + toll S x) ≤
      (portBoth S x' x : HD I G) := by
  rw [← add_assoc, ← add_sub_assoc, basin_fare, sub_eq_add_neg, add_assoc]
  rw [portBoth, sub_eq_add_neg]
  apply add_le_add (neg_le_neg (haul_low S x'))
  unfold haul toll low
  rw [neg_add_le_iff_le_add, ← sub_eq_add_neg, le_sub_iff_add_le, ← pike_add]
  exact pike_mono S x (by row_growth [])

theorem due_base (w : HD I G) :
    basin S x' - w - purse S z + ((fare S x' - haul S x) + toll S x) ≤
      portBoth S x' x - w - purse S z := by
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
  exact sub_le_sub (sub_le_sub (due_basin S x x') le_rfl) le_rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
