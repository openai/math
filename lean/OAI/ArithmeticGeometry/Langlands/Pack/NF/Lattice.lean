module

public import OAI.ArithmeticGeometry.Langlands.Pack.Rational
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Data.Pi.Interval

/-!
# Coordinate boxes in a number field

Basic lemmas for the lattice box in an integral basis of a number field.
This saves Weil-height computations in Paper 7 and
Paper 8; e.g., elementary matrix estimates will suffice
also for separation at the distinguished place.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open NumberField Module Finset
variable (E : Type) [Field E] [NumberField E]

abbrev Axis := Free.ChooseBasisIndex ℤ (𝓞 E)

def rank : ℕ := Fintype.card (Axis E)

theorem rank_pos : 0 < rank E := Fintype.card_pos

def basis : Basis (Axis E) ℚ E := integralBasis E

variable {E}

theorem integral (i : Axis E) : IsIntegral ℤ (basis E i) := by
  rw [basis, integralBasis_apply]
  exact (RingOfIntegers.basis E i).property

def coord : E ≃ₗ[ℚ] (Axis E → ℚ) := (basis E).equivFun

theorem coord_repr (x : E) (i : Axis E) : coord x i = (basis E).repr x i := by
  simp [coord]

theorem coord_sum (x : E) :
    ∑ i, coord x i • basis E i = x := by
  simp_rw [coord_repr]; exact (basis E).sum_repr _

theorem coord_basis (j i : Axis E) [Decidable (j = i)] :
    coord (basis E j) i = if j = i then 1 else 0 := by
  classical
  simp [coord_repr, Finsupp.single_apply]

theorem icoord {x : E} (hx : IsIntegral ℤ x) (i : Axis E) :
    ∃ z : ℤ, coord x i = z := by
  let y : 𝓞 E := ⟨x,hx⟩
  refine ⟨(RingOfIntegers.basis E).repr y i, ?_⟩
  rw [coord_repr]
  exact (integralBasis_repr_apply E y i).trans (by simp)

theorem coord_integral {x : E} (hx : ∀ i, ∃ z : ℤ, coord x i = z) :
    IsIntegral ℤ x := by
  rw [← coord_sum x]
  apply IsIntegral.sum
  intro i _
  obtain ⟨z,hz⟩ := hx i
  rw [hz, Rat.smul_def, Rat.cast_intCast]
  exact (isIntegral_intCast _).mul (integral _)

def wide (x : E) : ℝ :=
  univ.sup' univ_nonempty (fun i ↦ |(coord x i : ℝ)|)

theorem wide_le {x : E} {L : ℝ} : wide x ≤ L ↔ ∀ i, |(coord x i : ℝ)| ≤ L := by
  simp [wide, sup'_le_iff]

theorem abs_le_wide (x : E) (i : Axis E) : |(coord x i : ℝ)| ≤ wide x :=
  wide_le.mp le_rfl i

theorem wide_nonneg (x : E) : 0 ≤ wide x :=
  (abs_nonneg _).trans (abs_le_wide x (Classical.ofNonempty))

@[simp] theorem wide_zero : wide (0 : E) = 0 :=
  le_antisymm (by simp [wide_le]) (wide_nonneg _)

@[simp] theorem wide_neg (x : E) : wide (-x) = wide x := by simp [wide]

theorem wide_basis (i : Axis E) : wide (basis E i) ≤ 1 := by
  classical
  apply wide_le.mpr
  intro j
  rw [coord_basis]
  split <;> simp

theorem wide_add (x y : E) : wide (x+y) ≤ wide x + wide y := by
  apply wide_le.mpr
  intro i
  rw [map_add, Pi.add_apply, Rat.cast_add]
  exact (abs_add_le ..).trans (add_le_add (abs_le_wide ..) (abs_le_wide ..))

theorem wide_sub (x y : E) : wide (x-y) ≤ wide x + wide y := by
  simpa [sub_eq_add_neg] using wide_add x (-y)

theorem wide_smul (r : ℚ) (x : E) : wide (r • x) ≤ |(r : ℝ)| * wide x := by
  apply wide_le.mpr
  intro i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_wide ..) (abs_nonneg _)

theorem wide_nat_mul (n : ℕ) (x : E) : wide (n*x) ≤ (n : ℝ) * wide x := by
  simpa [Rat.smul_def] using wide_smul n x

theorem wide_nat (n : ℕ) : wide (n : E) ≤ (n : ℝ) * wide (1 : E) := by
  simpa using wide_nat_mul n (1:E)

theorem wide_sum {ι : Type} (s : Finset ι) (x : ι → E) :
    wide (∑ i ∈ s, x i) ≤ ∑ i ∈ s, wide (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (wide_add ..).trans (add_le_add le_rfl ih)

theorem wide_mul_bound (E : Type) [Field E] [NumberField E] :
    ∃ C : ℝ, ∀ x y : E, wide (x*y) ≤ C * wide x * wide y := by
  let b := basis E
  refine ⟨∑ i, ∑ j, wide (b i * b j),fun x y ↦ ?_⟩
  conv_lhs =>
    rw [← coord_sum x, ← coord_sum y, sum_mul]
  simp_rw [mul_sum, smul_mul_assoc, mul_smul_comm, sum_mul]
  apply (wide_sum ..).trans
  apply sum_le_sum
  intro i _
  apply (wide_sum ..).trans
  apply sum_le_sum
  intro j _
  rw [smul_smul, mul_assoc, mul_comm (wide _)]
  apply (wide_smul ..).trans
  rw [Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (abs_le_wide ..) (abs_le_wide ..) (abs_nonneg _) (wide_nonneg _))
    (wide_nonneg _)

/-- Embed integer coordinates. -/
def latticePoint (z : Axis E → ℤ) : E := coord.symm fun i ↦ z i

@[simp] theorem coord_latticePoint (z : Axis E → ℤ) (i : Axis E) :
    coord (latticePoint z) i = z i := by simp [latticePoint]

theorem integral_latticePoint (z : Axis E → ℤ) : IsIntegral ℤ (latticePoint z) :=
  coord_integral fun _ ↦ ⟨_,coord_latticePoint ..⟩

def latticeEmb : (Axis E → ℤ) ↪ E where
  toFun := latticePoint
  inj' := by
    intro z w h
    funext i
    simpa using congrArg (fun x ↦ coord x i) h

open Classical in
def plate (E : Type) [Field E] [NumberField E] (H : ℝ) : Finset E :=
  (Icc (fun _ ↦ -⌊H⌋) (fun _ ↦ ⌊H⌋)).map latticeEmb

theorem mem_plate {H : ℝ} {x : E} :
    x ∈ plate E H ↔ IsIntegral ℤ x ∧ wide x ≤ H := by
  classical
  rw [plate, mem_map]
  simp only [mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨z,⟨hl,hu⟩,rfl⟩
    refine ⟨integral_latticePoint _,wide_le.mpr fun i ↦ ?_⟩
    change |(coord (latticePoint z) i : ℝ)| ≤ H
    rw [coord_latticePoint, Rat.cast_intCast, ← Int.cast_abs, ← Int.le_floor, abs_le]
    exact ⟨hl i,hu i⟩
  · rintro ⟨hx,h⟩
    choose z hz using icoord hx
    have hb (i) := wide_le.mp h i
    simp_rw [hz, Rat.cast_intCast, ← Int.cast_abs, ← Int.le_floor, abs_le] at hb
    refine ⟨z,⟨fun i ↦ (hb i).1, fun i ↦ (hb i).2⟩, coord.injective ?_⟩
    funext i
    exact (coord_latticePoint ..).trans (hz i).symm

theorem card_plate (E : Type) [Field E] [NumberField E] {H : ℝ} (h : 1 ≤ H) :
    H ^ rank E ≤ (plate E H).card ∧ ((plate E H).card : ℝ) ≤ (3*H)^rank E := by
  classical
  rw [plate, card_map, Pi.card_Icc]
  simp only [Int.card_Icc, prod_const, card_univ, Nat.cast_pow]

  have hfl : 0 ≤ ⌊H⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  constructor
  · apply pow_le_pow_left₀ (by linarith)
    push_cast
    linarith [Int.lt_floor_add_one H]
  · apply pow_le_pow_left₀
    · norm_cast; omega
    push_cast
    linarith [Int.floor_le H]

end OAI.ArithmeticGeometry.Langlands.Pack.NF
