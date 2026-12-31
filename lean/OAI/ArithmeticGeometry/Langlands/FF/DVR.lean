module

public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
public import OAI.ArithmeticGeometry.Langlands.DVRPair

/-!
# FF rational functions and the distinguished point

Given the complete local ring at the distinguished θ point, form the
subalgebra of the fraction field consisting of global functions away
from θ with at worst a pole there, using the annulus presentation and
the t-coordinate. We translate the scalar interpolation results to
the fundamental sum/intersection facts in this description.

Finally we state an `ExtensionTheory` (over Cp) for use with PeriodRR.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable [Theta]
variable {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C]
  [NormedAlgebra (Cp p) C] [Perfectoid p C]

variable (p C) in
/-- Shorthand for a complete local ring at θ. -/
abbrev LocalPoint := DVRHull (theta p C) (t p C .unit)

variable (H : LocalPoint p C)

local notation "res₁" => res p (Tilt p C) Region.unit.le_allPlus
local notation "t₁" => t p C Region.unit

/-- Functions with pole of order at most n at θ (and no other poles). -/
def AffineAt (x : H.K) (n : ℕ) : Prop :=
  ∃ y : Bt p C .allPlus, frob p _ y = p^n * y ∧
    algebraMap _ _ (H.ι (res₁ y)) = algebraMap _ _ (H.ι t₁) ^ n * x

/-- Functions with at most a pole at θ. -/
def Affine (x : H.K) : Prop := ∃ n, AffineAt H x n

section
variable {H} {x y : H.K} {m n : ℕ}

lemma AffineAt.add (hx : AffineAt H x n) (hy : AffineAt H y n) : AffineAt H (x+y) n := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  exact ⟨a+b, by rw [map_add, ha, hb, mul_add], by simp [ha', hb', mul_add]⟩

lemma AffineAt.mul (hx : AffineAt H x m) (hy : AffineAt H y n) : AffineAt H (x*y) (m+n) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  refine ⟨a*b, ?_, ?_⟩
  · rw [map_mul, ha, hb, pow_add, mul_mul_mul_comm]
  · rw [map_mul, map_mul, map_mul, ha', hb', pow_add, mul_mul_mul_comm]

lemma Affine.mul (hx : Affine H x) (hy : Affine H y) : Affine H (x*y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact ⟨_, hx.mul hy⟩

variable (H) in
lemma affine_algebraMap (c : ℚ_[p]) : Affine H (algebraMap _ _ c) := by
  refine ⟨0, algebraMap _ _ c, by simp, ?_⟩
  rw [AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply, pow_zero, one_mul]

variable [TLaws]

lemma AffineAt.one : AffineAt H 1 n :=
  ⟨t p C .allPlus ^ n,
    by rw [map_pow, frob_t, mul_pow],
    by rw [map_pow, res_t, map_pow, map_pow, mul_one]⟩

lemma AffineAt.mono (h : AffineAt H x m) (le : m ≤ n) : AffineAt H x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  simpa only [mul_one] using h.mul (one (n := k))

lemma Affine.add (hx : Affine H x) (hy : Affine H y) : Affine H (x+y) := by
  obtain ⟨m, hx⟩ := hx
  obtain ⟨n, hy⟩ := hy
  exact ⟨max m n, (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..))⟩

end

def affine [TLaws] : Subalgebra ℚ_[p] H.K where
  carrier := {x | Affine H x}
  algebraMap_mem' := affine_algebraMap H
  zero_mem' := by
    change Affine H _
    simpa using affine_algebraMap H 0
  one_mem' := ⟨0, AffineAt.one⟩
  add_mem' := Affine.add
  mul_mem' := Affine.mul

lemma mem_affine [TLaws] (x : H.K) : x ∈ affine H ↔ Affine H x := .rfl

section Fundamental

variable [IsAlgClosed C] [ScalarTheory]

lemma affine_constants [TLaws] {x : H.K} (hx : Affine H x) (hx' : x ∈ (algebraMap H.O H.K).range) :
    x ∈ (algebraMap ℚ_[p] H.K).range := by
  obtain ⟨a, rfl⟩ := hx'
  obtain ⟨n, y, hy, hy'⟩ := hx
  rw [← map_pow, ← map_mul] at hy'
  have eq := H.injective hy'
  have div : t₁ ^ n ∣ res₁ y := (H.pow_dvd_ι _ _).mp ⟨_, eq⟩
  obtain ⟨c, rfl⟩ := interpolate_ker n y hy div
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply _ H.O]
  congr 1
  rw [map_smul, map_pow, res_t, map_smul, map_pow, Algebra.smul_def, mul_comm] at eq
  exact mul_left_cancel₀ (H.dvr.pow_ne_zero n) eq

lemma affine_approx (x : H.K) :
    ∃ y, Affine H y ∧ x - y ∈ (algebraMap H.O H.K).range := by
  obtain ⟨n, a, ea⟩ := H.dvr.clear x
  obtain ⟨b, eb⟩ := H.approx a n
  obtain ⟨z, hz, hz'⟩ := interpolate n b
  obtain ⟨c, ec⟩ : H.ι t₁ ^ n ∣ a - H.ι (res₁ z) := by
    calc
      _ ∣ (a - H.ι b) + H.ι (b - res₁ z) := dvd_add eb ((H.pow_dvd_ι ..).mpr hz')
      _ = a - H.ι (res₁ z) := by rw [map_sub, ← add_sub_assoc, sub_add_cancel]
  let y := x - algebraMap _ _ c
  refine ⟨y, ⟨n, z, hz, ?_⟩, c, (sub_sub_cancel _ _).symm⟩
  unfold y
  rw [mul_sub, ← ea, ← map_pow, ← map_mul, ← ec, map_sub, sub_sub_cancel]

theorem fundamental [TLaws] : H.dvr.Fundamental (affine H) where
  constants := fun hx => affine_constants H hx
  approx := affine_approx H

end Fundamental

/-- Existence of homogeneous extension data with invariant lift
obstruction, for the period pair over Cp. This version permits presenting
the affine ring and the uniformizer via equivalent definitions. -/
class ExtensionTheory [Theory] [Theta] : Prop where
  extension {p : ℕ} [Fact p.Prime] (H : LocalPoint p (Cp p))
      (u : H.O) (hu : H.ι (t p (Cp p) .unit) = u)
      (D : CompleteDVR H.res u)
      (A : Subalgebra ℚ_[p] H.K) (hA : ∀ x, x ∈ A ↔ Affine H x)
      (F : D.Fundamental A) :
    Nonempty (PeriodRR.Extension (D.pair A F))

end OAI.ArithmeticGeometry.Langlands.FF
