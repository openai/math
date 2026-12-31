module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
public import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! Clearing denominators of frames. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

open Filter

variable [Fintype ι] [DecidableEq ι]

lemma rat_uniform_val : (rat (uniform p ι)).val = p := by
  change (algebraMap ℚ_[p] R).mapMatrix (uniform p ι).val = _
  rw [uniform_val, map_natCast]

lemma rat_uniform_mul_val (x : Fr p ι) (n : ℕ) :
    (rat (uniform p ι) ^ n * x).val = (p : R)^n • x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Units.val_mul, rat_uniform_val, ih, pow_succ',
      mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

lemma rat_uniform_commute (x : Fr p ι) : Commute (rat (uniform p ι)) x := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, rat_uniform_val]
  exact (Nat.cast_commute ..).eq

lemma eventually_intM (x : Fr p ι) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, IntM d (rat (uniform p ι) ^ n * x).val := by
  unfold IntM
  simp only [eventually_all, rat_uniform_mul_val]
  intro i j
  exact eventually_isInt _ _

lemma eventually_pair (g : GL ι ℚ_[p]) (x : Fr p ι) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      SubAt d (rat (uniform p ι ^ n * g)) x ∧
      SubAt d x (rat ((uniform p ι ^ n)⁻¹ * g)) := by

  filter_upwards [eventually_intM (x⁻¹ * rat g) d,
    eventually_intM ((rat g)⁻¹ * x) d] with n h h'
  unfold SubAt
  rw [map_mul, map_mul, map_inv, map_pow, _root_.mul_inv_rev, inv_inv, ← mul_assoc,
    ← ((rat_uniform_commute _).pow_left n).eq, mul_assoc]
  constructor
  · exact h
  · rw [← ((rat_uniform_commute _).pow_left n).eq, mul_assoc]; exact h'

lemma eventually_bounds (g : GL ι ℚ_[p]) {M : ℝ → Fr p ι}
    (hM : StepOn M (slit p)) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, Bounds ((uniform p ι ^ n)⁻¹ * g) (uniform p ι ^ n * g) M T := by
  have hu (u) (hu : u ∈ slit p) : T * Real.exp (-u) ≤ max T 0 * p :=
    mul_le_mul (le_max_left ..) (exp_neg_bounds p hu).2.le (Real.exp_pos _).le (le_max_right ..)
  filter_upwards [(eventually_all_finite hM.finite_image).mpr
    (fun x _ => eventually_pair g x (max T 0 * p))] with n hn
  exact ⟨hM, (lat_uniform_pow ..).trans (le_lat_uniform_pow ..),
    fun u h => (hn _ ⟨_,h,rfl⟩).1.mono (hu u h), fun u h => (hn _ ⟨_,h,rfl⟩).2.mono (hu u h)⟩

end OAI.NumberTheory.Langlands.Fr
