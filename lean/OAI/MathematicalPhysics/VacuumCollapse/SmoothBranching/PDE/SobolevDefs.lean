module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Sobolev balls on the unit-periodic 3-torus

We work with continuous periodic functions. The `HBall` predicate is a closed
Sobolev ball expressed by scalar Fourier coefficients. We only need positive
high orders (so every element has a continuous representative); at low
orders we use the predicate only on functions already known continuous.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section
open MeasureTheory

local notation "X" => Fin 3 → ℝ

/-- Integer frequencies (also used to express periodicity). -/
abbrev Freq := Fin 3 → ℤ

def IsPeriodic {E : Type*} (f : X → E) : Prop :=
  ∀ x (n : Freq), f (x + fun i => (n i : ℝ)) = f x

def cube : Set X := Set.Icc 0 1

/-- Restriction of Lebesgue measure to the unit cube. -/
def vol : Measure X := volume.restrict cube

/-- Angular frequency. -/
def freqVal (n : Freq) (i : Fin 3) : ℝ := 2 * Real.pi * n i

/-- Fourier mode `exp(2πi n · x)`. -/
def mode (n : Freq) (x : X) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, freqVal n i * x i : ℝ) : ℂ))

def coeff (f : X → ℝ) (n : Freq) : ℂ :=
  ∫ x, mode (-n) x * (f x : ℂ) ∂vol

def weight (n : Freq) : ℝ := 1 + ∑ i, (freqVal n i) ^ 2

/-- Frequencies with `weight n ≤ N²`. -/
def band (N : ℕ) : Finset Freq :=
  (Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    (fun n => weight n ≤ (N : ℝ) ^ 2)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed Sobolev ball, defined via finite partial sums, scalarizing
by all continuous linear functionals. In finite dimensions this is
equivalent to componentwise Sobolev bounds. -/
structure HBall (m : ℕ) (f : X → E) (r : ℝ) : Prop where
  periodic : IsPeriodic f
  continuous : Continuous f
  nonneg : 0 ≤ r
  bound (L : E →L[ℝ] ℝ) (S : Finset Freq) :
    ∑ n ∈ S, weight n ^ m * ‖coeff (fun x => L (f x)) n‖ ^ 2 ≤ (‖L‖ * r) ^ 2

/-- Real part of a single term in the Fourier expansion. -/
def modePart (n : Freq) (f : X → E) (x : X) : E :=
  (mode n x).re • (∫ y, (mode n y).re • f y ∂vol) +
    (mode n x).im • (∫ y, (mode n y).im • f y ∂vol)

/-- Real trigonometric projection. -/
def truncate (N : ℕ) (f : X → E) (x : X) : E :=
  ∑ n ∈ band N, modePart n f x

end

/-! ## Elementary periodicity -/

section Periodic

variable {E F : Type*} {f g : X → E}

theorem isPeriodic_const (y : E) : IsPeriodic (fun _ => y) :=
  fun _ _ => rfl

theorem IsPeriodic.comp (hf : IsPeriodic f) (h : E → F) :
    IsPeriodic (fun x => h (f x)) := fun x n => congrArg h (hf x n)

theorem IsPeriodic.translate (hf : IsPeriodic f) (v : X) :
    IsPeriodic (fun x => f (x + v)) := by
  intro x n
  dsimp only
  rw [add_right_comm]
  exact hf _ n

theorem IsPeriodic.add [Add E] (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (fun x => f x + g x) := by
  intro x n
  dsimp only
  rw [hf x n, hg x n]

theorem IsPeriodic.sub [Sub E] (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (fun x => f x - g x) := by
  intro x n
  dsimp only
  rw [hf x n, hg x n]

theorem IsPeriodic.prodMk {g : X → F} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (fun x => (f x, g x)) := by
  intro x n
  dsimp only
  rw [hf x n, hg x n]

theorem isCompact_cube : IsCompact cube := isCompact_Icc

/-- Every point can be translated into the unit cube. -/
theorem exists_mem_cube_add (x : X) :
    ∃ n : Freq, x + (fun i => (n i : ℝ)) ∈ cube := by
  refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
  all_goals
    intro i
    simp only [Pi.add_apply, Int.cast_neg, Pi.zero_apply, Pi.one_apply]
  · exact Int.fract_nonneg _
  · exact (Int.fract_lt_one _).le

theorem IsPeriodic.exists_mem_cube (hf : IsPeriodic f) (x : X) :
    ∃ y ∈ cube, f y = f x := by
  obtain ⟨n, hn⟩ := exists_mem_cube_add x
  exact ⟨_, hn, hf x n⟩

instance : IsProbabilityMeasure vol := by
  refine ⟨?_⟩
  simp [vol, cube, Real.volume_Icc_pi]

theorem integrable_vol [NormedAddCommGroup E] (hf : Continuous f) : Integrable f vol :=
  hf.continuousOn.integrableOn_compact isCompact_cube

end Periodic

/-! ## Frequency bands -/

theorem freqVal_neg (n : Freq) (i) : freqVal (-n) i = -freqVal n i := by
  simp [freqVal]

theorem weight_neg (n : Freq) : weight (-n) = weight n := by
  simp [weight, freqVal_neg]

theorem weight_zero : weight 0 = 1 := by
  simp [weight, freqVal]

theorem one_le_weight (n : Freq) : 1 ≤ weight n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem weight_pos (n : Freq) : 0 < weight n :=
  lt_of_lt_of_le zero_lt_one (one_le_weight n)

theorem freqVal_sq_le_weight (n : Freq) (i) : freqVal n i ^ 2 ≤ weight n :=
  (Finset.single_le_sum (f := fun j => freqVal n j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem freq_sq_le_weight (n : Freq) (i) : (n i : ℝ) ^ 2 ≤ weight n := by
  refine le_trans ?_ (freqVal_sq_le_weight n i)
  rw [freqVal, mul_pow]
  refine le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ?_)
  linarith [Real.two_le_pi]

theorem mem_band {n : Freq} {N : ℕ} : n ∈ band N ↔ weight n ≤ (N : ℝ) ^ 2 := by
  simp only [band, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  have hs := (freq_sq_le_weight n i).trans h
  have ha := (sq_le_sq.mp hs).trans_eq (abs_of_nonneg (Nat.cast_nonneg _))
  exact_mod_cast abs_le.mp ha

theorem neg_mem_band {n : Freq} {N : ℕ} : -n ∈ band N ↔ n ∈ band N := by
  rw [mem_band, mem_band, weight_neg]

theorem band_mono : Monotone band := by
  intro i j h n hn
  exact mem_band.mpr ((mem_band.mp hn).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _))

open Filter

theorem eventually_mem_band (n : Freq) : ∀ᶠ N in atTop, n ∈ band N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (weight n)
  have hb : n ∈ band N :=
    mem_band.mpr (hN.le.trans (le_self_pow₀ ((one_le_weight _).trans hN.le) (by decide)))
  exact (eventually_ge_atTop N).mono fun M h => band_mono h hb

theorem tendsto_band : Tendsto band atTop atTop := by
  refine tendsto_atTop.mpr fun S => ?_
  change ∀ᶠ N in atTop, ∀ n ∈ S, n ∈ band N
  exact (eventually_all_finset S).mpr fun n _ => eventually_mem_band n

/-! ## Monotonicity and linear images -/

namespace HBall

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} {f : X → E} {r : ℝ}

theorem mono (h : HBall m f r) {R : ℝ} (hr : r ≤ R) : HBall m f R := by
  refine ⟨h.periodic, h.continuous, h.nonneg.trans hr, fun L S => (h.bound L S).trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) h.nonneg)
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) _

theorem lower (h : HBall m f r) {k : ℕ} (hk : k ≤ m) : HBall k f r := by
  refine ⟨h.periodic, h.continuous, h.nonneg, fun L S => le_trans ?_ (h.bound L S)⟩
  refine Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_right₀ (one_le_weight _) hk

theorem clm (h : HBall m f r) (L : E →L[ℝ] F) :
    HBall m (fun x => L (f x)) (‖L‖ * r) := by
  refine ⟨h.periodic.comp L, L.continuous.comp h.continuous,
    mul_nonneg (norm_nonneg _) h.nonneg, fun T S => (h.bound (T.comp L) S).trans ?_⟩
  refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) h.nonneg) ?_ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (T.opNorm_comp_le L) h.nonneg

end HBall

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
