module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LowTame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreMode

/-!
# Oscillator Sobolev norms

Estimates toolkit for the oscillator traps of ADS. States are soft functions
on the transverse plane. We measure a simultaneous number of derivatives and
moments by the norm induced by a power of (one plus oscillation number).

Advantages in the K setting:
* Every soft state (not just high-price states) has a norm at every order.
* The norm is Hilbert and lifts; later this will give compactness of balls
  with oscillator cutoff at any chosen resolution.
* With no change in equivalent-order bookkeeping we can reason either in modes
  (tail estimates) or in lowering operators. The latter give a convenient
  one-step recursion that explicitly passes through spectral cutoffs.

Here `≲ₖ` hides an ordinary bounded factor (real constant), not price losses.
In estimates on families pointwise in K this condition is often enough even
for use under the integral. For example if f, g are positive integrable and
`f ≲ₖ g` pointwise then `∫f ≲ₖ ∫g` (compare with a putative counterexample by using a
factor much larger than real numbers and smaller than `∫f / ∫g`).
Here the example refers to full volume, with g's integral positive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

open Ultra

section

variable [Zoom]

/-- Oscillator weight: (one plus number) to the half j. -/
def sobOp (j : ℕ) : (Y → KC) → Y → KC :=
  kSymbolOp 1 (fun m => ((K.sqrt (1 + kDeg m) ^ j : K) : KC))

/-- Oscillator Sobolev norm of order j; used on `SoftZ`. -/
def sob (j : ℕ) (u : Y → KC) : K := knorm2 (sobOp j u)

theorem sob_nonneg (j : ℕ) (u : Y → KC) : 0 ≤ sob j u := knorm2_nonneg _

end

class SobTheory : Prop where
  -- Norms
  sob_zero : ∀ [Zoom] {u : Y → KC}, SoftZ u → sob 0 u = knorm2 u

  sob_eq_zero : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j, sob j u = 0 ↔ u = 0

  sob_add_le : ∀ [Zoom] {u v : Y → KC}, SoftZ u → SoftZ v →
    ∀ j, sob j (u + v) ≤ sob j u + sob j v

  sob_smul : ∀ [Zoom] (j : ℕ) (c : KC) (u : Y → KC),
    sob j (c • u) = c.abs * sob j u

  sob_smulK : ∀ [Zoom] (j : ℕ) (c : K) (u : Y → KC),
    sob j (c • u) = |c| * sob j u

  -- Interpolation
  sob_mono : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    ∀ {j k}, j ≤ k → sob j u ≤ sob k u

  sob_interp : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    ∀ j m n : ℕ,
    sob (j + m) u ^ (m + n) ≤ sob j u ^ n * sob (j + m + n) u ^ m

  sob_kProj_le : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    ∀ j r, sob j (kProj r u) ≤ sob j u

  sob_kProj_le_pow : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    ∀ j k r, sob (j + k) (kProj r u) ≤ K.sqrt (1 + r) ^ k * sob j u

  sob_tail : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    ∀ j k r, K.sqrt (1 + r) ^ k * sob j (u - kProj r u) ≤ sob (j + k) u

  kCoeff_sobOp : ∀ [Zoom] {U : Matrix (Fin 2) (Fin 2) ℂ} {u : Y → KC},
    U.conjTranspose * U = 1 → SoftZ u → ∀ j m,
    kCoeff U (sobOp j u) m = (K.sqrt (1 + kDeg m) ^ j) • kCoeff U u m

  sob_sq : ∀ [Zoom] {U : Matrix (Fin 2) (Fin 2) ℂ} {u : Y → KC},
    U.conjTranspose * U = 1 → SoftZ u → ∀ j,
    sob j u ^ 2 = ∫ᶻ m, (1 + kDeg m) ^ j * (kCoeff U u m).abs ^ 2 ∂gridZ

  -- Parameters
  liftsOn_sob : ∀ [Zoom] {α R : Type} [Reps α R] {s : Set α}
    {u : α → Y → KC} {p : ℝ},
    LiftsOn (Function.uncurry u) (s ×ˢ Set.univ) →
    (∀ t ∈ s, Band p (u t)) → ∀ j, LiftsOn (fun t => sob j (u t)) s

  sob_integral_le : ∀ [Zoom] {α R : Type} [Reps α R]
    {μ : MeasureZ α} [μ.Finite] [μ.Pos]
    {u : α → Y → KC} {p : ℝ},
    LiftsOn (Function.uncurry u) (μ.set ×ˢ Set.univ) →
    (∀ t ∈ μ.set, Band p (u t)) → ∀ j,
    sob j (fun y => ∫ᶻ t, u t y ∂μ) ≤ ∫ᶻ t, sob j (u t) ∂μ

  mean_sob : ∀ [Zoom] {u v : K → Y → KC} {a b : K} {p : ℝ},
    (∀ y, LiftsOn (fun t => u t y) (Set.uIcc a b)) →
    LiftsOn (Function.uncurry v) (Set.uIcc a b ×ˢ Set.univ) →
    (∀ t ∈ Set.uIcc a b, Band p (v t)) →
    (∀ t ∈ Set.uIoo a b, ∀ y, HasDifZ (fun r => u r y) t 1 (v t y)) →
    ∀ j, ∃ t ∈ Set.uIcc a b, sob j (u b - u a) ≤ |b - a| * sob j (v t)

  -- Ladders
  sob_succ : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j,
    sob (j + 1) u ≐ₖ knorm2 u + ∑ i, sob j (kAnnih 1 i u)

  sob_kCreate : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j i,
    sob j (kCreate 1 i u) ≲ₖ sob (j + 1) u

  sob_kAnnih : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j i,
    sob j (kAnnih 1 i u) ≤ sob (j + 1) u

  sob_number : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j,
    sob (j + 2) u ≐ₖ knorm2 u + sob j (kNumber u)

  sob_dif : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j v,
    sob j (fun y => difZ u y v) ≲ₖ knorm v * sob (j + 1) u

  sob_coord : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j i,
    sob j (fun y => y i • u y) ≲ₖ sob (j + 1) u

  -- Symmetries
  sob_conj : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j,
    sob j (fun y => conj (u y)) = sob j u

  sob_qRot : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ j θ,
    sob j (qRot θ u) = sob j u

  sob_orth : ∀ [Zoom] {u : Y → KC} {e : Y → Y},
    SoftZ u → KOrth e → ∀ j,
    sob j (fun y => u (e y)) = sob j u

  -- Moments and embeddings
  abs_sob : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ y,
    (u y).abs ≲ₖ sob 2 u

  trace_sob : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ t,
    knorm2 (fun s => u (arr2 t s)) ≲ₖ sob 1 u

  moment_sob : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ m,
    knorm2 (fun y => (1 + knorm y) ^ m • u y) ≲ₖ sob m u

  l1_sob : ∀ [Zoom] {u : Y → KC}, SoftZ u →
    (∫ᶻ y, (u y).abs) ≲ₖ sob 2 u

  iter_sob : ∀ [Zoom] {u : Y → KC}, SoftZ u → ∀ m n y v,
    (1 + knorm y) ^ m * (iterZ n u y v).abs ≲ₖ sob (m + n + 2) u * ∏ i, knorm (v i)

  sob_mul : ∀ [Zoom] {u v : Y → KC}, SoftZ u → SoftZ v → ∀ j,
    sob j (u * v) ≲ₖ sob j u * sob (max j 4) v

  -- Characterizing decay and bandwidth
  schwartzCap_iff_sob : ∀ [Zoom] {u : Y → KC} {b : Budget} {M : K},
    SchwartzCap b M u ↔ Band 0 u ∧ ∀ j, sob j u ≲ₖ[b] M

  lowTame_iff_sob : ∀ [Zoom] {u : Y → KC},
    LowTame u ↔ SoftZ u ∧ ∀ j, sob j u ≲ₖ[haze] 1

  band_iff_sob : ∀ [Zoom] {u : Y → KC} {p : ℝ},
    SoftZ u → 0 ≤ p →
    (Band p u ↔ ∃ b : ℝ, ∀ j : ℕ, Price (b - j * p) (sob j u))

  price_sob : ∀ [Zoom] {u : Y → KC} {p b : ℝ},
    Band p u → 0 ≤ p → Price b (knorm2 u) →
    ∀ j : ℕ, Price (b - j * p) (sob j u)

export SobTheory (
  sob_zero sob_eq_zero sob_add_le sob_smul sob_smulK sob_mono sob_interp sob_kProj_le
  sob_kProj_le_pow sob_tail kCoeff_sobOp sob_sq liftsOn_sob sob_integral_le mean_sob sob_succ
  sob_kCreate sob_kAnnih sob_number sob_dif sob_coord sob_conj sob_qRot sob_orth abs_sob trace_sob
  moment_sob l1_sob iter_sob sob_mul schwartzCap_iff_sob lowTame_iff_sob band_iff_sob price_sob)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
