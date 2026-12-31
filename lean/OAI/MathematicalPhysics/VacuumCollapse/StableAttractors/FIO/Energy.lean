module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobSchur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2

/-!
# Energy lemmas for seam FIOs

All ordinary estimates, used internally to FIO; no scale asymptotics
here. Work directly on compactly supported continuous fields (`Nice`)
and finite sums of tiles, keeping the sharp constant. The Hilbert
space picture to have in mind throughout is
```
    tile ℓ²(E)  -- A -->  L²(F)
```
with norms `size` and `Ltwo`. We'll frequently identify columns `A`
with their synthesis operator (`synth A`); `A*` is `test A`.

* Energy calculus and basic criteria to bound synthesis (`Bound`).
* Finite inversion: algebraic formulas, stability estimates.
* Positive comparison of energies: estimating `AA*` by comparing to
  a continuous frame. See program before `Model`.

`Frame` is used descriptively for our test families; we don't
assume a global lower frame bound.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO

set_option autoImplicit false
open scoped Accelerate FastAdditive

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

/-! ## Energy calculus -/

structure Nice {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E]
    (f : S → E) : Prop where
  cont : Continuous f
  cp : HasCompactSupport f

namespace Nice

variable {S E F : Type} [TopologicalSpace S] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f g : S → E}

lemma sub (hf : Nice f) (hg : Nice g) : Nice (f - g) :=
  ⟨hf.cont.sub hg.cont, hf.cp.sub hg.cp⟩

lemma int [MeasurableSpace S] [OpensMeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasureOnCompacts μ] (hf : Nice f) :
    Integrable f μ :=
  hf.cont.integrable_of_hasCompactSupport hf.cp

lemma of (hf : Nice f) {g : S → F} (hc : Continuous g) (h : ∀ x, f x = 0 → g x = 0) :
    Nice g :=
  ⟨hc, hf.cp.mono (fun x => mt (h x))⟩

lemma norm_sq (hf : Nice f) : Nice (fun x => ‖f x‖ ^ 2) :=
  hf.of (hf.cont.norm.pow _) (fun _ hx => by rw [hx, norm_zero, zero_pow (by decide)])

lemma inner [InnerProductSpace ℂ E] (hf : Nice f) (hg : Nice g) :
    Nice (fun x => ⟪f x, g x⟫_ℂ) :=
  hf.of (hf.cont.inner hg.cont) (fun _ hx => by rw [hx, inner_zero_left])

lemma smul_const [NormedSpace ℂ E] (hf : Nice f) (a : ℂ) :
    Nice (a • f) :=
  hf.of (continuous_const.smul hf.cont) (fun _ hx => by rw [Pi.smul_apply, hx, smul_zero])

lemma sum {ι : Type} {s : Finset ι} {u : ι → S → E} (h : ∀ i ∈ s, Nice (u i)) :
    Nice (fun x => ∑ i ∈ s, u i x) := by
  refine ⟨continuous_finsetSum _ fun i hi => (h i hi).cont, ?_⟩
  simpa only [← Finset.sum_apply] using HasCompactSupport.finset_sum fun i hi => (h i hi).cp

end Nice

abbrev vol := Torus.cvol 3

lemma vol_pos : 0 < vol :=
  inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)

section
variable {E : Type} [NormedAddCommGroup E] {u v : Y → E}

lemma Ltwo_nonneg (u : Y → E) : 0 ≤ Ltwo u := Real.sqrt_nonneg _

lemma Ltwo_sq (u : Y → E) : Ltwo u ^ 2 = vol * ∫ y, ‖u y‖ ^ 2 :=
  Real.sq_sqrt (mul_nonneg vol_pos.le (integral_nonneg fun _ => sq_nonneg _))

lemma Ltwo_neg (u : Y → E) : Ltwo (-u) = Ltwo u := by simp [Ltwo]

lemma integral_Cauchy {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : Y → F} {f : Y → G} (hu : Nice u) (hw : Nice w)
    (hf : ∀ y, ‖f y‖ ≤ ‖u y‖ * ‖w y‖) :
    vol * ‖∫ y, f y‖ ≤ Ltwo u * Ltwo w := by
  rw [Ltwo, Ltwo, Real.sqrt_mul vol_pos.le, Real.sqrt_mul vol_pos.le,
    mul_mul_mul_comm, Real.mul_self_sqrt vol_pos.le]
  apply mul_le_mul_of_nonneg_left _ vol_pos.le
  exact norm_integral_le_norm2_mul
    (hu.cont.memLp_of_hasCompactSupport hu.cp) (hw.cont.memLp_of_hasCompactSupport hw.cp)
    (.of_forall hf)

variable [InnerProductSpace ℂ E]

/-- Real part of the normalized inner product. -/
def pair (u v : Y → E) : ℝ := vol * (∫ y, ⟪u y, v y⟫_ℂ).re

lemma pair_symm (u v : Y → E) : pair u v = pair v u := by
  unfold pair
  rw [← Complex.conj_re, ← integral_conj]
  simp only [inner_conj_symm]

lemma pair_self (u : Y → E) : pair u u = Ltwo u ^ 2 := by
  simp only [pair, inner_self_eq_norm_sq_to_K, Ltwo_sq, ← RCLike.ofReal_pow, integral_ofReal]
  rfl

lemma pair_sub (hu : Nice u) (hv : Nice v) {w} (hw : Nice w) :
    pair u (v - w) = pair u v - pair u w := by
  simp only [pair, Pi.sub_apply, inner_sub_right]
  rw [integral_sub (hu.inner hv).int (hu.inner hw).int, Complex.sub_re, mul_sub]

lemma pair_le (hu : Nice u) (hv : Nice v) : |pair u v| ≤ Ltwo u * Ltwo v := by
  rw [pair, abs_mul, abs_of_pos vol_pos]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) vol_pos.le).trans
    (integral_Cauchy hu hv fun _ => norm_inner_le_norm ..)

lemma Ltwo_sub_sq (hu : Nice u) (hv : Nice v) :
    Ltwo (u - v) ^ 2 = Ltwo u ^ 2 - 2 * pair u v + Ltwo v ^ 2 := by
  rw [← pair_self, pair_sub (hu.sub hv) hu hv,
    pair_symm (u - v), pair_sub hu hu hv,
    pair_symm (u - v), pair_sub hv hu hv, pair_symm v u,
    pair_self, pair_self]
  ring

lemma Ltwo_sub (hu : Nice u) (hv : Nice v) :
    Ltwo (u - v) ≤ Ltwo u + Ltwo v := by
  apply le_of_sq_le_sq _ (add_nonneg (Ltwo_nonneg _) (Ltwo_nonneg _))
  rw [Ltwo_sub_sq hu hv]
  linear_combination 2 * (abs_le.mp (pair_le hu hv)).1

lemma pair_smul (a b : ℝ) (u v : Y → E) :
    pair ((a : ℂ) • u) ((b : ℂ) • v) = pair u v * (a * b) := by
  simp only [pair, Pi.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, integral_const_mul]
  ring

lemma pair_sum {ι : Type} (s : Finset ι) {w : ι → Y → E}
    (hu : Nice u) (hw : ∀ i ∈ s, Nice (w i)) :
    pair (fun y => ∑ i ∈ s, w i y) u = ∑ i ∈ s, pair (w i) u := by
  simp only [pair, sum_inner]
  rw [integral_finsetSum s (fun i hi => ((hw i hi).inner hu).int), Complex.re_sum,
    Finset.mul_sum]

/-- Normalize a coefficient. -/
lemma direction (v : E) :
    ∃ e : E, ‖e‖ ≤ 1 ∧ (‖v‖ : ℂ) • e = v ∧ (⟪e, v⟫_ℂ).re = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp⟩
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, ?_⟩
  · simp [norm_smul, hv]
  · rw [Complex.ofReal_inv, smul_inv_smul₀]
    exact_mod_cast norm_ne_zero_iff.mpr hv
  · rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      show (⟪v, v⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) v, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace E] [CompleteSpace F]

/-- Test a single column. -/
def coeff (a : Y → F →L[ℂ] E) (u : Y → E) : F :=
  (vol : ℂ) • ∫ y, (a y).adjoint (u y)

variable {a : Y → F →L[ℂ] E}

lemma Nice.adj (ha : Nice a) (hu : Nice u) :
    Nice (fun y => (a y).adjoint (u y)) :=
  hu.of ((ContinuousLinearMap.adjoint.continuous.comp ha.cont).clm_apply hu.cont)
    (fun _ hy => by rw [hy, map_zero])

lemma coeff_pair (ha : Nice a) (hu : Nice u) (x : F) :
    (⟪x, coeff a u⟫_ℂ).re = pair (fun y => a y x) u := by
  rw [coeff, pair, inner_smul_right, ← integral_inner (ha.adj hu).int, Complex.re_ofReal_mul]
  simp only [ContinuousLinearMap.adjoint_inner_right]

end

namespace Chart
variable (C : Chart) {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G]

lemma size_nonneg (v : C.Tile → E) : 0 ≤ C.size v := Real.sqrt_nonneg _

lemma size_sq (v : C.Tile → E) : C.size v ^ 2 = ∑ t ∈ C.tiles, ‖v t‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma le_size (v : C.Tile → E) {t} (ht : t ∈ C.tiles) : ‖v t‖ ≤ C.size v := by
  apply le_of_sq_le_sq _ (C.size_nonneg _)
  rw [C.size_sq]
  exact Finset.single_le_sum (f := fun t => ‖v t‖ ^ 2) (fun _ _ => sq_nonneg _) ht

lemma size_le {r : ℝ} (hr : 0 ≤ r) {v : C.Tile → E} {w : C.Tile → F}
    (h : ∀ t ∈ C.tiles, ‖v t‖ ≤ r * ‖w t‖) : C.size v ≤ r * C.size w := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (C.size_nonneg _))
  rw [mul_pow, size_sq, size_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h t ht) _

lemma size_cauchy (v : C.Tile → E) (w : C.Tile → F) :
    ∑ t ∈ C.tiles, ‖v t‖ * ‖w t‖ ≤ C.size v * C.size w :=
  Real.sum_mul_le_sqrt_mul_sqrt _ (fun t => ‖v t‖) (fun t => ‖w t‖)

lemma cancel_est {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ a * b) : a ≤ b := by
  rcases le_or_gt a 0 with hn | hn
  · exact hn.trans hb
  · exact le_of_mul_le_mul_left (by rwa [← sq]) hn

lemma size_add (v w : C.Tile → E) : C.size (v + w) ≤ C.size v + C.size w := by
  apply cancel_est (add_nonneg (C.size_nonneg _) (C.size_nonneg _))
  rw [mul_add]
  refine le_trans ?_ (add_le_add (C.size_cauchy (v + w) v) (C.size_cauchy (v + w) w))
  rw [size_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun _ _ => ?_
  rw [← mul_add, sq]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

variable [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [InnerProductSpace ℂ G]

/-- Active columns are continuous and compactly supported. -/
def Regular (A : C.Cols E F) : Prop :=
  ∀ t ∈ C.tiles, Nice (A t)

/-- Operator norm bound for synthesis. -/
structure Bound (A : C.Cols E F) (L : ℝ) : Prop where
  regular : C.Regular A
  nonneg : 0 ≤ L
  synth : ∀ v, Ltwo (C.synth A v) ≤ L * C.size v

/-- Compose columns on the right by tile-wise matrices. -/
def comp (A : C.Cols E F) (b : C.Tile → G →L[ℂ] E) : C.Cols G F :=
  fun t y => (A t y).comp (b t)

lemma synth_comp (A : C.Cols E F) (b : C.Tile → G →L[ℂ] E) (v : C.Tile → G) :
    C.synth (C.comp A b) v = C.synth A (fun t => b t (v t)) := rfl

lemma size_apply_le (b : C.Tile → G →L[ℂ] E) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ t ∈ C.tiles, ‖b t‖ ≤ L) (v : C.Tile → G) :
    C.size (fun t => b t (v t)) ≤ L * C.size v :=
  C.size_le hL (fun t ht => (b t).le_of_opNorm_le (hb t ht) _)

lemma synth_sub (A A' : C.Cols E F) (v : C.Tile → E) :
    C.synth (A - A') v = C.synth A v - C.synth A' v := by
  funext y
  exact Finset.sum_sub_distrib (f := fun t => A t y (v t)) (g := fun t => A' t y (v t))

variable {C} {A A' : C.Cols E F}

lemma Regular.column (h : C.Regular A) {t} (ht : t ∈ C.tiles) (x : E) :
    Nice (fun y => A t y x) :=
  (h t ht).of ((h t ht).cont.clm_apply continuous_const)
    (fun y hy => by rw [hy]; rfl)

lemma Regular.synth (h : C.Regular A) (v) : Nice (C.synth A v) :=
  Nice.sum (fun _ ht => h.column ht _)

lemma Regular.sub (h : C.Regular A) (h' : C.Regular A') : C.Regular (A - A') :=
  fun t ht => (h t ht).sub (h' t ht)

lemma Regular.comp (h : C.Regular A) (b : C.Tile → G →L[ℂ] E) : C.Regular (C.comp A b) :=
  fun t ht => (h t ht).of ((h t ht).cont.clm_comp continuous_const)
    (fun _ hy => by rw [Chart.comp, hy]; rfl)

variable {L L' : ℝ}

lemma Bound.mono (h : C.Bound A L) (hle : L ≤ L') : C.Bound A L' :=
  ⟨h.regular, h.nonneg.trans hle, fun v =>
    (h.synth v).trans (mul_le_mul_of_nonneg_right hle (C.size_nonneg _))⟩

lemma Bound.sub (h : C.Bound A L) (h' : C.Bound A' L') : C.Bound (A - A') (L + L') := by
  refine ⟨h.regular.sub h'.regular, add_nonneg h.nonneg h'.nonneg, fun v => ?_⟩
  rw [synth_sub, add_mul]
  exact (Ltwo_sub (h.regular.synth v) (h'.regular.synth v)).trans
    (add_le_add (h.synth v) (h'.synth v))

lemma Bound.comp (h : C.Bound A L) (b : C.Tile → G →L[ℂ] E)
    (hL' : 0 ≤ L') (hb : ∀ t ∈ C.tiles, ‖b t‖ ≤ L') :
    C.Bound (C.comp A b) (L * L') := by
  refine ⟨h.regular.comp b, mul_nonneg h.nonneg hL', fun v => ?_⟩
  rw [synth_comp, mul_assoc]
  exact (h.synth _).trans (mul_le_mul_of_nonneg_left (C.size_apply_le b hL' hb v) h.nonneg)

section Test
variable [CompleteSpace E] [CompleteSpace F] {u : Y → F}

lemma test_zero (A : C.Cols E F) (u) {t} (ht : t ∉ C.tiles) : C.test A u t = 0 := by
  simp [test, ht]

lemma Regular.test_eq (h : C.Regular A) (hu : Nice u) {t} (ht : t ∈ C.tiles) :
    C.test A u t = coeff (A t) u := by
  simp only [test, LinearMap.pi_apply, ite_eq_left ht, LinearMap.smul_apply]
  exact congrArg ((vol : ℂ) • ·) (integralLin_eq ((h _ ht).adj hu).int)

lemma Regular.pair_synth (h : C.Regular A) (hu : Nice u) (v) :
    pair (C.synth A v) u = ∑ t ∈ C.tiles, (⟪v t, C.test A u t⟫_ℂ).re :=
  (pair_sum _ hu (fun t ht => h.column ht (v t))).trans
    (Finset.sum_congr rfl (fun _ ht => by rw [h.test_eq hu ht, coeff_pair (h _ ht) hu]))

lemma Regular.test_energy (h : C.Regular A) (hu : Nice u) :
    pair u (C.synth A (C.test A u)) = C.size (C.test A u) ^ 2 := by
  rw [pair_symm, h.pair_synth hu, size_sq]
  exact Finset.sum_congr rfl (fun _ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _)

lemma test_add (A A' : C.Cols E F) (u) :
    C.test (A + A') u = C.test A u + C.test A' u := by
  funext t
  rw [Pi.add_apply]
  by_cases ht : t ∈ C.tiles
  · simp only [test, LinearMap.pi_apply, ite_eq_left ht, LinearMap.smul_apply,
      LinearMap.comp_apply, ← smul_add, ← map_add]
    congr 2
    funext y
    simp
  · rw [test_zero _ _ ht, test_zero _ _ ht, test_zero _ _ ht, zero_add]

lemma Bound.test (h : C.Bound A L) (hu : Nice u) :
    C.size (C.test A u) ≤ L * Ltwo u := by
  refine cancel_est (mul_nonneg h.nonneg (Ltwo_nonneg _)) ?_
  rw [← h.regular.test_energy hu, ← mul_assoc, mul_comm (C.size _), mul_comm _ (Ltwo _)]
  exact (abs_le.mp (pair_le hu (h.regular.synth _))).2.trans
    (mul_le_mul_of_nonneg_left (h.synth _) (Ltwo_nonneg _))

/-- To bound synthesis it suffices to bound test. -/
lemma bound_of_test (hr : C.Regular A) (hL : 0 ≤ L)
    (h : ∀ u, Nice u → C.size (C.test A u) ≤ L * Ltwo u) :
    C.Bound A L := by
  refine ⟨hr, hL, fun v => ?_⟩
  refine cancel_est (mul_nonneg hL (C.size_nonneg _)) ?_
  rw [← pair_self, hr.pair_synth (hr.synth v), ← mul_assoc, mul_comm _ (C.size _),
    mul_comm (Ltwo _) L]
  exact le_trans
    (Finset.sum_le_sum fun _ _ => (Complex.re_le_norm _).trans (norm_inner_le_norm ..))
    ((C.size_cauchy ..).trans
      (mul_le_mul_of_nonneg_left (h _ (hr.synth v)) (C.size_nonneg _)))

end Test

/-- Schur on the Gramian. We use the real symmetric pairing;
after normalizing input coefficients, absolute row sums ≤ `L²`
imply a synthesis norm ≤ `L`. -/
lemma bound_of_gram (hr : C.Regular A) (hL : 0 ≤ L)
    (h : ∀ c : C.Tile → E, (∀ i, ‖c i‖ ≤ 1) → ∀ i ∈ C.tiles,
      ∑ j ∈ C.tiles, |pair (fun z => A i z (c i)) (fun z => A j z (c j))| ≤ L ^ 2) :
    C.Bound A L := by
  refine ⟨hr, hL, fun v => ?_⟩
  -- `m`: absolute Gram entries for normalized coefficients.
  choose c hc he _ using fun i => direction (v i)
  let g := fun i z => A i z (c i)
  let m := fun i j => |pair (g i) (g j)|
  have hs (i j) : m i j = m j i := congrArg abs (pair_symm ..)
  let f := fun i z => A i z (v i)
  have hf : ∀ i ∈ C.tiles, Nice (f i) := fun _ hi => hr.column hi _
  apply le_of_sq_le_sq _ (mul_nonneg hL (C.size_nonneg _))
  change Ltwo (fun z => ∑ i ∈ C.tiles, f i z) ^ 2 ≤ _
  rw [mul_pow, ← pair_self, pair_sum _ (Nice.sum hf) hf]
  have he' (i) : f i = (‖v i‖ : ℂ) • g i := by
    funext z
    simp only [f, g, Pi.smul_apply, ← map_smul, he]
  rw [size_sq]
  refine le_trans ?_ (schur_symm _ (sq_nonneg _) (fun _ _ => abs_nonneg _) hs (h c hc) _)
  refine Finset.sum_le_sum fun i hi => ?_
  rw [pair_symm, pair_sum _ (hf i hi) hf]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pair_symm, he', he', pair_smul]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-! ## Finite inversion

Given tile corrections `b` we work with preconditioned columns
`B = A ∘ b`, from `F` to `F`. `solve A b` uses a truncated Neumann
series correcting synthesis by `B`.
-/

section Inversion
variable [CompleteSpace F]

variable (C) in
/-- Residual `(I - BB*)^n u` after `n` corrections. -/
def iter (B : C.Cols F F) (n : ℕ) (u : Y → F) : Y → F :=
  ((LinearMap.id - C.synth B ∘ₗ C.test B : Module.End ℂ _) ^ n) u

variable (C) in
/-- Array from the first `n` tests. -/
def series (B : C.Cols F F) (n : ℕ) (u : Y → F) : C.Tile → F :=
  C.test B (∑ j ∈ Finset.range n, C.iter B j u)

variable (C) in
def depth : ℕ := ⌊Real.log C.M⌋₊

variable (B : C.Cols F F)

lemma iter_zero (u) : C.iter B 0 u = u := by
  rw [iter, pow_zero]
  rfl

lemma iter_succ (n) (u) :
    C.iter B (n + 1) u = C.iter B n u - C.synth B (C.test B (C.iter B n u)) := by
  rw [iter, pow_succ']
  rfl

lemma iter_add (m n) (u) : C.iter B (m + n) u = C.iter B n (C.iter B m u) := by
  rw [iter, add_comm, pow_add]
  rfl

lemma series_zero (u) : C.series B 0 u = 0 := by simp [series]

lemma series_succ (n) (u) :
    C.series B (n + 1) u = C.series B n u + C.test B (C.iter B n u) := by
  rw [series, Finset.sum_range_succ, map_add]
  rfl

lemma series_one (u) : C.series B 1 u = C.test B u := by
  rw [series_succ, iter_zero, series_zero, zero_add]

lemma residual (n) (u) :
    u - C.synth B (C.series B n u) = C.iter B n u := by
  induction n with
  | zero => simp [series_zero, iter_zero]
  | succ n ih => rw [series_succ, map_add, ← sub_sub, ih, iter_succ]

lemma solve_eq (A : C.Cols E F) (b : C.Tile → F →L[ℂ] E) (u) :
    C.solve A b u = fun t => b t (C.series (C.comp A b) C.depth u t) := by
  simp only [solve, LinearMap.comp_apply, LinearMap.sum_apply]
  rfl

lemma solve_zero_aux (A : C.Cols E F) (b : C.Tile → F →L[ℂ] E) (u) (t) (ht : t ∉ C.tiles) :
    C.solve A b u t = 0 := by
  simp only [solve_eq, series, test_zero _ _ ht, map_zero]

lemma solve_residual (A : C.Cols E F) (b : C.Tile → F →L[ℂ] E) (u) :
    u - C.synth A (C.solve A b u) = C.iter (C.comp A b) C.depth u := by
  rw [solve_eq]
  exact residual (C.comp A b) C.depth u

variable {B} {u : Y → F}

lemma Regular.iter (h : C.Regular B) (hu : Nice u) (n) :
    Nice (C.iter B n u) := by
  induction n with
  | zero => rw [iter_zero]; exact hu
  | succ _ ih => rw [iter_succ]; exact ih.sub (h.synth _)

/-- Basic inequality quantifying one correction, by expanding the
square of `‖u - BB* u‖` and estimating `‖BB* u‖ ≤ L ‖B* u‖`. -/
lemma Bound.residual (h : C.Bound B L) (hu : Nice u) :
    Ltwo (C.iter B 1 u) ^ 2 ≤
      Ltwo u ^ 2 - (2 - L ^ 2) * C.size (C.test B u) ^ 2 := by
  rw [iter_succ, iter_zero, Ltwo_sub_sq hu (h.regular.synth _), h.regular.test_energy hu,
    sub_mul, sub_sub_eq_add_sub, ← mul_pow]
  rw [add_sub_right_comm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (Ltwo_nonneg _) (h.synth _) _)

variable (h : C.Bound B √2) (hu : Nice u)
include h hu

/-- A mere `√2` bound makes `I - BB*` nonexpanding. -/
lemma Bound.iter_mono {n m : ℕ} (hn : n ≤ m) :
    Ltwo (C.iter B m u) ≤ Ltwo (C.iter B n u) := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    apply le_trans _ ih
    rw [iter_add]
    apply le_of_sq_le_sq _ (Ltwo_nonneg _)
    simpa only [Real.sq_sqrt zero_le_two, sub_self, zero_mul, sub_zero] using
      h.residual (h.regular.iter hu m)

/-- Series tails: just sum the norm bounds on terms. -/
lemma Bound.tail {n m : ℕ} (hn : n ≤ m) :
    C.size (C.series B m u - C.series B n u) ≤ m * (√2 * Ltwo (C.iter B n u)) := by
  induction m, hn using Nat.le_induction with
  | base =>
    rw [sub_self, show C.size (0 : C.Tile → F) = 0 by simp [size]]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.nonneg (Ltwo_nonneg _))
  | succ m hn ih =>
    rw [series_succ, add_sub_right_comm, Nat.cast_succ, add_mul, one_mul]
    exact (C.size_add ..).trans (add_le_add ih ((h.test (h.regular.iter hu m)).trans
      (mul_le_mul_of_nonneg_left (h.iter_mono hu hn) h.nonneg)))

end Inversion
end Chart

/-! ## Kernels

The sharp synthesis argument will use a scalar model in which
`AA*` has kernel of the form `k(x,y) I`. We track such kernels
through their quadratic forms `quad`, and their relation with
testing scalar columns (`proj`).

Here `Phase` is used simply as shorthand for the product `Y × Y`,
not necessarily with second coordinate frequency.
-/

namespace Nice
variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] {f : X × Y → E}

lemma slice [T2Space Y] (h : Nice f) (x : X) : Nice (fun y => f (x, y)) :=
  ⟨h.cont.comp (continuous_const.prodMk continuous_id),
    HasCompactSupport.of_support_subset_isCompact (h.cp.isCompact.image continuous_snd)
      (fun y hy => ⟨(x, y), subset_tsupport f hy, rfl⟩)⟩

lemma marginal [T2Space X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [NormedSpace ℝ E] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    (h : Nice f) : Nice (fun x => ∫ y, f (x, y) ∂μ) := by
  constructor
  · rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (h.cp.isCompact.image continuous_snd)
      h.cont.continuousOn
      (fun x y _ hy => not_ne_iff.mp (fun hn => hy ⟨(x, y), subset_tsupport f hn, rfl⟩))
  · apply HasCompactSupport.of_support_subset_isCompact
      (h.cp.isCompact.image continuous_fst)
    intro x hx
    by_contra hn
    exact hx (integral_eq_zero_of_ae (.of_forall fun y => not_ne_iff.mp
      (fun hxy => hn ⟨(x, y), subset_tsupport f hxy, rfl⟩)))

lemma swap [T2Space X] [T2Space Y] (h : Nice f) : Nice (fun z : Y × X => f z.swap) :=
  ⟨h.cont.comp continuous_swap, HasCompactSupport.of_support_subset_isCompact
    (h.cp.isCompact.image continuous_swap) (fun z hz => ⟨z.swap, subset_tsupport f hz, rfl⟩)⟩

end Nice

namespace Kernel

/-- Kernels here will actually all be Hermitian; only symmetry of
their absolute values is used in the Schur estimate. -/
structure Good (k : Phase → ℂ) : Prop where
  nice : Nice k
  herm (y y') : k (y, y') = conj (k (y', y))

/-- Scalar outer product kernel `a(x) conj(a(y))`. -/
def rankOne (a : Y → ℂ) (z : Phase) : ℂ := a z.1 * conj (a z.2)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Test a scalar column (vector-valued result). -/
def proj (a : Y → ℂ) (u : Y → E) : E :=
  (vol : ℂ) • ∫ y, conj (a y) • u y

/-- Real part of kernel pairing; kernel acts with the same normalized measure. -/
def quad (k : Phase → ℂ) (u : Y → E) : ℝ :=
  vol ^ 2 * (∫ z, k z * ⟪u z.1, u z.2⟫_ℂ).re

variable {u : Y → E} {k l : Phase → ℂ} {a : Y → ℂ}

lemma base (hu : Nice u) : Continuous (fun z : Phase => ⟪u z.1, u z.2⟫_ℂ) :=
  (hu.cont.comp continuous_fst).inner (hu.cont.comp continuous_snd)

lemma Good.integrable (hk : Good k) (hu : Nice u) :
    Integrable (fun z => k z * ⟪u z.1, u z.2⟫_ℂ) :=
  (hk.nice.of (hk.nice.cont.mul (base hu)) (fun _ hz => by rw [Pi.mul_apply, hz, zero_mul])).int

lemma Good.sub (hk : Good k) (hl : Good l) : Good (k - l) :=
  ⟨hk.nice.sub hl.nice, fun _ _ => by
    simp only [Pi.sub_apply, map_sub]
    rw [← hk.herm, ← hl.herm]⟩

lemma quad_sub (hk : Good k) (hl : Good l) (hu : Nice u) :
    quad (k - l) u = quad k u - quad l u := by
  unfold quad
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (hk.integrable hu) (hl.integrable hu), Complex.sub_re, mul_sub]

lemma sum {ι : Type} (s : Finset ι) {f : ι → Phase → ℂ}
    (h : ∀ i ∈ s, Good (f i)) : Good (fun z => ∑ i ∈ s, f i z) :=
  ⟨Nice.sum fun _ hi => (h _ hi).nice, fun _ _ => by
    rw [map_sum]; exact Finset.sum_congr rfl (fun _ hi => (h _ hi).herm ..)⟩

lemma quad_sum {ι : Type} (s : Finset ι) {f : ι → Phase → ℂ}
    (h : ∀ i ∈ s, Good (f i)) (hu : Nice u) :
    quad (fun z => ∑ i ∈ s, f i z) u = ∑ i ∈ s, quad (f i) u := by
  simp only [quad, Finset.sum_mul]
  rw [integral_finsetSum s (fun _ hi => (h _ hi).integrable hu), Complex.re_sum, Finset.mul_sum]

lemma rankOne_good (ha : Nice a) : Good (rankOne a) := by
  constructor
  · refine ⟨(ha.cont.comp continuous_fst).mul (ha.cont.star.comp continuous_snd), ?_⟩
    apply HasCompactSupport.of_support_subset_isCompact (ha.cp.isCompact.prod ha.cp.isCompact)
    intro z hz
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
    exact ⟨subset_tsupport a h1, subset_tsupport a (by simpa using h2)⟩
  · simp [rankOne, mul_comm]

lemma quad_rankOne [CompleteSpace E] (ha : Nice a) (hu : Nice u) :
    quad (rankOne a) u = ‖proj a u‖^2 := by
  let f y := conj (a y) • u y
  have hf : Integrable f :=
    (hu.of (g := f) ((Complex.continuous_conj.comp ha.cont).smul hu.cont)
      (fun _ hy => by unfold f; rw [hy, smul_zero])).int
  have he (x y) : rankOne a (x, y) * ⟪u x, u y⟫_ℂ = ⟪f x, f y⟫_ℂ := by
    simp [rankOne, f, inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]
  unfold quad proj
  rw [norm_smul, Complex.norm_of_nonneg vol_pos.le, mul_pow,
    Measure.volume_eq_prod, integral_prod _ ((rankOne_good ha).integrable hu)]
  simp only [he, integral_inner hf]
  rw [← Complex.conj_re, ← integral_conj]
  simp only [inner_conj_symm, integral_inner hf]
  exact congrArg (vol ^ 2 * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- Frame kernel for a family of columns indexed by a continuous parameter. -/
def family (w : Y → Y → ℂ) (z : Phase) : ℂ :=
  ∫ p, rankOne (w p) z

variable {w : Y → Y → ℂ}

lemma family_joint (hw : Nice (Function.uncurry w)) :
    Nice (fun z : Y × Phase => rankOne (w z.1) z.2) := by
  constructor
  · exact (hw.cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (Complex.continuous_conj.comp
        (hw.cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · let f (p : Phase × Phase) := (p.1.1, p.1.2, p.2.2)
    apply HasCompactSupport.of_support_subset_isCompact
      ((hw.cp.isCompact.prod hw.cp.isCompact).image (f := f) (by unfold f; fun_prop))
    intro z hz
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
    exact ⟨((z.1, z.2.1), (z.1, z.2.2)),
      ⟨subset_tsupport _ h1, subset_tsupport _ (by simpa using h2)⟩, rfl⟩

lemma family_good (hw : Nice (Function.uncurry w)) : Good (family w) := by
  refine ⟨(family_joint hw).swap.marginal, fun x y => ?_⟩
  unfold family
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun p => (rankOne_good (hw.slice p)).herm x y)

lemma quad_family [CompleteSpace E] (hw : Nice (Function.uncurry w)) (hu : Nice u) :
    quad (family w) u = ∫ p, ‖proj (w p) u‖^2 := by
  have h := family_joint hw
  let f (p : Y) (z : Phase) := rankOne (w p) z * ⟪u z.1, u z.2⟫_ℂ
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (h.of (g := Function.uncurry f) (h.cont.mul ((base hu).comp continuous_snd))
      (fun _ hz => by unfold Function.uncurry f; rw [hz, zero_mul])).int
  have he (p : Y) : ‖proj (w p) u‖^2 = quad (rankOne (w p)) u :=
    (quad_rankOne (hw.slice p) hu).symm
  simp only [he, quad, family,
    ← integral_mul_const, integral_const_mul]
  rw [← integral_integral_swap hf]
  exact congrArg (vol ^ 2 * ·) (integral_re hf.integral_prod_left).symm

/-- Schur estimate, from row integral bounds and symmetry. -/
lemma quad_bound (hk : Good k) (hu : Nice u) {r : ℝ}
    (h : ∀ x, ∫ y, ‖k (x, y)‖ ≤ r) :
    |quad k u| ≤ vol * r * Ltwo u ^ 2 := by
  let a (z : Phase) := ‖u z.1‖^2 * ‖k z‖
  have ha : Nice a :=
    hk.nice.of ((hu.norm_sq.cont.comp continuous_fst).mul hk.nice.cont.norm)
      (fun _ hz => by unfold a; rw [hz, norm_zero, mul_zero])
  have row (x : Y) : (∫ y, a (x, y)) ≤ ‖u x‖^2 * r := by
    simp only [a, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)
  have point (z : Phase) :
      ‖k z * ⟪u z.1, u z.2⟫_ℂ‖ ≤ (a z + a z.swap) / 2 := by
    rw [norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (norm_nonneg _))
    obtain ⟨x, y⟩ := z
    unfold a
    rw [Prod.swap_prod_mk, hk.herm y x, RCLike.norm_conj, ← add_mul, mul_comm _ ‖k (x, y)‖,
      mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [le_div_iff₀' zero_lt_two, ← mul_assoc]
    exact two_mul_le_add_sq ..
  unfold quad
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), Ltwo_sq,
    mul_mul_mul_comm, ← sq, mul_comm r]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∫ z, ‖k z * ⟪u z.1, u z.2⟫_ℂ‖ :=
      (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
    _ ≤ ∫ z, (a z + a z.swap) / 2 :=
      integral_mono (hk.integrable hu).norm ((ha.int.add ha.swap.int).div_const _) point
    _ = ∫ z, a z := by
      rw [integral_div, integral_add ha.int ha.swap.int, Measure.volume_eq_prod,
        integral_prod_swap, add_self_div_two]
    _ ≤ _ := by
      rw [Measure.volume_eq_prod, integral_prod _ ha.int, ← integral_mul_const]
      exact integral_mono ha.marginal.int (hu.norm_sq.int.mul_const _) row

end Kernel

namespace Chart
variable (C : Chart) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def scalar (a : C.Tile → Y → ℂ) : C.Cols E E :=
  fun t y => a t y • .id ℂ E

variable {C E} {a : C.Tile → Y → ℂ}

lemma regular_scalar (ha : ∀ t ∈ C.tiles, Nice (a t)) :
    C.Regular (C.scalar E a) :=
  fun t ht => (ha t ht).of ((ha t ht).cont.smul continuous_const)
    (fun _ hy => by rw [scalar, hy, zero_smul])

set_option backward.isDefEq.respectTransparency.types false in
lemma coeff_scalar [CompleteSpace E] (a : C.Tile → Y → ℂ) (u : Y → E) (t : C.Tile) :
    coeff (C.scalar E a t) u = Kernel.proj (a t) u := by
  simp [scalar, coeff, Kernel.proj, map_smulₛₗ]

lemma test_scalar [CompleteSpace E] (ha : ∀ t ∈ C.tiles, Nice (a t))
    {u : Y → E} (hu : Nice u) {t} (ht : t ∈ C.tiles) :
    C.test (C.scalar E a) u t = Kernel.proj (a t) u := by
  rw [(regular_scalar ha).test_eq hu ht, coeff_scalar]

end Chart

/-! ## Positive frames

Our comparison object for the scalar model kernel will be a
sum of continuous frame kernels, each made from localized Fourier
windows, with an injective parametrization of frequency.
-/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {u : Y → E}

lemma wave_cont : Continuous (fun z : Phase => Torus.wave z.1 z.2) :=
  (Torus.contDiff_wave (k := 0) (contDiff_zero.mpr continuous_fst)
    (contDiff_zero.mpr continuous_snd)).continuous

lemma Nice.comp_proj (h : Nice u) (T : E →L[ℂ] ℂ) : Nice (T ∘ u) :=
  h.of (T.continuous.comp h.cont) (fun _ hx => by rw [Function.comp_apply, hx, map_zero])

lemma Nice.ft_proj [CompleteSpace E] (h : Nice u) (T : E →L[ℂ] ℂ) (ξ : Y) :
    T (Axes.ft u ξ) = Torus.ft (T ∘ u) ξ := by
  have hi : Integrable (fun y => Torus.wave (-ξ) y • u y) :=
    (h.of (g := fun y => Torus.wave (-ξ) y • u y)
      ((wave_cont.comp (continuous_const.prodMk continuous_id)).smul h.cont)
      (fun _ hx => by rw [hx, smul_zero])).int
  change T (∫ y, Torus.wave (-ξ) y • u y) = _
  rw [← T.integral_comp_comm hi]
  simp only [map_smul]
  rfl

lemma Nice.plancherel [FiniteDimensional ℂ E] (h : Nice u) :
    Integrable (fun ξ => ‖Axes.ft u ξ‖^2) ∧
    vol * ∫ ξ, ‖Axes.ft u ξ‖^2 = ∫ y, ‖u y‖^2 := by
  have := FiniteDimensional.complete ℂ E
  let b := stdOrthonormalBasis ℂ E
  let T := fun i => innerSL ℂ (b i)
  have he (x : E) : ‖x‖^2 = ∑ i, ‖T i x‖^2 := (b.sum_sq_norm_inner_right x).symm
  have hn (i) := h.comp_proj (T i)
  have hm (i) : MemLp ((T i) ∘ u) 2 volume :=
    (hn i).cont.memLp_of_hasCompactSupport (hn i).cp
  have hi (i) : Integrable (fun ξ => ‖Torus.ft ((T i) ∘ u) ξ‖^2) :=
    (Torus.memLp_ft (hn i).int (hm i)).integrable_norm_pow (by decide)
  have hi' (i) : Integrable (fun y => ‖T i (u y)‖^2) := (hn i).norm_sq.int
  simp only [he, h.ft_proj]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hi' i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Torus.plancherel_ft (hn i).int (hm i))

/-- One spatial window `h` and one parametrized frequency patch.
`χ` cuts the frequencies in parameter space; `w` includes a half
density to pay for change of variables from parameter `p` to
frequency `ξ p`. -/
structure Panel where
  h : Y → ℝ
  ξ : Y → Y
  χ : Y → ℝ
  w : Y → ℝ

namespace Panel
variable (P : Panel)

/-- Column at frequency `P.ξ p`. -/
def column (p y : Y) : ℂ :=
  P.w p * P.h y * Torus.wave (P.ξ p) y

def kernel := Kernel.family P.column

def cut (u : Y → E) (y : Y) : E := (P.h y : ℂ) • u y

/-- Full frequency coverage (where cutoff equals one). -/
def core : Set Y := P.ξ '' {p | P.χ p = 1}

/-- Possible energy missed by the patch. -/
def tail (u : Y → E) : ℝ :=
  vol ^ 2 * ∫ ξ, P.coreᶜ.indicator (fun z => ‖Axes.ft (P.cut u) z‖^2) ξ

structure Good : Prop where
  window : Nice P.h
  cutoff : Nice P.χ
  weight : Nice P.w
  le (p) : |P.χ p| ≤ 1
  jac (p) : P.w p ^ 2 = P.χ p ^ 2 * |(fderiv ℝ P.ξ p).det|
  diff (p) : p ∈ tsupport P.χ → DifferentiableAt ℝ P.ξ p
  inj : Set.InjOn P.ξ (tsupport P.χ)

namespace Good
variable {P} (hp : P.Good)
include hp

lemma cut_nice (hu : Nice u) : Nice (P.cut u) :=
  hu.of ((Complex.continuous_ofReal.comp hp.window.cont).smul hu.cont)
    (fun _ hy => by rw [cut, hy, smul_zero])

lemma zero_weight {p} (h : p ∉ tsupport P.χ) : P.w p = 0 := by
  have e := hp.jac p
  rw [image_eq_zero_of_notMem_tsupport h, zero_pow (by decide), zero_mul] at e
  exact sq_eq_zero_iff.mp e

lemma joint : Nice (Function.uncurry P.column) := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 ∈ tsupport P.χ
    · have hc : ContinuousAt (fun q : Phase => (P.ξ q.1, q.2)) z :=
        ((hp.diff _ hz).continuousAt.comp continuous_fst.continuousAt).prodMk
          continuous_snd.continuousAt
      have hw := wave_cont.continuousAt.comp hc
      exact ((Complex.continuous_ofReal.comp (hp.weight.cont.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (hp.window.cont.comp continuous_snd))).continuousAt.mul hw
    · refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
      exact (continuous_fst.continuousAt.eventually
        ((isClosed_tsupport _).isOpen_compl.eventually_mem hz)).mono
        (fun _ hx => by rw [Function.uncurry_apply_pair, column, hp.zero_weight hx,
          Complex.ofReal_zero, zero_mul, zero_mul])
  · apply HasCompactSupport.of_support_subset_isCompact
      (hp.weight.cp.isCompact.prod hp.window.cp.isCompact)
    intro z hz
    obtain ⟨hw, hh⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hz).1
    exact ⟨subset_tsupport P.w (by exact_mod_cast hw),
      subset_tsupport P.h (by exact_mod_cast hh)⟩

lemma kernel_good : Kernel.Good P.kernel := Kernel.family_good hp.joint

omit hp in
lemma proj_column (u : Y → E) (p) :
    Kernel.proj (P.column p) u =
      (vol : ℂ) • (P.w p : ℂ) • Axes.ft (P.cut u) (P.ξ p) := by
  unfold Kernel.proj
  change _ = _ • _ • ∫ y, Torus.wave (-P.ξ p) y • P.cut u y
  congr 1
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [column, map_mul, Complex.conj_ofReal, Torus.conj_wave, cut, smul_smul]
  rw [mul_assoc, mul_comm (P.h y : ℂ)]

lemma proj_nice (hu : Nice u) : Nice (fun p => Kernel.proj (P.column p) u) := by
  have hn : Nice (fun z : Phase => conj (P.column z.1 z.2) • u z.2) :=
    hp.joint.of ((Complex.continuous_conj.comp hp.joint.cont).smul
      (hu.cont.comp continuous_snd))
      (fun z hz => by
        change P.column z.1 z.2 = 0 at hz
        rw [hz, map_zero, zero_smul])
  exact hn.marginal.smul_const _

lemma norm_proj (u : Y → E) (p) :
    ‖Kernel.proj (P.column p) u‖^2 = P.χ p ^ 2 *
      (|(fderiv ℝ P.ξ p).det| * (vol ^ 2 * ‖Axes.ft (P.cut u) (P.ξ p)‖^2)) := by
  rw [proj_column, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hp.jac]
  ring

variable [FiniteDimensional ℂ E]

/-- The frame energy is between the spatial-window energy minus
the tail, and the full spatial-window energy. -/
lemma sandwich (hu : Nice u) :
    Kernel.quad P.kernel u ≤ Ltwo (P.cut u) ^ 2 ∧
    Ltwo (P.cut u) ^ 2 ≤ Kernel.quad P.kernel u + P.tail u := by
  have := FiniteDimensional.complete ℂ E
  rw [kernel, Kernel.quad_family hp.joint hu]
  let f (ξ) := vol ^ 2 * ‖Axes.ft (P.cut u) ξ‖^2
  have fp (ξ) : 0 ≤ f ξ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨hf0, he0⟩ := (hp.cut_nice hu).plancherel
  have hf : Integrable f := hf0.const_mul _
  have he : Ltwo (P.cut u) ^ 2 = ∫ ξ, f ξ := by
    rw [Ltwo_sq, ← he0]
    unfold f
    rw [integral_const_mul, sq vol, mul_assoc]
  rw [he]
  -- Compare integrals via the frequency parametrization.
  have pi := (hp.proj_nice hu).norm_sq.int (μ := volume)
  let s := tsupport P.χ
  have sm : MeasurableSet s := hp.cutoff.cp.isCompact.measurableSet
  have hd (t) (ht : t ⊆ s) (p) (h : p ∈ t) :
      HasFDerivWithinAt P.ξ (fderiv ℝ P.ξ p) t p :=
    (hp.diff p (ht h)).hasFDerivAt.hasFDerivWithinAt
  constructor
  · -- Upper bound: change variables on cutoff support (|χ| ≤ 1).
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (fun p h => by
      rw [hp.norm_proj, image_eq_zero_of_notMem_tsupport h, zero_pow (by decide), zero_mul])]
    refine le_trans ?_ (setIntegral_le_integral (s := P.ξ '' s) hf (.of_forall fp))
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume sm (hd _ le_rfl) hp.inj]
    apply setIntegral_mono_on pi.integrableOn _ sm
    · intro p _
      rw [hp.norm_proj, smul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (fp _))
        (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hp.le p) 2)
    · exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume sm
        (hd _ le_rfl) hp.inj f).mp hf.integrableOn
  · -- Lower bound: change variables where χ = 1.
    let t := {p | P.χ p = 1}
    have tm : MeasurableSet t := (isClosed_eq hp.cutoff.cont continuous_const).measurableSet
    have ts : t ⊆ s := fun _ h => subset_tsupport P.χ (ne_zero_of_eq_one h)
    have cm : MeasurableSet P.core :=
      measurable_image_of_fderivWithin tm (hd _ ts) (hp.inj.mono ts)
    rw [← integral_add_compl cm hf, tail, integral_indicator cm.compl, ← integral_const_mul]
    refine add_le_add ?_ le_rfl
    rw [core, integral_image_eq_integral_abs_det_fderiv_smul volume tm
      (hd _ ts) (hp.inj.mono ts)]
    refine le_trans ?_ (setIntegral_le_integral (s := t) pi (.of_forall fun _ => sq_nonneg _))
    refine (setIntegral_congr_fun tm (fun p h => ?_)).le
    rw [hp.norm_proj, show P.χ p = 1 from h, one_pow, one_mul, smul_eq_mul]

end Good
end Panel

/-! ## Model and sharp bounds

Here is how the last ingredients come together. Given a suitable cutoff
on the phase patch and auxiliary spatial windows (`Model`), we build:

* Scalar model columns: phase times cutoff, half-density and
  transported tile bump. `U` has these columns (scalar multiples
  of identity) on active tiles. Using all model tiles instead gives
  frame kernel `modelKernel`.
* `positiveKernel`: a sum of panels' kernels, freezing output position
  in each window to compute output frequency and weight.

By `sandwich` and the window partition bounds in `Good`, the
positive energy never exceeds `‖u‖²`; it recovers
`‖u‖²` up to missed tails where the windows cover. Assuming `Good`
(in particular a small difference of kernels), we conclude:

* `bound`: sharp upper bound for `U` (model kernel includes its energy).
* `lower`: `U* u` also recovers `‖u‖`, up to small relative error and
  missed energy (now including inactive tiles).
* `gain`: perturb the latter inequality to get a small residual for
  `B` near `U`.

`Kernel.lean` checks `Good` at the desired scales, `Solution.lean`
does the operator perturbation theory for actual columns and handles
the missed energies microlocally.
-/

/-- Cutoffs and auxiliary grid used in the positive comparison. -/
structure Model (C : Chart) where
  /-- Core cutoff. -/
  χ : Phase → ℝ
  /-- Large spatial scale for window partition. -/
  R : ℝ
  windows : Grid 3
  /-- Large finite frequency set covering active tiles. -/
  freqs : Finset (Torus.Z 3)

namespace Model

variable {C : Chart} (m : Model C)

/-- Density weight. -/
def w (q : Phase) : ℝ :=
  m.χ q * √|(C.hess q).det|

/-- Tile amplitude weight. -/
def wt (c : C.grid.Cell) (q : Phase) : ℝ :=
  m.w q * C.grid.bump c (C.left q).1

lemma wt_eq (c : C.grid.Cell) (q : Phase) :
    m.wt c q = m.χ q * C.weight c q :=
  mul_assoc ..

/-- Full set over the frequency patch. -/
def tiles : Finset C.Tile := Finset.univ ×ˢ m.freqs

/-- Model column. -/
def col (t : C.Tile) (y : Y) : ℂ :=
  C.osc (y, C.p t) * m.wt t.1 (y, C.p t)

def modelKernel (z : Phase) : ℂ :=
  ∑ t ∈ m.tiles, Kernel.rankOne (m.col t) z

abbrev Cell := m.windows.Cell

def center (c : m.Cell) : Y := m.R • m.windows.center c

def panel (c : m.Cell) : Panel where
  h y := m.windows.bump c (m.R⁻¹ • y)
  ξ p := C.M • (C.right (m.center c, p)).2
  χ p := m.χ (m.center c, p)
  w p := √(C.M ^ 3) * m.w (m.center c, p)

def positiveKernel (z : Phase) : ℂ :=
  ∑ c : m.Cell, (m.panel c).kernel z

/-- Possible energy missed: tail of the positive model plus inactive
columns of the full model. -/
def missed (u : Y → E) : ℝ :=
  (∑ c : m.Cell, (m.panel c).tail u) +
  ∑ t ∈ m.tiles \ C.tiles, ‖Kernel.proj (m.col t) u‖^2

variable (E) in
def U : C.Cols E E := C.scalar E m.col

/-- Comparison hypotheses. -/
structure Good (δ : ℝ) : Prop where
  col (t) : Nice (m.col t)
  cover : C.tiles ⊆ m.tiles
  panel (c) : (m.panel c).Good
  window_le (y) : ∑ c, ((m.panel c).h y) ^ 2 ≤ 1
  window_eq (y) : ‖y‖ ≤ m.R → ∑ c, ((m.panel c).h y) ^ 2 = 1
  nonneg : 0 ≤ δ
  row (x) : ∫ y, ‖m.modelKernel (x, y) - m.positiveKernel (x, y)‖ ≤ δ / vol

namespace Good
variable {m} {δ : ℝ} (h : m.Good δ)
include h

lemma regular : C.Regular (m.U E) :=
  C.regular_scalar fun _ _ => h.col _

lemma compare (hu : Nice u) :
    |Kernel.quad m.modelKernel u - Kernel.quad m.positiveKernel u| ≤
      δ * Ltwo u ^ 2 := by
  have h1 : Kernel.Good m.modelKernel :=
    Kernel.sum _ (fun _ _ => Kernel.rankOne_good (h.col _))
  have h2 : Kernel.Good m.positiveKernel :=
    Kernel.sum _ (fun _ _ => (h.panel _).kernel_good)
  rw [← Kernel.quad_sub h1 h2 hu]
  refine (Kernel.quad_bound (h1.sub h2) hu h.row).trans ?_
  rw [mul_div_cancel₀ _ vol_pos.ne']

lemma window_energy (hu : Nice u) :
    ∑ c, Ltwo ((m.panel c).cut u) ^ 2 ≤ Ltwo u ^ 2 ∧
    ((∀ y, u y ≠ 0 → ‖y‖ ≤ m.R) →
      ∑ c, Ltwo ((m.panel c).cut u) ^ 2 = Ltwo u ^ 2) := by
  have hi (c) := ((h.panel c).cut_nice hu).norm_sq.int (μ := volume)
  have he (y : Y) :
      ∑ c, ‖(m.panel c).cut u y‖^2 =
      (∑ c, ((m.panel c).h y) ^ 2) * ‖u y‖^2 := by
    simp only [Panel.cut, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Finset.sum_mul]
  simp only [Ltwo_sq, ← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun c _ => hi c)]
  constructor
  · refine mul_le_mul_of_nonneg_left
      (integral_mono (integrable_finsetSum _ (fun _ _ => hi _)) hu.norm_sq.int ?_) vol_pos.le
    intro y
    simp only [he]
    exact mul_le_of_le_one_left (sq_nonneg _) (h.window_le _)
  · intro hs
    refine congrArg (vol * ·) (integral_congr_ae (.of_forall fun y => ?_))
    simp only [he]
    by_cases hy : u y = 0
    · simp [hy]
    · rw [h.window_eq _ (hs y hy), one_mul]

variable [FiniteDimensional ℂ E] [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
lemma model_energy (hu : Nice u) :
    Kernel.quad m.modelKernel u = C.size (C.test (m.U E) u) ^ 2 +
      ∑ t ∈ m.tiles \ C.tiles, ‖Kernel.proj (m.col t) u‖^2 := by
  unfold modelKernel U
  rw [Kernel.quad_sum _ (fun _ _ => Kernel.rankOne_good (h.col _)) hu, C.size_sq]
  simp only [Kernel.quad_rankOne (h.col _) hu]
  rw [← Finset.sum_sdiff h.cover, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun t ht => by
    rw [Chart.test_scalar (fun _ _ => h.col _) hu ht]

lemma bound : C.Bound (m.U E) (1 + δ) := by
  have dn := h.nonneg
  apply Chart.bound_of_test h.regular (by positivity)
  intro u hu
  have hp : Kernel.quad m.positiveKernel u ≤ Ltwo u ^ 2 := by
    unfold positiveKernel
    rw [Kernel.quad_sum _ (fun _ _ => (h.panel _).kernel_good) hu]
    exact (Finset.sum_le_sum (fun _ _ => ((h.panel _).sandwich hu).1)).trans
      (h.window_energy hu).1
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Ltwo_nonneg _))
  rw [mul_pow]
  calc
    _ ≤ Kernel.quad m.modelKernel u := by
      rw [h.model_energy hu]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ Ltwo u ^ 2 + δ * Ltwo u ^ 2 :=
      (sub_le_iff_le_add'.mp ((abs_le.mp (h.compare hu)).2)).trans (add_le_add hp le_rfl)
    _ ≤ _ := by
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (le_add_of_nonneg_right dn) (by decide)) (sq_nonneg _)

lemma lower (hu : Nice u) (hs : ∀ y, u y ≠ 0 → ‖y‖ ≤ m.R) :
    Ltwo u ^ 2 ≤ C.size (C.test (m.U E) u) ^ 2 + δ * Ltwo u ^ 2 + m.missed u := by
  have hp : Ltwo u ^ 2 ≤ Kernel.quad m.positiveKernel u + ∑ c, (m.panel c).tail u := by
    unfold positiveKernel
    rw [Kernel.quad_sum _ (fun _ _ => (h.panel _).kernel_good) hu,
      ← Finset.sum_add_distrib, ← (h.window_energy hu).2 hs]
    exact Finset.sum_le_sum fun _ _ => ((h.panel _).sandwich hu).2
  have hd := (abs_le.mp (h.compare hu)).1
  rw [h.model_energy hu] at hd
  unfold missed
  linarith only [hp, hd]

omit h in
private lemma gain_arith {e x y z r loss : ℝ} (he : δ ≤ e) (en : 0 ≤ e) (es : e ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (lower : x^2 ≤ z^2 + δ * x^2 + loss) (close : z ≤ y + e * x)
    (residual : r^2 ≤ x^2 - (2 - (1 + e)^2) * y^2)
    (small : y ≤ (1 + e) * x) (model : z ≤ (1 + δ) * x) :
    r^2 ≤ 17 * e * x^2 + loss := by
  have y' := small.trans (mul_le_mul_of_nonneg_right (show 1 + e ≤ 2 by linarith only [es]) hx)
  have z' := model.trans (mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith only [es, he]) hx)
  have h1 : (z - y) * (z + y) ≤ (e * x) * (4 * x) :=
    mul_le_mul (sub_le_iff_le_add'.mpr close) (by linarith only [y', z']) (by positivity)
      (by positivity)
  have h2 : (2 + e) * e * y^2 ≤ 3 * e * (2 * x)^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [es]) en)
      (pow_le_pow_left₀ hy y' _) (sq_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  linear_combination residual + lower + h1 + h2 + h3

/-- If the missed energy is negligible (a microlocal question), the first
correction gains half the power in the operator errors. Indeed `‖u‖²` is
bounded by `‖U* u‖²` plus errors (`lower`); replacing `U` by `B` here
only costs `O(e) ‖u‖²`. So in the residual bound (`Bound.residual`) the
main terms cancel. -/
lemma gain {B : C.Cols E E} {e : ℝ} (hb : C.Bound B (1 + e))
    (hd : C.Bound (m.U E - B) e) (he : δ ≤ e) (es : e ≤ 1)
    (hu : Nice u) (hs : ∀ y, u y ≠ 0 → ‖y‖ ≤ m.R) :
    Ltwo (C.iter B 1 u) ^ 2 ≤ 17 * e * Ltwo u ^ 2 + m.missed u := by
  refine gain_arith he hd.nonneg es (Ltwo_nonneg _) (C.size_nonneg _) (C.size_nonneg _)
    (h.lower hu hs) ?_ (hb.residual hu) (hb.test hu) (h.bound.test hu)
  rw [← add_sub_cancel B (m.U E), Chart.test_add]
  exact (C.size_add ..).trans (add_le_add le_rfl (hd.test hu))

end Good
end Model

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO
