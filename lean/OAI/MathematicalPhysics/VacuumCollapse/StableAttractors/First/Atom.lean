module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg -- internal
import Mathlib.MeasureTheory.Integral.IntervalAverage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import Mathlib.Topology.Semicontinuity.Basic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional -- internal
import Mathlib.Analysis.InnerProductSpace.OfNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import Mathlib.MeasureTheory.Integral.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace -- internal
import Mathlib.Analysis.Fourier.AddCircle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCompactDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Temporal atoms

Analysis/synthesis by pure log-scale modes for low-frequency corrections in
[V] C2–4. The key point is control uniform in the period length k. There
are O(k) atoms but only boundedly many per frequency; orthogonality
across frequencies yields square-sum estimates.

* `Choir`: a finite library of atom templates.
* Uniform bounds: `synthesis`, `obs_bound`, `lift_bound`, `proj_bound`.
* `detection`: constructing a sufficiently rich choir.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Atom

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology
set_option autoImplicit false

public section
noncomputable section

open Solve

/-- A finite library of mode families, continuous in frequency in strip norms.

`Bool` convention: false=real, true=imaginary. Positive sign in complex phase. -/
structure Choir where
  size : ℕ
  band : ℕ
  note : Fin size → ℝ → Bool → Met
  symm (i ω z) : (note i ω z).Symm
  reg (i ω z) : Gear.C ⊤ (note i ω z)
  mode (i ω) : Gear.Mode ω (note i ω false) (note i ω true)
  cont (i ω z) (m : ℤ) (s : ℝ) :
    Tendsto (fun t => Gear.strip m s (note i t z - note i ω z)) (𝓝 ω) (𝓝 0)

namespace Choir

variable (A : Choir)

@[expose] public section defs

/-- A row: family index and harmonic number (≤ band × period). -/
abbrev Row (k : ℕ) := Fin A.size × Fin (A.band * k + 1)
abbrev Index (k : ℕ) := A.Row k × Bool

def freq (k : ℕ) (r : A.Row k) : ℝ :=
  2 * Real.pi * r.2.val / (k * Real.log 2)

/-- Atoms: a voice (real symmetric tensor field) per row and part. -/
def voice (k : ℕ) (j : A.Index k) : Met :=
  A.note j.1.1 (A.freq k j.1) j.2

/-- Analysis by pairing, normalized per unit time. -/
def coeff (k : ℕ) (j : A.Index k) : Met →ₗ[ℝ] ℝ :=
  (k : ℝ)⁻¹ • pairLin k (A.voice k j)

/-- Quadratic cost of coefficients. See `pair_proj`. -/
def obs (k : ℕ) (f : Met) : ℝ :=
  k * ∑ j, (A.coeff k j f) ^ 2

variable {F : Type} [AddCommGroup F] [Module ℝ F]

/-- Lift: synthesize from coefficients using arbitrary profiles `u`. -/
def lift (k : ℕ) (u : A.Index k → F) : Met →ₗ[ℝ] F :=
  ∑ j, (A.coeff k j).smulRight (u j)

/-- Positive lift using the atoms themselves (not necessarily a projection!). -/
def proj (k : ℕ) : Met →ₗ[ℝ] Met :=
  A.lift k (A.voice k)

/-- Modewise response hypothesis for synthesis. -/
def Tunes [Gear F] (k : ℕ) (u : A.Index k → F) : Prop :=
  ∀ r, Gear.Mode (A.freq k r) (u (r, false)) (u (r, true))

end defs

variable {k : ℕ} {s t : ℝ} {f : Met}
open Real

lemma bounded_freq :
    ∃ C : ℝ, ∀ ⦃k⦄ (r : A.Row k), |A.freq k r| ≤ C := /-impl-/ by
  refine ⟨2 * π * A.band / log 2, fun k r => ?_⟩
  rw [freq, abs_of_nonneg (by positivity)]
  rcases k.eq_zero_or_pos with e | h
  · subst k; rw [Nat.cast_zero, zero_mul, div_zero]; positivity
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2 * π * (A.band * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ r.2.isLt) (by positivity)
      _ = _ := by field_simp

lemma tunes_voice (k : ℕ) : A.Tunes k (A.voice k) := /-impl-/ by
  exact fun _ => A.mode _ _

section
variable {F : Type} [AddCommGroup F] [Module ℝ F] [Gear F] {u : A.Index k → F}

lemma periodic (hk : 0 < k) (hu : A.Tunes k u) (j : A.Index k) :
    Gear.Periodic k (u j) := /-impl-/ by
  rcases j with ⟨r, z⟩
  have e : A.freq k r * log (2 ^ k) = r.2.val * (2 * π) := by
    rw [freq, log_pow]
    field_simp
  have h := hu r _ (pow_pos (by norm_num : (0 : ℝ)<2) k)
  have hs : sin (r.2.val * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 r.2.val
  rw [e, Real.cos_nat_mul_two_pi, hs] at h
  simp only [one_smul, zero_smul, sub_zero, zero_add] at h
  cases z
  · exact h.1
  · exact h.2
end

lemma test_voice (hk : 0 < k) (j : A.Index k) : Test k (A.voice k j) := /-impl-/ by
  exact fun s => ⟨A.symm _ _ _, (A.reg _ _ _).has_top (A.periodic hk (A.tunes_voice _) _)⟩

-- begin internal

private theorem uniform_pos {ι : Type} [Finite ι] (u : ι → ℝ) :
    ∃ C > (0 : ℝ), ∀ i, u i ≤ C := by
  obtain ⟨c, hc⟩ := (Set.finite_range u).bddAbove
  exact ⟨max c 1, by positivity, fun i => (hc ⟨i, rfl⟩).trans (le_max_left ..)⟩

-- end internal

lemma strip_voice_bound (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ (k : ℕ) (j : A.Index k),
      Gear.strip 0 s (A.voice k j) ≤ C := /-impl-/ by
  obtain ⟨R, hR⟩ := A.bounded_freq
  have H (v : Fin A.size × Bool) :
      BddAbove ((fun t => Gear.strip 0 s (A.note v.1 t v.2)) '' Icc (-R) R) := by
    rcases v with ⟨i, z⟩
    let g t := A.note i t z
    have hg (t) : Gear.Has 0 s (g t) := (A.reg ..).has_top (Gear.periodic_zero_length _)
    refine UpperSemicontinuousOn.bddAbove_of_isCompact isCompact_Icc
      (UpperSemicontinuous.upperSemicontinuousOn ?_ _)
    intro x a ha
    filter_upwards [(A.cont i x z 0 s).eventually (gt_mem_nhds (sub_pos.mpr ha))] with y hy
    have h := ((hg y).sub (hg x)).strip_add (hg x) 0
    rw [sub_add_cancel] at h
    exact lt_of_le_of_lt h (lt_sub_iff_add_lt.mp hy)
  choose b hb using H
  obtain ⟨C, hc, h⟩ := uniform_pos b
  exact ⟨C, hc, fun k j => le_trans (hb (j.1.1, j.2) ⟨_, abs_le.mp (hR j.1), rfl⟩) (h _)⟩

variable {F : Type} [AddCommGroup F] [Module ℝ F]

lemma lift_apply (u : A.Index k → F) (f : Met) :
    A.lift k u f = ∑ j, A.coeff k j f • u j := /-impl-/ by
  rw [lift, LinearMap.sum_apply]; rfl

variable [Gear F] {u : A.Index k → F} [Gear.Lawful F]

-- begin internal

open scoped RealInnerProductSpace

/-! ## Orthogonality up to constants

Average over a sufficiently fine finite subgroup of the period circle.
In the scalar case the norm is Hilbertian; its average (of squares)
is uniformly equivalent (boundedness of dilations). The symmetric
shift `T+T⁻¹` has the modes as eigenfunctions with eigenvalues distinct
across frequencies; it's self-adjoint for the averaged inner product.
That gives the needed square-sum gain (`Packet`). Then extend by finite
dimensionality.
-/

private theorem cyclic {I H : Type} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {b : I → ℝ} (hb : Function.Injective b)
    (u : I → ℤ → H) (hp : ∀ i, Function.Periodic (u i) N)
    (he : ∀ i j, u i (j + 1) + u i (j + -1) = b i • u i j) :
    ∑ j ∈ Finset.range N, ‖∑ i, u i j‖^2 =
      ∑ i, ∑ j ∈ Finset.range N, ‖u i j‖^2 := by
  have shift (i k) (d : ℤ) :
      ∑ j ∈ Finset.range N, ⟪u i (j + d), u k j⟫ =
        ∑ j ∈ Finset.range N, ⟪u i j, u k (j + -d)⟫ := by
    simpa using DSS.period_sum_shift (a := fun j => ⟪u i j, u k (j + -d)⟫)
      (k := N) (fun j => by beta_reduce; rw [hp i, add_right_comm, hp k]) d
  have diag (i k) :
      b i * (∑ j ∈ Finset.range N, ⟪u i j, u k j⟫) =
      b k * (∑ j ∈ Finset.range N, ⟪u i j, u k j⟫) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    conv_lhs => simp only [← real_inner_smul_left, ← he, inner_add_left, Finset.sum_add_distrib]
    conv_rhs => simp only [← real_inner_smul_right, ← he, inner_add_right, Finset.sum_add_distrib]
    rw [shift, shift i k (-1), neg_neg, add_comm]
  simp only [← real_inner_self_eq_norm_sq, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro k _ h
  exact Classical.byContradiction fun ne => h (hb (mul_right_cancel₀ ne (diag i k).symm))

open Gear (scale scaleLinear)
open Gear.Lawful

/-- The square-sum estimate for eigenfields with distinct eigenvalues. -/
private def Packet (F : Type) [Gear F] [AddCommGroup F] [Module ℝ F] (s C : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {N k : ℕ} {a : ℝ} {b r : I → ℝ} {u : I → F},
    0 < k → 0 < N → 0 < a → a ^ N = 2 ^ k → Function.Injective b →
    (∀ i, scale a (u i) + scale a⁻¹ (u i) = b i • u i) →
    (∀ i, Gear.Bd k s (u i) (r i)) →
    Gear.Bd k s (∑ i, u i) (C * √(∑ i, (r i) ^ 2))

private theorem scalar (d : ℕ) (s : ℝ) :
    ∃ C > (0 : ℝ), Packet (X d → ℝ) s C := by
  obtain ⟨D, hD, h⟩ := Gear.bd_scale (X d → ℝ) s
  refine ⟨D * D, by positivity, ?_⟩
  intro I _ N k a b r u hk hN ha haN hb he hu
  let S := DSS.raw d ℝ k s
  have : S.Sep := DSS.raw_sep _ _ hk
  let : InnerProductSpace ℝ S.El := InnerProductSpace.ofNorm ℝ fun x y => by
    simp only [← sq]
    exact x.has.2.parallelogram y.has.2
  let v (i) (j : ℤ) : S.El := ⟨scale (a ^ j) (u i), (hu i).has.scale (by positivity)⟩
  have vp (i) : Function.Periodic (v i) N := by
    intro j; apply S.injective
    change scale (a^_) _ = scale _ _
    rw [add_comm, zpow_add₀ ha.ne', zpow_natCast, haN, ← scale_scale]
    exact congrArg _ (hu i).has.periodic
  have ve (i j) : v i (j + 1) + v i (j + -1) = b i • v i j := by
    apply S.injective
    change scale (a^_) _ + scale (a^_) _ = _ • scale _ _
    rw [add_comm j, add_comm j, zpow_add₀ ha.ne', zpow_add₀ ha.ne', zpow_neg, zpow_one,
      ← scale_scale, ← scale_scale, ← scale_add, he, scale_smul]
  -- One rotation with at least the hoped-for gain. Then rotate back.
  have good : ∃ j : ℤ, ‖∑ i, v i j‖^2 ≤ ∑ i, ‖v i j‖^2 := by
    by_contra! hf
    apply (cyclic hb v vp ve).symm.not_lt
    rw [Finset.sum_comm]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne') fun _ _ => hf _
  obtain ⟨j, hj⟩ := good
  let w := ∑ i, v i j
  have hw : Gear.Bd k s w.val (D * √(∑ i, r i ^ 2)) := by
    refine ⟨w.has, le_of_sq_le_sq (hj.trans ?_) (by positivity)⟩
    rw [mul_pow, sq_sqrt (by positivity), Finset.mul_sum]
    apply Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h (hu i) (by positivity : 0 < a ^ j)).le _
  have e : w.val = scale (a ^ j) (∑ i, u i) := by
    change S.valLinear (∑ i, v i j) = scaleLinear _ (∑ i, u i)
    rw [map_sum, map_sum]
    rfl
  rw [e] at hw
  have res := h hw (by positivity : 0 < (a ^ j)⁻¹)
  rwa [scale_scale, mul_inv_cancel₀ (by positivity), scale_one, ← mul_assoc] at res

section
variable {d : ℕ} {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private theorem post {u : X d → E} {r : ℝ} (L : E →L[ℝ] G) (h : Gear.Bd k s u r) :
    Gear.Bd k s (fun x => L (u x)) (‖L‖ * r) := by
  obtain ⟨⟨e, hh⟩, le⟩ := h
  have res := (show DSS.Bd k s u r from ⟨hh, le⟩).clm L
  exact ⟨⟨by simp only [e, map_zero], res.has⟩, res.le⟩

variable (d E) in
private theorem vector (s : ℝ) :
    ∃ C > (0 : ℝ), Packet (X d → E) s C := by
  obtain ⟨D, hD, h⟩ := scalar d s
  let B := Module.finBasis ℝ E
  let L j := (B.coord j).toContinuousLinearMap
  let R j := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B j)
  refine ⟨(∑ j, ‖R j‖ * D * ‖L j‖) + 1, by positivity, ?_⟩
  intro I _ N k a b r u hk hN ha haN hb he hu
  have comp (j) : Gear.Bd k s (fun x => L j ((∑ i, u i) x)) (D * ‖L j‖ * √(∑ i, r i ^ 2)) := by
    simp only [Finset.sum_apply, map_sum, ← Finset.sum_fn]
    refine (h hk hN ha haN hb ?_ (fun i => post _ (hu i))).mono ?_
    · intro i; ext x
      have e := congrArg (L j) (congrFun (he i) x)
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul] at e
      exact e
    · simp_rw [mul_pow, ← Finset.mul_sum]
      rw [sqrt_mul (by positivity), sqrt_sq (by positivity), mul_assoc]
  have e : ∑ i, u i = ∑ j, fun x => R j (L j ((∑ i, u i) x)) := by
    ext x
    rw [Finset.sum_apply (g := fun j x => R j (L j ((∑ i, u i) x)))]
    exact (B.sum_repr _).symm
  rw [e]
  refine (Gear.bd_sum fun j _ => post (R j) (comp j)).mono ?_
  rw [add_mul, Finset.sum_mul]
  apply le_add_of_le_of_nonneg _ (by positivity)
  simp only [mul_assoc, le_refl]

end

variable (F) in
private theorem packet (s : ℝ) : ∃ C > (0 : ℝ), Packet F s C := by
  choose D hd h using fun i : Tap F => vector (ch i).d (ch i).E s
  obtain ⟨C, hc, hle⟩ := uniform_pos D
  refine ⟨C, hc, ?_⟩
  intro I _ N k a b r u hk hN ha haN hb he hu
  refine Gear.bd_iff.mpr ⟨Gear.rep_sum fun i _ => (hu i).rep, fun j => ?_⟩
  have ht (i) : Gear.Bd k s (Gear.tap j (u i)) (r i) :=
    ⟨⟨origin (hu i).rep j, ((hu i).tap j).has⟩, ((hu i).tap j).le⟩
  have he' (i) : scale a ((ch j).val (u i)) + scale a⁻¹ ((ch j).val (u i)) =
      b i • (ch j).val (u i) := by
    rw [← scale_ch _ ha, ← scale_ch _ (inv_pos.mpr ha), ← map_add, he, map_smul]
  have res := h j hk hN ha haN hb he' ht
  rw [map_sum]
  exact ⟨res.1.2, res.2.trans (mul_le_mul_of_nonneg_right (hle _) (by positivity))⟩

/-! ### Applying the packet estimate -/

private lemma profile {M : ℝ} (hu : A.Tunes k u)
    (hh : ∀ j, Gear.Has k s (u j)) (hM : ∀ j, Gear.strip 0 s (u j) ≤ M) (j : A.Index k) :
    Gear.Bd k s (u j) (√k * (2 * |M|)) := by
  apply Gear.Ub.bd _ (hh j).periodic
  apply ((hh j).ub_iff_strip _).mpr
  intro i
  rcases j with ⟨r, z⟩
  obtain ⟨a, b⟩ := (hu r).strip_le (hh _) (hh _) i 0
  rw [two_mul]
  have h (j) := (hM j).trans (le_abs_self M)
  cases z
  · exact a.trans (add_le_add (h _) (h _))
  · exact b.trans (add_le_add (h _) (h _))

-- Choose finite subgroup: enough samples to tell the frequencies apart.

private theorem grid (hk : 0 < k) :
    ∃ N : ℕ, ∃ a : ℝ, 0 < N ∧ 0 < a ∧ a ^ N = 2 ^ k ∧
      ∀ i, Function.Injective (fun n => 2 * cos (A.freq k (i, n) * log a)) := by
  let N := 2 * (A.band * k + 1)
  have hN : 0 < N := by unfold N; positivity
  refine ⟨N, exp (k * log 2 / N), hN, exp_pos _, ?_, fun i => ?_⟩
  · rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity), exp_nat_mul, exp_log (by norm_num)]
  simp only [log_exp]
  set r := k * log 2 / (N : ℝ)
  have e (n) : A.freq k (i, n) * r = 2 * π * n.val / N := by
    rw [freq]; unfold r; field_simp
  simp only [e]
  have mem (n : Fin (A.band * k + 1)) : 2 * π * n.val / N ∈ Icc 0 π := by
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left 2 n.isLt.le) pi_pos.le
  intro n m h
  have eq := injOn_cos (mem n) (mem m) (mul_left_cancel₀ (by norm_num) h)
  field_simp at eq
  exact Fin.ext (by exact_mod_cast eq)

private theorem eigen (hu : A.Tunes k u) {a : ℝ} (ha : 0 < a) (j : A.Index k) (c : ℝ) :
    scale a (c • u j) + scale a⁻¹ (c • u j) =
      (2 * cos (A.freq k j.1 * log a)) • c • u j := by
  rw [scale_smul, scale_smul]
  rcases j with ⟨r, _|_⟩
  · rw [(hu r _ ha).1, (hu r _ (inv_pos.mpr ha)).1, log_inv, mul_neg, cos_neg, sin_neg]; module
  · rw [(hu r _ ha).2, (hu r _ (inv_pos.mpr ha)).2, log_inv, mul_neg, cos_neg, sin_neg]; module

-- end internal

variable (F) in
/-- Synthesis estimate using just one annulus bound per mode. -/
lemma synthesis (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃u : A.Index k → F⦄ ⦃M : ℝ⦄,
      0 < k → A.Tunes k u →
      (∀ j, Gear.Has k s (u j)) → (∀ j, Gear.strip 0 s (u j) ≤ M) →
      ∀ c : A.Index k → ℝ,
        Gear.Bd k s (∑ j, c j • u j) (C * |M| * √(k * ∑ j, (c j) ^ 2)) := /-impl-/ by
  obtain ⟨C, hc, h⟩ := packet F s
  -- Split by family i and part z. Each block is a packet; then just
  -- sum across blocks.
  refine ⟨A.size * (2 * (C * 2)) + 1, by positivity, fun k u M hk hu hh hM c => ?_⟩
  obtain ⟨N, a, hN, ha, e, hi⟩ := A.grid hk
  let f j := c j • u j
  let T := √(k * ∑ j, (c j) ^ 2)
  have block (i z) : Gear.Bd k s (∑ n, f ((i, n), z)) ((C * 2) * |M| * T) := by
    refine (h hk hN ha e (hi i) (fun n => A.eigen hu ha ((i, n), z) (c ((i, n), z)))
      (fun n => (A.profile hu hh hM ((i, n), z)).smul (c ((i, n), z)))).mono ?_
    have hs : ∑ n, c ((i, n), z) ^ 2 ≤ ∑ j, c j ^ 2 := by
      let l : _ ↪ A.Index k :=
        ⟨fun n => ((i, n), z), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩
      simpa only [Finset.sum_map] using!
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => c j ^ 2)
          (Finset.subset_univ (Finset.univ.map l)) (by intros; positivity)
    set m := √k * (2 * |M|)
    have hm : 0 ≤ m := by unfold m; positivity
    simp_rw [mul_pow _ m, sq_abs, ← Finset.sum_mul]
    rw [sqrt_mul' _ (sq_nonneg m), sqrt_sq hm]
    calc
      _ ≤ C * (√(∑ j, c j ^ 2) * m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hs) hm) hc.le
      _ = _ := by unfold T m; rw [sqrt_mul (by positivity)]; ring
  change Gear.Bd k s (∑ j, f j) (_ * T)
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type]
  refine (Gear.bd_sum fun z _ => Gear.bd_sum fun i _ => block i z).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [add_mul, add_mul]
  apply le_add_of_le_of_nonneg (le_of_eq (by ring))
  unfold T; positivity

/-! ## Analysis by duality -/

lemma test_proj (hk : 0 < k) (f : Met) : Test k (A.proj k f) := /-impl-/ by
  intro s
  rw [proj, lift_apply]
  refine ⟨?_, Gear.has_sum fun j _ => (A.test_voice hk j s).2.smul _⟩
  intro x l m
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [(A.test_voice hk j s).1 x l m]

lemma pair_proj (hk : 0 < k) (hf : Gear.Has k s f) :
    pair k f (A.proj k f) = A.obs k f := /-impl-/ by
  rw [← pairLin_eq hf (A.test_proj hk f s).2, proj, lift_apply, map_sum, obs, Finset.mul_sum]
  apply Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, pairLin_comm k f, coeff, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [sq, mul_left_comm (k : ℝ), mul_inv_cancel_left₀ (by positivity)]

-- begin internal

private theorem obs_nonneg (k : ℕ) (f : Met) : 0 ≤ A.obs k f := by unfold obs; positivity

private theorem sqrt_obs_bound (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k f⦄, 0 < k → Gear.Has k s f → √(A.obs k f) ≤ C * Mn k s f := by
  obtain ⟨D, hd, b⟩ := pair_bound s
  obtain ⟨C, hc, S⟩ := A.synthesis Met (-s)
  obtain ⟨M, hm, strip⟩ := A.strip_voice_bound (-s)
  refine ⟨D * C * |M|, by positivity, fun k f hk hf => ?_⟩
  have h0 : 0 ≤ Mn k s f := Gear.norm_nonneg ..
  have p : Gear.Bd k (-s) (A.proj k f) (C * |M| * √(A.obs k f)) := by
    rw [proj, lift_apply]
    exact S hk (A.tunes_voice _) (fun j => (A.test_voice hk j _).2) (strip k) _
  rcases (A.obs_nonneg k f).eq_or_lt with e | h
  · rw [← e, sqrt_zero]; positivity
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr h)
  rw [← sq, sq_sqrt h.le]
  have le := (le_abs_self _).trans (b hf p.has)
  rw [A.pair_proj hk hf] at le
  exact le.trans ((mul_le_mul_of_nonneg_left p.le (by positivity)).trans (le_of_eq (by ring)))

-- end internal

lemma obs_bound (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k f⦄, 0 < k → Gear.Has k s f →
      A.obs k f ≤ C * Mn k s f ^ 2 := /-impl-/ by
  obtain ⟨C, hc, h⟩ := A.sqrt_obs_bound s
  refine ⟨C ^ 2, by positivity, fun k f hk hf => ?_⟩
  rw [← mul_pow]
  exact (sq_sqrt (A.obs_nonneg k f)).symm.le.trans (pow_le_pow_left₀ (by positivity) (h hk hf) _)

variable (F) in
lemma lift_bound (s t : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃u : A.Index k → F⦄ ⦃M : ℝ⦄,
      0 < k → A.Tunes k u →
      (∀ j, Gear.Has k t (u j)) → (∀ j, Gear.strip 0 t (u j) ≤ M) →
      ∀ ⦃f⦄, Gear.Has k s f →
        Gear.Bd k t (A.lift k u f) (C * |M| * Mn k s f) := /-impl-/ by
  obtain ⟨C, hc, h⟩ := A.synthesis F t
  obtain ⟨D, hd, b⟩ := A.sqrt_obs_bound s
  refine ⟨C * D, by positivity, fun k u M hk hu hh hM f hf => ?_⟩
  rw [lift_apply]
  exact (h hk hu hh hM _).mono ((mul_le_mul_of_nonneg_left (b hk hf)
    (show 0 ≤ C * |M| by positivity)).trans (le_of_eq (by ring)))

lemma lift_scale (hk : 0 < k) (hu : A.Tunes k u) (hf : Gear.Has k s f)
    {a : ℝ} (ha : 0 < a) :
    A.lift k u (Gear.scale a f) = Gear.scale a (A.lift k u f) := /-impl-/ by
  have pc (j) : A.coeff k j (scale a f) =
      (k : ℝ)⁻¹ • pairLin k (scale a⁻¹ (A.voice k j)) f := by
    have hv := (A.test_voice hk j s).2
    have hi := inv_pos.mpr ha
    rw [coeff, LinearMap.smul_apply, pairLin_eq hv (hf.scale ha), pairLin_eq (hv.scale hi) hf,
      ← pair_scale (hv.scale hi) hf ha, scale_scale, inv_mul_cancel₀ ha.ne', scale_one]
  rw [lift_apply, lift_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  change _ = scaleLinear _ _
  rw [map_sum]
  apply Finset.sum_congr rfl fun r _ => ?_
  change _ = scale _ _
  obtain ⟨u₀, u₁⟩ := hu r _ ha
  obtain ⟨v₀, v₁⟩ := A.tunes_voice k r _ (inv_pos.mpr ha)
  rw [Fintype.sum_bool, Fintype.sum_bool, scale_add, scale_smul, scale_smul, u₀, u₁, pc, pc, v₀, v₁]
  simp only [log_inv, mul_neg, sin_neg, cos_neg, map_smul, map_sub, map_add,
    coeff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  module

lemma proj_bound (s t : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k f⦄, 0 < k → Gear.Has k s f →
      Gear.Bd k t (A.proj k f) (C * Mn k s f) := /-impl-/ by
  obtain ⟨C, hc, h⟩ := A.lift_bound Met s t
  obtain ⟨M, hm, b⟩ := A.strip_voice_bound t
  exact ⟨C * |M|, by positivity, fun k f hk hf =>
    h hk (A.tunes_voice _) (fun j => (A.test_voice hk j _).2) (b k) hf⟩

end Choir

end
end

noncomputable section

open Solve

-- begin internal

open Real DSS MeasureTheory
open scoped ContDiff

/-! ## Detection

Localized low Fourier coefficients are compact tests of the form
`ψ φ f t`, with t ranging over integers in the period. Applying the
same to all shifts, we integrate t over a whole real period instead.
Differentiate by moving the window; this permits a finite band cutoff
in t by Parseval. The low t Fourier coefficients are precisely pairings
against suitable pure modes (the Mellin synthesis `song` below).
-/

namespace Detect

local notation "Scalar" => (X 4 → ℝ)

variable {s t : ℝ} {k : ℕ} {f φ : Scalar}

def ψ (φ f : Scalar) (t : ℝ) : ℝ :=
  ∫ x, φ x * f ((2 : ℝ) ^ t • x)

lemma per_ψ (hf : Per k f) : Function.Periodic (ψ φ f) k := by
  intro y
  simp [ψ, add_comm y, rpow_add (by norm_num : (0 : ℝ)<2), mul_smul, hf _]

/-! ### Moving the window

`adv` pushes the window forward as a density, so that differentiating
`ψ` differentiates the window, not the field. By the group law we
need only differentiate at 0. The window class is preserved on taking
this infinitesimal generator (`window_adv'`).
-/

def adv (φ : Scalar) (t : ℝ) (x : X 4) : ℝ :=
  (((2 : ℝ) ^ t)⁻¹) ^ 4 * φ (((2 : ℝ) ^ t)⁻¹ • x)

def adv' (φ : Scalar) (t : ℝ) (x : X 4) : ℝ := deriv (fun r => adv φ r x) t

theorem adv_smooth (h : Window φ) : ContDiff ℝ ∞ (Function.uncurry (adv φ)) := by
  have := h.smooth
  unfold Function.uncurry adv
  simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2), ← exp_neg]
  fun_prop

theorem adv'_smooth (h : Window φ) : ContDiff ℝ ∞ (Function.uncurry (adv' φ)) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t, x⟩
  have ha : CAt ⊤ (Function.uncurry (adv φ)) (t, x) := (adv_smooth h).contDiffAt
  exact (ha.fderiv_fst (l := ⊤) le_top).clm_apply (CAt.const (1 : ℝ))

theorem supp_adv' : tsupport (adv' φ 0) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have he : (fun r => adv φ r x) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have ht : Tendsto (fun r : ℝ => ((2 : ℝ) ^ r)⁻¹ • x) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using
        (show ContinuousAt (fun r : ℝ => ((2 : ℝ) ^ r)⁻¹ • x) 0 by fun_prop (disch := positivity))
    filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)] with r hr
    simp [adv, hr]
  exact hx (by rw [adv', he.deriv_eq]; simp)

theorem window_adv' (h : Window φ) : Window (adv' φ 0) :=
  ⟨(adv'_smooth h).comp (contDiff_const.prodMk contDiff_id), supp_adv'.trans h.supp⟩

theorem ψ_change : ψ φ f t = ∫ x, adv φ t x * f x := by
  simp only [adv, mul_assoc, integral_const_mul, inv_pow]
  simpa [ψ, show Module.finrank ℝ (X 4) = 4 by simp [X],
    inv_smul_smul₀ (by positivity : (2 : ℝ) ^ t ≠ 0)] using
      (Measure.integral_comp_smul_of_nonneg volume
        (fun x => φ (((2 : ℝ) ^ t)⁻¹ • x) * f x) ((2 : ℝ) ^ t) (hR := by positivity))

theorem derivative_zero (h : Window φ) (hf : ∀ x, x ≠ 0 → ContinuousAt f x) :
    HasDerivAt (ψ φ f) (∫ x, adv' φ 0 x * f x) 0 := by
  let K := (fun p : ℝ × X 4 => (2 : ℝ) ^ p.1 • p.2) '' (Icc (-1) 1 ×ˢ tsupport φ)
  have hc : IsCompact K := (isCompact_Icc.prod h.compact).image (by fun_prop (disch := positivity))
  have cf : ContinuousOn f K := by
    rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    exact (hf _ (smul_ne_zero (by positivity) (h.supp hx).2)).continuousWithinAt
  have c (r) : ContinuousOn (fun x => adv φ r x * f x) K :=
    ((adv_smooth h).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul cf
  have c' : ContinuousOn (fun p => adv' φ p.1 p.2 * f p.2) (Icc (-1) 1 ×ˢ K) :=
    (adv'_smooth h).continuous.continuousOn.mul (cf.comp continuousOn_snd (fun _ hp => hp.2))
  have hn : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  · refine (hasDerivAt_setIntegral_compact hc hn (fun r _ => c r)
      (g := fun r x => adv' φ r x * f x) c' ?_).congr_of_eventuallyEq ?_
    · intro t _ x _
      have hd : ContDiff ℝ ∞ (fun r => adv φ r x) :=
        (adv_smooth h).comp (f := fun r => (r, x)) (contDiff_id.prodMk contDiff_const)
      exact (hd.differentiable (by simp) t).hasDerivAt.mul_const _
    · filter_upwards [hn] with t ht
      rw [ψ_change, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have z : φ (((2 : ℝ) ^ t)⁻¹ • x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          hx ⟨(t, _), ⟨ht, hm⟩, smul_inv_smul₀ (by positivity) _⟩
      simp [adv, z]
  · intro x hx
    have z : adv' φ 0 x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hx ⟨(0, x), ⟨by simp, supp_adv' hm⟩, by simp⟩
    simp [z]

def dil (y : ℝ) (f : Scalar) (x : X 4) : ℝ := f ((2 : ℝ) ^ y • x)

lemma has_dil (hf : DSS.Has k s f) (y : ℝ) : DSS.Has k s (dil y f) :=
  hf.dilate (by positivity)

lemma derivative (h : Window φ) (hf : DSS.Has k s f) (y : ℝ) :
    HasDerivAt (ψ φ f) (ψ (adv' φ 0) f y) y := by
  have hh := derivative_zero h (has_dil hf y).cont
  have res := hh.comp_of_eq y (h := fun x => x - y) ((hasDerivAt_id' y).sub_const y) (sub_self y).symm
  simpa [Function.comp_def, ψ, dil, smul_smul, ← rpow_add (by norm_num : (0 : ℝ)<2)] using! res

lemma cont (h : Window φ) (hf : DSS.Has k s f) : Continuous (ψ φ f) :=
  continuous_iff_continuousAt.mpr fun y => (derivative h hf y).continuousAt

/-! ### Spatial detection via compact probes

Bounds above (`ψ_bound`) and below up to high-norm error (`spatial`)
by shifted sampling and Fourier coefficients on the localization cube.
-/

lemma sample (h : Window φ) (i : ℤ) (y : ℝ) :
    ψ φ f (i + y) = ∫ x in Torus.cube 4, loc φ i (dil y f) x := by
  unfold ψ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Torus.cube 4)]
  · apply setIntegral_congr_fun (Torus.measurableSet_cube _)
    intro x hx
    rw [h.loc_apply _ _ hx]
    simp [patch, dil, add_comm _ y, rpow_add (by norm_num : (0 : ℝ)<2), mul_smul]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h' => hx (h.in_cube h')), zero_mul]

def mass (s : ℝ) (f : Scalar) (n : Torus.Z 4) : ℝ :=
  (Torus.wt n ^ s * ‖Torus.fcr f n‖) ^ 2

lemma sum_mass (h : Torus.Has s f) : HasSum (mass s f) (Torus.hnorm s f ^ 2) := by
  rw [h.hnorm_real, HScale.norm_sq]
  exact h.fcr.summable.hasSum

lemma mass_bound (h : Torus.Has s f) :
    (Torus.cvol 4 * ∫ x in Torus.cube 4, f x) ^ 2 ≤ Torus.hnorm s f ^ 2 := by
  simpa only [mass, Torus.wt_zero, one_rpow, one_mul, Torus.fcr, Torus.fc_apply_zero,
    integral_complex_ofReal, Torus.integral_μ, smul_eq_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] using le_hasSum (sum_mass h) 0 fun _ _ => sq_nonneg _

lemma slabs (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (0 : ℝ)..k, g x = ∫ y in (0 : ℝ)..1, ∑ i ∈ Finset.range k, g (i + y) := by
  rw [intervalIntegral.integral_finsetSum (f := fun (i : ℕ) y => g (i + y))
    (fun _ _ => (hg.comp (continuous_const.add continuous_id)).intervalIntegrable ..)]
  simpa [intervalIntegral.integral_comp_add_left] using
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun n => (n : ℝ)) (n := k)
      (μ := volume) (fun _ _ => hg.intervalIntegrable ..)).symm

lemma exists_sample (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ y : ℝ, ∫ x in (0 : ℝ)..k, g x = ∑ i ∈ Finset.range k, g (i + y) := by
  have hc : Continuous (fun y => ∑ i ∈ Finset.range k, g (i + y)) :=
    continuous_finsetSum _ fun _ _ => hg.comp (continuous_const.add continuous_id)
  obtain ⟨y, -, h⟩ := exists_eq_interval_average zero_ne_one hc.continuousOn
  rw [interval_average_eq_div, sub_zero, div_one] at h
  exact ⟨y, (slabs k hg).trans h.symm⟩

lemma ψ_bound (h : Window φ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k f⦄, DSS.Has k s f →
      ∫ x in (0 : ℝ)..k, ψ φ f x ^ 2 ≤ C * hnorm k s f ^ 2 := by
  obtain ⟨_, _, _, L⟩ := h.loc_bound ℝ s
  obtain ⟨C, hc, B⟩ := h.stripNorm_bound ℝ s
  obtain ⟨D, hd, b⟩ := bd_dilate 4 ℝ s
  have hv := Torus.cvol_pos 4
  refine ⟨(C * D / Torus.cvol 4) ^ 2, by positivity, fun k f hf => ?_⟩
  obtain ⟨y, eq⟩ := exists_sample (g := fun x => ψ φ f x ^ 2) k ((cont h hf).pow 2)
  rw [eq]
  apply le_of_mul_le_mul_left _ (pow_pos hv 2)
  rw [Finset.mul_sum]
  let u i := stripNorm φ i s (dil y f)
  have le : periodNorm k u ≤ C * (D * hnorm k s f) :=
    B (b hf.bd (by positivity : 0 < (2 : ℝ) ^ y))
  calc
    _ ≤ periodNorm k u ^ 2 := by
      rw [periodNorm_sq]
      apply Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow, ← Int.cast_natCast i, sample h]
      exact mass_bound (L (has_dil hf y) i).1
    _ ≤ _ := (pow_le_pow_left₀ (periodNorm_nonneg ..) le _).trans (le_of_eq (by field_simp))

-- Low-frequency tail lemma shared with temporal Parseval.

lemma split_tail {I : Type} {a b : I → ℝ} {x y ε : ℝ} (ha : HasSum a x) (hb : HasSum b y)
    (hb0 : ∀ i, 0 ≤ b i) (S : Finset I) (he : 0 ≤ ε) (h : ∀ i ∉ S, a i ≤ ε * b i) :
    x ≤ ε * y + ∑ i ∈ S, a i := by
  have le : ∑ i ∈ S, (ε * b i - a i) ≤ ε * y - x :=
    sum_le_hasSum S (fun i hi => sub_nonneg.mpr (h i hi)) ((hb.mul_left ε).sub ha)
  rw [Finset.sum_sub_distrib] at le
  have : 0 ≤ ∑ i ∈ S, ε * b i := Finset.sum_nonneg fun i _ => mul_nonneg he (hb0 i)
  linarith only [le, this]

lemma low_space (hlt : t < s) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset (Torus.Z 4), ∀ ⦃f : Scalar⦄, Torus.Has s f →
      Torus.hnorm t f ^ 2 ≤ ε * Torus.hnorm s f ^ 2 + ∑ n ∈ S, mass t f n := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).eventually
    (ge_mem_nhds (sqrt_pos.mpr he)))
  refine ⟨(Torus.finite_wt r).toFinset, fun f hf =>
    split_tail (sum_mass (hf.lower hlt.le)) (sum_mass hf) (fun _ => sq_nonneg _) _ he.le ?_⟩
  intro n hn
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
  have hw : 0 < Torus.wt n := zero_lt_one.trans_le (Torus.one_le_wt n)
  have b : Torus.wt n ^ (t - s) ≤ √ε := by
    rw [← neg_sub s t]; exact hr _ hn.le
  rw [rpow_sub hw, div_le_iff₀ (by positivity)] at b
  unfold mass
  nth_rw 1 [← sq_sqrt he.le]
  rw [← mul_pow, ← mul_assoc]
  gcongr

def part : Bool → (ℂ →L[ℝ] ℝ)
  | false => Complex.reCLM
  | true => Complex.imCLM

lemma norm_part (z : ℂ) : ‖z‖^2 = ∑ b, (part b z) ^ 2 := by
  rw [Complex.sq_norm]
  simp [part, Complex.normSq_apply, sq, add_comm]

def probe (s : ℝ) (n : Torus.Z 4) (b : Bool) (x : X 4) : ℝ :=
  (Torus.wt n ^ s * (Torus.cvol 4 * part b (Torus.wave (-Torus.lat n) x))) * χ x

lemma window_probe (s n b) : Window (probe s n b) := by
  refine ⟨?_, tsupport_mul_subset_right.trans window_χ.supp⟩
  exact (contDiff_const.mul (contDiff_const.mul ((part b).contDiff.comp
    (Torus.contDiff_wave contDiff_const contDiff_id)))).mul window_χ.smooth

lemma mass_probe (hf : DSS.Has k s f) (t y : ℝ) (i : ℤ) (n : Torus.Z 4) :
    mass t (loc χ i (dil y f)) n =
      ∑ b, ψ (probe t n b) f (i + y) ^ 2 := by
  have hi : Integrable (fun x => Torus.wave (-Torus.lat n) x *
      Complex.ofReal (loc χ i (dil y f) x)) (Torus.μ 4) :=
    Torus.integrable_μ ((Torus.continuous_wave continuous_const continuous_id).mul
      (Complex.continuous_ofReal.comp ((has_dil hf y).has i).cont))
  rw [mass, mul_pow, norm_part, Finset.mul_sum]
  apply Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_pow]
  congr 1
  rw [sample (window_probe ..), Torus.fcr, Torus.fc, ← (part b).integral_comp_comm hi,
    Torus.integral_μ, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun (Torus.measurableSet_cube _)
  intro x hx
  beta_reduce
  rw [window_χ.loc_apply _ _ hx, (window_probe ..).loc_apply _ _ hx, probe,
    mul_comm (Torus.wave ..), ← Complex.real_smul, map_smul]
  simp only [smul_eq_mul]; ring

lemma spatial (hlt : t < s) {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Scalar), (∀ j, Window (p j)) ∧
    ∃ C > (0 : ℝ), ∀ ⦃k f⦄, DSS.Has k s f →
      hnorm k t f ^ 2 ≤ ε * hnorm k s f ^ 2 +
        C * ∑ j, ∫ x in (0 : ℝ)..k, ψ (p j) f x ^ 2 := by
  obtain ⟨C, hc, c⟩ := bd_dilate 4 ℝ t
  obtain ⟨D, hd, d⟩ := bd_dilate 4 ℝ s
  let δ := ε / (C ^ 2 * D ^ 2)
  have hd' : 0 < δ := by unfold δ; positivity
  obtain ⟨S, hS⟩ := low_space hlt hd'
  let I := S × Bool
  let p (j : I) := probe t j.1 j.2
  refine ⟨I, inferInstance, p, (fun _ => window_probe ..), C ^ 2, by positivity, fun k f hf => ?_⟩
  let g x := ∑ j, ψ (p j) f x ^ 2
  have hi (j) : Continuous (fun x => ψ (p j) f x ^ 2) :=
    (cont (window_probe ..) hf).pow _
  have hg : Continuous g := continuous_finsetSum _ fun _ _ => hi _
  obtain ⟨y, eq⟩ := exists_sample k hg
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hi j).intervalIntegrable ..), eq]
  have ht : hnorm k t f ≤ C * hnorm k t (dil y f) := by
    simpa [dil, smul_smul, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ y ≠ 0)] using
      (c ((has_dil hf y).lower hlt.le).bd (by positivity : 0 < ((2 : ℝ) ^ y)⁻¹)).le
  have hs : hnorm k s (dil y f) ≤ D * hnorm k s f :=
    (d hf.bd (by positivity)).le
  have hl : hnorm k t (dil y f) ^ 2 ≤
      δ * hnorm k s (dil y f) ^ 2 + ∑ i ∈ Finset.range k, g (i + y) := by
    rw [hnorm, periodNorm_sq, hnorm, periodNorm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum fun i _ => ?_
    apply (hS ((has_dil hf y).has i)).trans
    simp only [mass_probe hf, Int.cast_natCast, g, p]
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_attach S]
    exact le_rfl
  refine (pow_le_pow_left₀ (hnorm_nonneg ..) ht 2).trans ?_
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hl (show 0 ≤ C ^ 2 by positivity)).trans
  rw [mul_add, add_le_add_iff_right]
  calc
    _ ≤ C ^ 2 * (δ * (D * hnorm k s f) ^ 2) := by
      have := hnorm_nonneg k s (dil y f)
      gcongr
    _ = _ := by unfold δ; field_simp

/-! ### Fourier in the continuous variable: a uniform band cutoff -/

open scoped ComplexConjugate

def phase (w t : ℝ) : ℂ :=
  Complex.exp ((w * log 2 * t : ℝ) * Complex.I)

def freq (k : ℕ) (n : ℤ) : ℝ := 2 * π * n / (k * log 2)

def hat (k : ℕ) (g : ℝ → ℝ) (n : ℤ) : ℂ :=
  (k : ℝ)⁻¹ • ∫ x in (0 : ℝ)..k, phase (freq k n) x * g x

lemma norm_hat_neg (g : ℝ → ℝ) (n : ℤ) : ‖hat k g (-n)‖ = ‖hat k g n‖ := by
  suffices hat k g (-n) = conj (hat k g n) by rw [this, Complex.norm_conj]
  have e (x) : phase (freq k (-n)) x = conj (phase (freq k n) x) := by
    rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp [freq, neg_div]
  simp [hat, e, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ k by positivity), ← integral_conj]

lemma fourier_eq (hk : (0 : ℝ) < k) (g : ℝ → ℝ) (n : ℤ) :
    fourierCoeffOn hk (fun x => (g x : ℂ)) n = hat k g (-n) := by
  have hl : (log 2 : ℝ) ≠ 0 := (log_pos (by norm_num)).ne'
  rw [fourierCoeffOn_eq_integral, hat, one_div]
  simp only [fourier_coe_apply, sub_zero, smul_eq_mul, phase, freq]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  beta_reduce
  congr 2
  push_cast
  have hl' : (Complex.ofReal (log 2)) ≠ 0 := by exact_mod_cast hl
  field_simp

lemma parseval (hk : (0 : ℝ) < k) {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun n => k * ‖hat k g n‖^2) (∫ x in (0 : ℝ)..k, g x ^ 2) := by
  have hc : Continuous (fun x => (g x : ℂ)) := Complex.continuous_ofReal.comp hg
  simpa [fourier_eq, norm_hat_neg, ← mul_assoc, hk.ne'] using
    (hasSum_sq_fourierCoeffOn hk ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).intervalIntegrable _ _).1)).mul_left (k : ℝ)

lemma hat_deriv (hk : (0 : ℝ) < k) {g g' : ℝ → ℝ}
    (h : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') (hp : Function.Periodic g k)
    {n : ℤ} (hn : n ≠ 0) :
    ‖hat k g n‖ = (2 * π * |(n : ℝ)|)⁻¹ * (k * ‖hat k g' n‖) := by
  have hp0 : g k = g 0 := by simpa using hp 0
  simpa [fourier_eq, norm_hat_neg, hp0, -mul_inv_rev, Complex.norm_real, abs_of_pos pi_pos] using
    congrArg (‖·‖) (fourierCoeffOn_of_hasDerivAt hk hn (fun x _ => (h x).ofReal_comp)
      ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _))

-- Integral bounded by small derivative cost plus the harmonic costs in-band.

set_option backward.isDefEq.respectTransparency.types false in
lemma temporal (hk : (0 : ℝ) < k) {g g' : ℝ → ℝ}
    (h : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') (hp : Function.Periodic g k)
    {B : ℕ} (hb : (0 : ℝ) < B) :
    ∫ x in (0 : ℝ)..k, g x ^ 2 ≤
      (B : ℝ)⁻¹^2 * (∫ x in (0 : ℝ)..k, g' x ^ 2) +
      2 * ∑ i : Fin (B * k + 1), k * ‖hat k g i.val‖^2 := by
  have high (n : ℤ) (hn : B * k < |(n : ℝ)|) :
      k * ‖hat k g n‖^2 ≤ (B : ℝ)⁻¹^2 * (k * ‖hat k g' n‖^2) := by
    have h0 := (mul_pos hb hk).trans hn
    have ne : n ≠ 0 := by exact_mod_cast abs_pos.mp h0
    rw [mul_left_comm, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) hk.le
    rw [hat_deriv hk h hc hp ne, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [inv_mul_le_iff₀ (by positivity), le_mul_inv_iff₀ hb, mul_comm (k : ℝ)]
    exact hn.le.trans (le_mul_of_one_le_left h0.le (by linarith only [two_le_pi]))
  have hg := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  let l : Fin (B * k + 1) ↪ ℤ := ⟨fun i => i.val, fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)⟩
  let r : Fin (B * k + 1) ↪ ℤ := ⟨fun i => -l i, fun _ _ h => l.injective (neg_injective h)⟩
  refine (split_tail (parseval hk hg) (parseval hk hc) (by intros; positivity)
    (Finset.univ.map l ∪ Finset.univ.map r) (sq_nonneg _) ?_).trans (add_le_add le_rfl ?_)
  · intro n hn
    apply high
    by_contra! hf
    apply hn
    have hi : (n.natAbs : ℝ) ≤ ((B * k : ℕ) : ℝ) := by simpa using hf
    let i : Fin (B * k + 1) := ⟨n.natAbs, Nat.lt_succ_of_le (by exact_mod_cast hi)⟩
    rcases le_total 0 n with h | h
    · exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, by
          change (n.natAbs : ℤ) = n
          simp [abs_of_nonneg h]⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, by
          change -(n.natAbs : ℤ) = n
          simp [abs_of_nonpos h]⟩)
  · apply (le_add_of_nonneg_right _).trans
    · rw [Finset.sum_union_inter]
      simp [r, l, norm_hat_neg, two_mul]
    · positivity

def bandCost (φ f : Scalar) (k B : ℕ) : ℝ :=
  ∑ i : Fin (B * k + 1), k * ‖hat k (ψ φ f) i.val‖^2

lemma cutoff (hlt : t < s) {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Scalar), (∀ j, Window (p j)) ∧
    ∃ (B : ℕ), ∃ C > (0 : ℝ), ∀ ⦃k f⦄, 0 < k → DSS.Has k s f →
      hnorm k t f ^ 2 ≤ ε * hnorm k s f ^ 2 +
        C * ∑ j, bandCost (p j) f k B := by
  obtain ⟨I, _, p, w, C, hc, sp⟩ := spatial hlt (half_pos he)
  choose D hd b using fun j => ψ_bound (window_adv' (w j)) s
  have ht : Tendsto (fun B : ℕ => C * ((B : ℝ)⁻¹^2 * (∑ j, D j))) atTop (𝓝 0) := by
    have hf := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    simpa only [zero_pow (by decide : 2 ≠ 0), Pi.inv_apply, zero_mul, mul_zero] using
      ((hf.pow 2).mul_const (∑ j, D j)).const_mul C
  obtain ⟨B, hB, h⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually (ge_mem_nhds (half_pos he)))).exists
  refine ⟨I, inferInstance, p, w, B, C * 2, by positivity, fun k f hk hf => (sp hf).trans ?_⟩
  have piece (j) : (∫ x in (0 : ℝ)..k, ψ (p j) f x ^ 2) ≤
      (B : ℝ)⁻¹^2 * (D j * hnorm k s f ^ 2) + 2 * bandCost (p j) f k B :=
    (temporal (by positivity) (derivative (w j) hf) (cont (window_adv' (w j)) hf)
      (per_ψ hf.per) (by positivity)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (b j hf) (by positivity)) le_rfl)
  apply (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => piece j)) hc.le)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (hnorm k s f))]

/-! ### The modes realizing these coefficients

For each window, glue all its transplants with phase on the integer grid,
then average over the offset in [0,1]. This is the Mellin mode
`∫ exp(i w log(2) t) wide(φ)(2^(-t) x) dt` written so that all integrals
are on compact intervals. Taking real and imaginary parts gives a pure
mode pair. The density correction `wide` accounts for the different
reference measures in the pairing and in `ψ`.
-/

def wide (φ : Scalar) (x : X 4) := len x ^ 4 * φ x

lemma wide_window (h : Window φ) : Window (wide φ) := by
  unfold wide
  simp_rw [mul_comm _ (φ _)]
  exact h.mul_right fun _ hx => (contDiffAt_len hx).pow _

lemma density_wide (h : Window φ) :
    (fun x => (len x ^ 4)⁻¹ * wide φ x) = φ := by
  ext x
  rcases eq_or_ne x 0 with rfl | ne
  · simp [wide, h.zero]
  · exact inv_mul_cancel_left₀ (by positivity) _

def comb (φ : Scalar) (w y : ℝ) (x : X 4) : ℂ :=
  glue (wide φ) (fun i _ => phase w (i + y)) (((2 : ℝ) ^ y)⁻¹ • x)

def song (φ : Scalar) (w : ℝ) (x : X 4) : ℂ :=
  ∫ y in (0 : ℝ)..1, comb φ w y x

lemma comb_zero (h : Window φ) (w y : ℝ) : comb φ w y 0 = 0 := by
  rw [comb, smul_zero, (wide_window h).glue_zero]

lemma comb_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Window φ) {w y : E → ℝ} {x : E → X 4} {z : E}
    (hw : ContDiffAt ℝ ∞ w z) (hy : ContDiffAt ℝ ∞ y z) (hx : ContDiffAt ℝ ∞ x z)
    (ne : x z ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => comb φ (w p) (y p) (x p)) z := by
  let u p := ((2 : ℝ) ^ (y p))⁻¹ • x p
  have hu : ContDiffAt ℝ ∞ u z := by
    simp only [u, rpow_def_of_pos (by norm_num : (0 : ℝ)<2), ← exp_neg]
    fun_prop
  obtain ⟨S, hS⟩ := (wide_window h).glue_local (E := ℂ)
    (show u z ≠ 0 from smul_ne_zero (by positivity) ne)
  have hd : ContDiffAt ℝ ∞ (fun p =>
      ∑ i ∈ S, wide φ ((2 : ℝ) ^ (-i) • u p) • phase (w p) (i + y p)) z := by
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.fun_smul
    · exact (wide_window h).smooth.contDiffAt.comp _ (contDiffAt_const.fun_smul hu)
    unfold phase
    change ContDiffAt ℝ ∞
      (fun p => Complex.exp (Complex.ofRealCLM (w p * log 2 * (i + y p)) * Complex.I)) z
    fun_prop
  apply hd.congr_of_eventuallyEq
  filter_upwards [hu.continuousAt.eventually hS] with p hp
  exact hp (fun i _ => phase (w p) (i + y p))

lemma comb_cont (h : Window φ) (w : ℝ) (x : X 4) : Continuous (fun y => comb φ w y x) := by
  rcases eq_or_ne x 0 with rfl | ne
  · simp only [comb_zero h]; exact continuous_const
  · exact continuous_iff_continuousAt.mpr fun _ =>
      (comb_smooth h contDiffAt_const contDiffAt_id contDiffAt_const ne).continuousAt

lemma song_zero (h : Window φ) (w : ℝ) : song φ w 0 = 0 := by simp [song, comb_zero h]

lemma song_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Window φ) {w : E → ℝ} {x : E → X 4} {z : E}
    (hw : ContDiffAt ℝ ∞ w z) (hx : ContDiffAt ℝ ∞ x z) (ne : x z ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => song φ (w p) (x p)) z :=
  contDiffAt_intervalIntegral (f := fun y p => comb φ (w p) y (x p))
    fun y _ => joint_of_contDiffAt (comb_smooth h (hw.comp (y, z) contDiffAt_snd) contDiffAt_fst
      (hx.comp (y, z) contDiffAt_snd) ne)

lemma comb_period (w : ℝ) (x : X 4) : Function.Periodic (fun y => comb φ w y x) 1 := by
  intro y
  simp only [comb, rpow_add (by norm_num : (0 : ℝ)<2), rpow_one, mul_inv_rev, mul_smul]
  simpa [patch, add_comm y 1] using congrFun (patch_glue (wide φ)
    (fun i _ => phase w (i + (y + 1))) (-1)) (((2 : ℝ) ^ y)⁻¹ • x)

lemma phase_add (w x y : ℝ) : phase w (x + y) = phase w x * phase w y := by
  rw [phase, phase, phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma comb_translate (w t y : ℝ) (x : X 4) :
    comb φ w (y + t) ((2 : ℝ) ^ t • x) = phase w t * comb φ w y x := by
  rw [comb, comb, add_comm y t, rpow_add (by norm_num : (0 : ℝ)<2),
    mul_inv_rev, mul_smul, inv_smul_smul₀ (by positivity), glue, glue, ← tsum_mul_left]
  apply tsum_congr; intro i
  simp only [patch, add_left_comm _ t, phase_add, Complex.real_smul]
  exact mul_left_comm ..

lemma song_translate (w : ℝ) (x : X 4) {a : ℝ} (ha : 0 < a) :
    song φ w (a • x) = Complex.exp ((w * log a : ℝ) * Complex.I) * song φ w x := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (2 : ℝ) ^ t = a :=
    ⟨log a / log 2, by
      rw [rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (by positivity), exp_log ha]⟩
  rw [log_rpow (by norm_num), mul_comm t, ← mul_assoc]
  change _ = phase w t * _
  rw [song, song, ← intervalIntegral.integral_const_mul]
  simp_rw [← comb_translate]
  rw [intervalIntegral.integral_comp_add_right (fun y => comb φ w y ((2 : ℝ)^t • x)),
    zero_add, add_comm 1 t]
  simpa using (comb_period (φ := φ) w ((2 : ℝ)^t • x)).intervalIntegral_add_eq 0 t

lemma phase_cycle (hk : 0 < k) (n : ℤ) : phase (freq k n) k = 1 := by
  have e : freq k n * log 2 * k = n * (2 * π) := by unfold freq; field_simp
  rw [phase, e, Complex.ofReal_mul, mul_assoc]
  push_cast
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma comb_coefficient (h : Window φ) (hk : 0 < k) (hf : DSS.Has k s f) (n : ℤ) (y : ℝ) (b : Bool) :
    periodIntegral k (fun x => f x * part b (comb φ (freq k n) y x)) =
      ∑ i ∈ Finset.range k, ψ φ f (i + y) * part b (phase (freq k n) (i + y)) := by
  let u (i : ℤ) (_ : X 4) := phase (freq k n) (i + y)
  have up : Function.Periodic u k := by
    intro i; funext
    unfold u
    rw [Int.cast_add, Int.cast_natCast, add_right_comm, phase_add, phase_cycle hk, mul_one]
  let g := glue (wide φ) u
  have gp : Per k g := per_glue _ up
  have gc := (wide_window h).continuous_glue (u := u) (fun _ => continuous_const)
  have hd := has_dil hf y
  have e : periodIntegral k (fun x => f x * part b (comb φ (freq k n) y x)) =
      periodIntegral k (fun x => dil y f x * part b (g x)) := by
    rw [← periodIntegral_dilate (f := fun x => dil y f x * part b (g x)) _ _
      (by positivity : 0 < ((2 : ℝ) ^ y)⁻¹)]
    · refine periodIntegral_congr _ fun x _ => ?_
      rw [dil, smul_inv_smul₀ (by positivity)]
      rfl
    · intro x; simp only [hd.per x, gp x]
    · exact fun x hx => (hd.cont x hx).mul ((part b).continuous.continuousAt.comp (gc x hx))
  rw [e]
  let L := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (part b)
  apply ((wide_window h).periodIntegral_glue hd.per hd.cont up (fun _ => continuous_const) L).trans
  rw [density_wide h]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Int.cast_natCast i, sample h, ← integral_mul_const]
  rfl

lemma period_swap (g : X 4 → ℝ → ℝ)
    (hc : ∀ x y, x ≠ 0 → ContinuousAt (Function.uncurry g) (x, y)) :
    periodIntegral k (fun x => ∫ y in (0 : ℝ)..1, g x y) =
      ∫ y in (0 : ℝ)..1, periodIntegral k (fun x => g x y) := by
  simp only [periodIntegral, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  let K := {x : X 4 | len x ∈ Icc 1 (2 ^ k)}
  have hk : IsCompact K := (isCompact_closedBall (0 : X 4) (2 ^ k)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_len)
    (fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx.2))
  refine (ContinuousOn.integrableOn_compact (hk.prod (isCompact_Icc (a := 0) (b := 1))) ?_).mono_set
    (Set.prod_mono (fun _ hx => Ico_subset_Icc_self hx) Ioc_subset_Icc_self)
  rintro ⟨x, y⟩ h
  have h0 : 0 < len x := zero_lt_one.trans_le h.1.1
  have hw : ContinuousAt (fun p : X 4 × ℝ => len p.1 ^ 4) (x, y) :=
    ((continuous_len.comp continuous_fst).pow _).continuousAt
  exact ((hw.inv₀ (pow_pos h0 _).ne').mul (hc _ _ (len_pos.mp h0))).continuousWithinAt

lemma song_coefficient (h : Window φ) (hk : 0 < k) (hf : DSS.Has k s f) (n : ℤ) (b : Bool) :
    part b (hat k (ψ φ f) n) =
      (k : ℝ)⁻¹ * periodIntegral k (fun x => f x * part b (song φ (freq k n) x)) := by
  have ph : Continuous (phase (freq k n)) := by unfold phase; fun_prop
  rw [hat, map_smul, smul_eq_mul, ← (part b).intervalIntegral_comp_comm
    (f := fun x => phase (freq k n) x * ψ φ f x)
    ((ph.mul (Complex.continuous_ofReal.comp (cont h hf))).intervalIntegrable ..)]
  congr 1
  have e (x) : part b (phase (freq k n) x * ψ φ f x) = ψ φ f x * part b (phase (freq k n) x) := by
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]
  simp_rw [e]
  rw [slabs k (show Continuous (fun x => ψ φ f x * part b (phase (freq k n) x))
    from (cont h hf).mul ((part b).continuous.comp ph))]
  simp_rw [← comb_coefficient h hk hf]
  rw [← period_swap (fun x y => f x * part b (comb φ (freq k n) y x))]
  · refine periodIntegral_congr _ fun x _ => ?_
    rw [intervalIntegral.integral_const_mul, song, (part b).intervalIntegral_comp_comm
      ((comb_cont h _ x).intervalIntegrable ..)]
  · intro x y hx
    exact ((hf.cont x hx).comp continuousAt_fst).mul ((part b).continuous.continuousAt.comp
      (comb_smooth h contDiffAt_const contDiffAt_snd contDiffAt_fst hx).continuousAt)

/-! ### Assembly on symmetric tensors -/

def point (i : IX) : Mat 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (φ := fun _ => ℝ) i.2).comp (ContinuousLinearMap.proj i.1)

def coord (i : IX) (g : Met) : Scalar := fun x => point i (g x)

def matrixUnit (i : IX) : Mat 4 :=
  fun a b => if a = i.1 then if b = i.2 then 1 else 0 else 0

def test (i : IX) : Mat 4 :=
  (2 : ℝ)⁻¹ • (matrixUnit i + matrixUnit i.swap)

lemma test_symm (i : IX) : (test i).Symm := by
  intro a b
  simp [test, matrixUnit, ← ite_and, and_comm, add_comm]

lemma test_frob (i : IX) (g : Mat 4) (hg : g.Symm) : frobMet (test i) g = point i g := by
  have e (j : IX) : frobMet (matrixUnit j) g = g j.1 j.2 := by
    simp [frobMet_apply, matrixUnit, Finset.sum_ite_irrel]
  change _ = g i.1 i.2
  rw [test, map_smul, map_add, smul_apply, add_apply, e, e, Prod.fst_swap, Prod.snd_swap, hg i.2]
  simp [← two_mul]

def note (φ : Scalar) (i : IX) (w : ℝ) (b : Bool) : Met :=
  fun x => part b (song φ w x) • test i

lemma note_smooth (h : Window φ) (i : IX) (w : ℝ) (b : Bool) (x : X 4) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × X 4 => note φ i p.1 b p.2) (w, x) := by
  have hs := song_smooth (z := (w, x)) h contDiffAt_fst contDiffAt_snd hx
  exact (((part b).contDiff.contDiffAt).comp _ hs).fun_smul contDiffAt_const

lemma note_mode (φ : Scalar) (i : IX) (w : ℝ) :
    Gear.Mode w (note φ i w false) (note φ i w true) := by
  intro a ha
  constructor
  · funext x
    change note _ _ _ _ _ = _
    simp [note, song_translate _ _ ha, -Complex.ofReal_mul, part, smul_smul, sub_smul]
  · funext x
    change note _ _ _ _ _ = _
    simp [note, song_translate _ _ ha, -Complex.ofReal_mul, part, smul_smul, add_smul, add_comm]

lemma note_cont (h : Window φ) (i : IX) (w : ℝ) (b : Bool) (m : ℤ) (s : ℝ) :
    Tendsto (fun t => Gear.strip m s (note φ i t b - note φ i w b)) (𝓝 w) (𝓝 0) := by
  refine tendsto_of_follows fun w' hw' => (stripNorm_cv_of_cvJet
    (u := note φ i w' b) (f := note φ i w b) ?_ window_χ m (Nat.le_ceil s)).2
  intro x y hy hx
  exact ((CvJet.const (show Cv w' w from hw')).prodMk (.id hx)).smooth
    ((note_smooth h i w b y hy).of_le (by exact_mod_cast (le_top : (⌈s⌉₊:ℕ∞) ≤ ⊤)))

variable {I : Type} [Fintype I]

abbrev address (I : Type) [Fintype I] := (Fintype.equivFin (IX × I)).symm

def assemble (p : I → Scalar) (h : ∀ j, Window (p j)) (B : ℕ) : Choir where
  size := Fintype.card (IX × I)
  band := B
  note l := note (p (address I l).2) (address I l).1
  symm l w b x r s := by simp only [note, Pi.smul_apply]; rw [test_symm _ r]
  reg l w b :=
    ⟨by simp [note, song_zero (h _)],
      fun x hx => (note_smooth (h _) _ _ _ x hx).comp _ (contDiffAt_const.prodMk contDiffAt_id)⟩
  mode _ _ := note_mode _ _ _
  cont _ _ _ := note_cont (h _) _ _ _

variable {g : Met}

lemma coord_has (hg : Solve.Has k s g) (i) : DSS.Has k s (coord i g) := hg.2.2.clm _

set_option backward.isDefEq.respectTransparency.types false in
lemma assemble_obs (p : I → Scalar) (w : ∀ j, Window (p j)) (B : ℕ)
    (hk : 0 < k) (hg : Solve.Has k s g) :
    (assemble p w B).obs k g = ∑ i, ∑ j, bandCost (p j) (coord i g) k B := by
  let A := assemble p w B
  have c (l : Fin A.size) (n : Fin (B * k + 1)) (b : Bool) :
      A.coeff k ((l, n), b) g =
      part b (hat k (ψ (p (address I l).2) (coord (address I l).1 g)) n.val) := by
    rw [Choir.coeff, LinearMap.smul_apply, pairLin_eq (A.test_voice hk _ s).2 hg.2,
      smul_eq_mul, song_coefficient (w _) hk (coord_has hg _)]
    have e : freq k n.val = A.freq k (l, n) := by rw [freq, Int.cast_natCast]; rfl
    rw [e]
    congr 1
    apply periodIntegral_congr
    intro x _
    change ∑ _, _ = _
    rw [← frobMet_apply]
    change frobMet (note _ _ _ _ x) _ = _
    rw [note, map_smul, smul_apply, test_frob _ _ (hg.1 x), smul_eq_mul, mul_comm]
    rfl
  have d (l : Fin A.size) :
      k * ∑ n, ∑ b, (A.coeff k ((l, n), b) g) ^ 2 =
      bandCost (p (address I l).2) (coord (address I l).1 g) k B := by
    rw [bandCost, Finset.mul_sum]
    simp only [norm_part, c]
    rfl
  rw [Choir.obs, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  exact (Fintype.sum_equiv (address I) _
    (fun v => bandCost (p v.2) (coord v.1 g) k B) d).trans (Fintype.sum_prod_type _)

lemma coord_bounds : ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ ⦃k s g⦄, Solve.Has k s g →
    (∑ i, hnorm k s (coord i g) ^ 2) ≤ C * Mn k s g ^ 2 ∧
    Mn k s g ^ 2 ≤ D * ∑ i, hnorm k s (coord i g) ^ 2 := by
  let R (i : IX) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (matrixUnit i)
  refine ⟨(∑ i, ‖point i‖^2) + 1, by positivity, (∑ i, ‖R i‖^2) + 1, by positivity,
    fun k s g hg => ⟨?_, ?_⟩⟩
  · rw [add_mul, one_mul, Finset.sum_mul]
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    apply Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hnorm_nonneg ..) (hg.2.2.bd.clm (point i)).le _
  · rw [add_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq ..)
    apply pow_le_pow_left₀ (Gear.norm_nonneg ..)
    exact ((bd_sum fun i _ => (coord_has hg i).bd.clm (R i)).congr (g := g) (by
      intro x _
      funext a b
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_apply, R, matrixUnit, Finset.sum_ite_irrel]
      rfl)).le

end Detect

open Detect

-- end internal

/-- Low-frequency detection by finitely many families, uniform in k. -/
public lemma detection {s t ε : ℝ} (hst : t < s) (hε : 0 < ε) :
    ∃ A : Choir, ∃ C > (0 : ℝ), ∀ ⦃k f⦄, 0 < k → Solve.Has k s f →
      Mn k t f ^ 2 ≤ ε * Mn k s f ^ 2 + C * A.obs k f := /-impl-/ by
  obtain ⟨C, hc, D, hd, b⟩ := coord_bounds
  obtain ⟨I, _, p, w, B, E, he, h⟩ := cutoff hst (show 0 < ε / (C * D) by positivity)
  refine ⟨assemble p w B, D * E, by positivity, fun k g hk hg => ?_⟩
  rw [assemble_obs _ _ _ hk hg]
  have low : Solve.Has k t g := ⟨hg.1, hg.2.lower hst.le⟩
  apply (b low).2.trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h hk (coord_has hg i)) hd.le).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_add, mul_assoc D E, add_le_add_iff_right]
  calc
    _ ≤ D * (ε / (C * D) * (C * Mn k s g ^ 2)) := by gcongr; exact (b hg).1
    _ = _ := by field_simp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Atom
