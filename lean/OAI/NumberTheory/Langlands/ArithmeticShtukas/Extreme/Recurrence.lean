module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Bilinear orbits and bounded recurrences

An observation along simultaneous powers of two operators, on
generalized eigenvectors with eigenvalues u, v, satisfies a recurrence
with a single root u * v. We use pointwise ultralimits of these recurrences
to simplify Paper 5 `detec:weights`. As the root tends to

* ∞, every entry tends to zero (divide the recurrence by its constant term);
* 0, the entries tend to zero after a fixed transient;
* 1, the entries tend to a common value,

assuming bounds uniform in n on a tail depending on n. Thus orbits
with wildly different growth rates are separated. This replaces the
Jordan flow computations by passing to multiples of a single station,
chosen specifically for detection.
-/

@[expose] public section

open Module Module.End Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

noncomputable section

/-- Recurrence operator with coefficients a, b. -/
def step (a b : ℂ) : End ℂ (ℕ → ℂ) where
  toFun x n := a * x (n + 1) - b * x n
  map_add' := by intros; ext; simp only [Pi.add_apply]; ring
  map_smul' := by
    intros; ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma step_apply (a b : ℂ) (x) (n) :
    step a b x n = a * x (n + 1) - b * x n := rfl

/-- Satisfies a recurrence with a single root r, multiplicity D. -/
def Recurs (D : ℕ) (r : ℂ) (x : ℕ → ℂ) : Prop :=
  ∀ a : ℂ, ((step a (a * r)) ^ D) x = 0

section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

private lemma nil_bilin (B : M →ₗ[ℂ] N →ₗ[ℂ] ℂ) (S : End ℂ M) (T : End ℂ N)
    (u v : ℂ) {D : ℕ} (i j : ℕ) (h : i + j ≤ D)
    (x : M) (y : N) (hx : ((S - u • 1) ^ i) x = 0) (hy : ((T - v • 1) ^ j) y = 0) :
    Recurs D (u * v) (fun n => B ((S ^ n) x) ((T ^ n) y)) := by
  intro a
  let z x y n := B ((S ^ n) x) ((T ^ n) y)
  let R := step a (a*(u * v))
  change (R ^ D) (z x y) = 0
  induction D using Nat.strong_induction_on generalizing i j x y with
  | h D ih =>
    cases i with
    | zero =>
      have : z x y = 0 := by
        simp only [pow_zero, one_apply] at hx
        ext; simp [z, hx]
      rw [this, map_zero]
    | succ i =>
      cases j with
      | zero =>
        have : z x y = 0 := by
          simp only [pow_zero, one_apply] at hy
          ext; simp [z, hy]
        rw [this, map_zero]
      | succ j =>
        let x' := (S - u • 1) x
        let y' := (T - v • 1) y
        have eq : R (z x y) = a • (z x' y' + v • z x' y + u • z x y') := by
          ext n
          simp [R, step_apply, z, pow_succ, mul_apply, x', y']
          ring
        have hx' : ((S - u • 1) ^ i) x' = 0 := by rwa [pow_succ] at hx
        have hy' : ((T - v • 1) ^ j) y' = 0 := by rwa [pow_succ] at hy
        obtain _ | D := D
        · omega
        specialize ih D (by omega)
        rw [pow_succ, mul_apply, eq, map_smul, map_add, map_add, map_smul, map_smul,
          ih i j (by omega) _ _ hx' hy', ih i (j + 1) (by omega) _ _ hx' hy,
          ih (i + 1) j (by omega) _ _ hx hy']
        simp

lemma recurs_bilin (B : M →ₗ[ℂ] N →ₗ[ℂ] ℂ) [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (S : End ℂ M) (T : End ℂ N) {D : ℕ} (h : finrank ℂ M + finrank ℂ N ≤ D)
    {u v : ℂ} {x : M} {y : N} (hx : x ∈ S.maxGenEigenspace u) (hy : y ∈ T.maxGenEigenspace v) :
    Recurs D (u * v) (fun n => B ((S ^ n) x) ((T ^ n) y)) := by
  rw [maxGenEigenspace_eq_genEigenspace_finrank, mem_genEigenspace_nat] at hx hy
  exact nil_bilin B S T u v _ _ h x y hx hy

end

private lemma const_of_bounded {x : ℕ → ℂ} {C : ℝ} (b : ∀ n, ‖x n‖ ≤ C)
    {D : ℕ} (h : (step 1 1 ^ D) x = 0) : ∀ n, x n = x 0 := by
  induction D generalizing x C with
  | zero =>
    simp at h
    simp [h]
  | succ D ih =>
    have b' n : ‖step 1 1 x n‖ ≤ C + C := by
      rw [step_apply, one_mul, one_mul]
      exact (norm_sub_le ..).trans (add_le_add (b _) (b _))
    let v := step 1 1 x 0
    have hv n : x (n + 1) - x n = v := by
      rw [pow_succ] at h
      simpa [step_apply, v] using ih b' h n
    have eq (n : ℕ) : (n : ℂ) * v = x n - x 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, ih, ← hv n]; ring
    have v0 : v = 0 := by
      by_contra hn
      obtain ⟨n, h⟩ := exists_nat_gt ((C + C) / ‖v‖)
      have ble : ‖x n - x 0‖ ≤ C + C := (norm_sub_le ..).trans (add_le_add (b _) (b _))
      rw [← eq, norm_mul, Complex.norm_natCast] at ble
      exact (not_lt.mpr ble) ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp h)
    intro n
    rw [← sub_eq_zero, ← eq, v0, mul_zero]

private lemma pow_step_shift (x : ℕ → ℂ) (D n : ℕ) :
    (step 1 0 ^ D) x n = x (D + n) := by
  induction D generalizing n with
  | zero => simp
  | succ D ih =>
    rw [pow_succ', mul_apply, step_apply, one_mul, zero_mul, sub_zero, ih]
    congr 1; omega

private lemma inject_step (D : ℕ) {x : ℕ → ℂ} (h : (step 0 1 ^ D) x = 0) : x = 0 := by
  induction D with
  | zero => simpa using h
  | succ D ih =>
    apply ih
    funext n
    rw [pow_succ', mul_apply] at h
    simpa [step_apply] using congrFun h n

variable {I : Type*}

/-- Bounded family of recurrences with potentially varying root. -/
structure RecursAlong (V : Ultrafilter I) (D : ℕ) (r : I → ℂ) (x : I → ℕ → ℂ) : Prop where
  bound : ∃ C, ∀ n, ∀ᶠ i in (V : Filter I), ‖x i n‖ ≤ C
  recur (i : I) : Recurs D (r i) (x i)

namespace RecursAlong

variable {V : Ultrafilter I} {D : ℕ} {r : I → ℂ} {x : I → ℕ → ℂ}

private lemma pass (h : RecursAlong V D r x)
    {a : I → ℂ} {u v} (ha : Tendsto a V (𝓝 u)) (hb : Tendsto (fun i => a i * r i) V (𝓝 v)) :
    ∃ C y, (∀ n, ‖y n‖ ≤ C) ∧ (∀ n, Tendsto (fun i => x i n) V (𝓝 (y n))) ∧
      (step u v ^ D) y = 0 := by
  obtain ⟨C, b⟩ := h.bound
  have e n : ∃ z, ‖z‖ ≤ C ∧ Tendsto (fun i => x i n) V (𝓝 z) := by
    have hb : ∀ᶠ i in (V : Filter I), x i n ∈ Metric.closedBall 0 C :=
      (b n).mono fun _ hi => by simpa using hi
    obtain ⟨z, hz, ht⟩ := (isCompact_closedBall 0 C).ultrafilter_le_nhds'
      (V.map (fun i => x i n)) hb
    exact ⟨z, by simpa using hz, ht⟩
  choose y by' ty using e
  have ty' (d : ℕ) (n : ℕ) :
      Tendsto (fun i => (step (a i) (a i * r i) ^ d) (x i) n) V (𝓝 ((step u v ^ d) y n)) := by
    induction d generalizing n with
    | zero => simpa using ty n
    | succ d ih =>
      simp_rw [pow_succ', mul_apply, step_apply]
      exact (ha.mul (ih _)).sub (hb.mul (ih _))
  refine ⟨C, y, by', ty, ?_⟩
  funext n
  exact tendsto_nhds_unique (ty' D n)
    (tendsto_const_nhds.congr fun i => (congrFun (h.recur i (a i)) n).symm)

lemma of_small (h : RecursAlong V D r x) (hr : Tendsto r V (𝓝 0)) :
    Tendsto (fun i => x i D) V (𝓝 0) := by
  obtain ⟨_, y, _, ty, hy⟩ := h.pass (v := 0) (tendsto_const_nhds (x := 1)) (by simpa)
  have : y D = 0 := by simpa [pow_step_shift] using congrFun hy 0
  rw [← this]
  exact ty D

lemma of_large (h : RecursAlong V D r x) (hr : Tendsto (fun i => (r i)⁻¹) V (𝓝 0))
    (ne : ∀ i, r i ≠ 0) :
    Tendsto (fun i => x i 0) V (𝓝 0) := by
  obtain ⟨_, y, _, ty, hy⟩ := h.pass (v := 1) hr (by simp [ne])
  simpa [inject_step D hy] using ty 0

lemma of_one (h : RecursAlong V D r x) (hr : Tendsto r V (𝓝 1)) :
    Tendsto (fun i => x i D - x i 0) V (𝓝 0) := by
  obtain ⟨_, y, b, ty, hy⟩ := h.pass (v := 1) (tendsto_const_nhds (x := 1)) (by simpa)
  simpa [const_of_bounded b hy D] using (ty D).sub (ty 0)

end RecursAlong
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
