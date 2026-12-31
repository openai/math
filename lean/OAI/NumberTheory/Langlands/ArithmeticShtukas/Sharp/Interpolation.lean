module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Samples
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation with a long stride
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

open Polynomial

variable {ι : Type*} {L : Filter ι}

lemma vanish_sum {α : Type*} (s : Finset α) {f : α → ι → ℂ}
    (h : ∀ j ∈ s, Tendsto (f j) L (𝓝 0)) :
    Tendsto (fun i => ∑ j ∈ s, f j i) L (𝓝 0) := by
  simpa using tendsto_finsetSum s h

def Bounded (L : Filter ι) (f : ι → ℂ) : Prop :=
  IsBoundedUnder (· ≤ ·) L (norm ∘ f)

/-- `x i j` is the value on a fixed pair at the j-th multiple of the principal station. -/
structure Readings (L : Filter ι) (d : ℕ) (m : ι → ℕ) (r : ι → ℂ) (x : ι → ℕ → ℂ) :
    Prop where
  poly (i) : ∃ f : Polynomial ℂ, f.natDegree ≤ d ∧ ∀ j : ℕ,
    (r i)⁻¹ ^ j * x i j = f.eval (j : ℂ)
  long : Tendsto m L atTop
  ne (i) : r i ≠ 0
  bounded : Bounded L (fun i => x i 1)
  samples : ∀ j ≤ d, Bounded L (fun i => x i (m i * j))

namespace Readings

variable {d : ℕ} {m : ι → ℕ} {r : ι → ℂ} {x : ι → ℕ → ℂ} (h : Readings L d m r x)

include h

private theorem error {c : ℂ} (stable : Tendsto (fun i => (r i)⁻¹ ^ m i) L (𝓝 c)) :
    Tendsto (fun i => (r i)⁻¹ * x i 1 - x i 0) L (𝓝 0) := by
  let s := Finset.range (d+1)
  let b := Lagrange.basis s (fun j => (j : ℂ))
  let u (i) := (m i : ℂ)⁻¹
  let term j i := ((b j).eval (u i) - (b j).eval 0) * (r i)⁻¹ ^ (m i * j) * x i (m i * j)
  have hu : Tendsto u L (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded.comp h.long)
  have hv j (hj : j ∈ s) : Tendsto (term j) L (𝓝 0) := by
    refine Tendsto.zero_mul_isBoundedUnder_le ?_ (h.samples j (by simpa [s] using hj))
    simpa [pow_mul] using
      (((b j).continuous.tendsto 0 |>.comp hu).sub_const ((b j).eval 0)).mul (stable.pow j)
  apply (vanish_sum s hv).congr'
  filter_upwards [h.long.eventually (eventually_gt_atTop 0)] with i hi
  obtain ⟨f, deg, ev⟩ := h.poly i
  let g := f.comp (C (m i : ℂ) * X)
  have low : g.natDegree ≤ d := by
    refine natDegree_comp_le.trans (le_trans (Nat.mul_le_mul deg
      ((natDegree_C_mul_le ..).trans natDegree_X_le)) ?_)
    simp
  have inter : g = ∑ j ∈ s, C (g.eval (j : ℂ)) * b j := by
    have lt : g.natDegree < s.card := by simpa [s] using low
    have ht : g.degree < ↑s.card := degree_le_natDegree.trans_lt (by exact_mod_cast lt)
    exact (Lagrange.eq_interpolate Nat.cast_injective.injOn ht).trans
      (Lagrange.interpolate_apply ..)
  calc
    _ = g.eval (u i) - g.eval 0 := by
      rw [inter, eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_mul, eval_C, eval_C]
      have eval : g.eval (j : ℂ) = (r i)⁻¹ ^ (m i * j) * x i (m i * j) := by
        simpa [g] using (ev (m i * j)).symm
      rw [eval]
      unfold term
      ring
    _ = _ := by
      have pos : (m i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      simpa [g, u, pos] using congrArg₂ (· - ·) (ev 1).symm (ev 0).symm

theorem falling (inv : Tendsto (fun i => (r i)⁻¹) L (𝓝 0))
    (stable : Tendsto (fun i => (r i)⁻¹ ^ m i) L (𝓝 0)) :
    Tendsto (fun i => x i 0) L (𝓝 0) := by
  simpa using (inv.zero_mul_isBoundedUnder_le h.bounded).sub (h.error stable)

theorem matched (inv : Tendsto (fun i => (r i)⁻¹) L (𝓝 1))
    (stable : Tendsto (fun i => (r i)⁻¹ ^ m i) L (𝓝 1)) :
    Tendsto (fun i => x i 1 - x i 0) L (𝓝 0) := by
  have tmp : Tendsto (fun i => 1 - (r i)⁻¹) L (𝓝 0) := by
    simpa using tendsto_const_nhds (x := (1 : ℂ)) |>.sub inv
  simpa [sub_mul] using (tmp.zero_mul_isBoundedUnder_le h.bounded).add (h.error stable)

theorem rising_semisimple (zero : d = 0) (small : Tendsto r L (𝓝 0)) :
    Tendsto (fun i => x i 1) L (𝓝 0) := by
  apply (small.zero_mul_isBoundedUnder_le (h.samples 0 (Nat.zero_le d))).congr
  intro i
  obtain ⟨f, deg, ev⟩ := h.poly i
  have eqn : (r i)⁻¹ ^ 1 * x i 1 = (r i)⁻¹ ^ 0 * x i 0 := by
    rw [ev, ev, eq_C_of_natDegree_le_zero (deg.trans zero.le)]
    simp
  rw [pow_one, pow_zero, one_mul] at eqn
  rw [Nat.mul_zero, ← eqn, mul_inv_cancel_left₀ (h.ne i)]

end Readings

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
