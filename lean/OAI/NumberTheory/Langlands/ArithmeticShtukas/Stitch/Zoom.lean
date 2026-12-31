module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Topology.Instances.Rat
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Uniform aperture interpolation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open Polynomial Filter Topology

/-- Positive aperture samples shrinking to zero. -/
structure Zoom where
  a : ℕ → ℚ
  positive : ∀ n, 0 < a n
  shrinks : Tendsto a atTop (𝓝 0)
  decreasing : StrictAnti a

namespace Zoom

def tipped (z : Zoom) (d : ℕ) (f : ℕ → ℝ) (l : ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval 0 = l ∧ ∀ n, p.eval (z.a n : ℝ) = f n

variable {z : Zoom} {d : ℕ} {f g : ℕ → ℝ} {l m : ℝ}

lemma exists_good {P : ℚ → Prop} (h : ∀ᶠ a in 𝓝[>] (0:ℚ), P a) :
    ∃ z : Zoom, ∀ n, P (z.a n) := by
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < r at hr
  obtain ⟨u,dec,hu,t⟩ := exists_seq_strictAnti_tendsto' hr
  exact ⟨⟨u, fun n => (hu n).1, t, dec⟩, fun n => H (hu n)⟩

lemma tipped.zero : z.tipped d (fun _ => 0) 0 :=
  ⟨0, by simp, by simp, by simp⟩

lemma tipped.add (h : z.tipped d f l) (k : z.tipped d g m) :
    z.tipped d (fun n => f n + g n) (l+m) := by
  obtain ⟨p,hp,rfl,e⟩ := h; obtain ⟨q,hq,rfl,e'⟩ := k
  exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,eval_add,fun n => by rw [eval_add,e,e']⟩

lemma tipped.mul_left (h : z.tipped d f l) (c : ℝ) :
    z.tipped d (fun n => c * f n) (c*l) := by
  obtain ⟨p,hp,rfl,e⟩ := h
  exact ⟨C c * p,(natDegree_C_mul_le ..).trans hp,by simp,by simp [e]⟩

lemma tipped.sum {ι : Type*} [Fintype ι] {v : ι → ℕ → ℝ} {w : ι → ℝ}
    (h : ∀ i, z.tipped d (v i) (w i)) :
    z.tipped d (fun n => ∑ i, v i n) (∑ i, w i) := by
  classical
  suffices ∀ s : Finset ι, z.tipped d (fun n => ∑ i ∈ s, v i n) (∑ i ∈ s, w i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tipped.zero
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

lemma shrinks' (z : Zoom) : Tendsto (fun n => (z.a n : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Rat.continuous_coe_real.tendsto _).comp (show Tendsto z.a _ (𝓝 0) from z.shrinks)

lemma tipped.tendsto (h : z.tipped d f l) : Tendsto f atTop (𝓝 l) := by
  obtain ⟨p,-,rfl,e⟩ := h
  simp_rw [← funext e]
  exact (p.continuous.tendsto _).comp z.shrinks'

lemma uniform (z : Zoom) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {f l}, z.tipped d f l → ∀ {M : ℝ}, (∀ k, |f k| ≤ M) →
      |f n - l| ≤ ε * M := by
  let s := Finset.range (d+1)
  let x := fun n => (z.a n : ℝ)
  let B := Lagrange.basis s x
  have inj : Function.Injective x := Rat.cast_injective.comp z.decreasing.injective
  have t (k) : Tendsto (fun n => |(B k).eval (x n) - (B k).eval 0|) atTop (𝓝 0) := by
    have t : Tendsto (fun n => (B k).eval (x n)) atTop (𝓝 ((B k).eval 0)) :=
      ((B k).continuous.tendsto _).comp z.shrinks'
    simpa using (t.sub_const ((B k).eval 0)).abs
  have st : Tendsto (fun n => ∑ k ∈ s, |(B k).eval (x n) - (B k).eval 0|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun k _ => t k)
  filter_upwards [st.eventually (gt_mem_nhds he)] with n hn f l tr M hM
  obtain ⟨p,deg,rfl,e⟩ := tr
  have low : p.degree < (s.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (by simpa [s] using deg : p.natDegree < s.card))
  rw [← e n, Lagrange.eq_interpolate_of_eval_eq f inj.injOn low (fun i _ => e i),
    Lagrange.interpolate_apply, eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs ..) (le_trans ?_
    (mul_le_mul_of_nonneg_right hn.le ((abs_nonneg _).trans (hM 0))))
  rw [mul_comm _ M, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eval_mul,eval_mul,eval_C,eval_C, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM i) (abs_nonneg _)

end Zoom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
