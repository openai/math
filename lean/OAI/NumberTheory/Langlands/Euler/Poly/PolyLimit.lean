module
public import OAI.NumberTheory.Langlands.Euler.Poly.PolyNorm
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Polynomial limits and interpolation on bounded degree
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Euler.Poly
open Polynomial
open scoped CoeffNorm
open Set Filter Topology

variable {α : Type*} {l : Filter α} {p q : ℂ[X]} {d : ℕ}

theorem tendsto_coeff {f : α → ℂ[X]} (h : Tendsto f l (𝓝 p)) (i : ℕ) :
    Tendsto (fun x => (f x).coeff i) l (𝓝 (p.coeff i)) :=
  (continuous_coeff i).continuousAt.tendsto.comp h

theorem degree_limit [l.NeBot] {f : α → ℂ[X]} (h : Tendsto f l (𝓝 p))
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d) : p.natDegree ≤ d :=
  (closed_degree d).mem_of_tendsto h bd

theorem tendsto_of_coeff {f : α → ℂ[X]} (hp : p.natDegree ≤ d)
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d)
    (h : ∀ i ≤ d, Tendsto (fun x => (f x).coeff i) l (𝓝 (p.coeff i))) :
    Tendsto f l (𝓝 p) := by
  rw [← chop_eq hp, chop]
  have e : (fun x => chop d (f x)) =ᶠ[l] f := bd.mono fun _ => chop_eq
  rw [← tendsto_congr' e]
  exact tendsto_finsetSum _ fun i hi =>
    (continuous_C_mul _).continuousAt.tendsto.comp (h i (by simpa using hi))

theorem tendsto_eval {f : α → ℂ[X]} {g : α → ℂ} {z : ℂ}
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d) (h : Tendsto f l (𝓝 p)) (t : Tendsto g l (𝓝 z)) :
    Tendsto (fun x => (f x).eval (g x)) l (𝓝 (p.eval z)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rw [← chop_eq (degree_limit h bd)]
  have e : (fun x => (chop d (f x)).eval (g x)) =ᶠ[l] (fun x => (f x).eval (g x)) := by
    filter_upwards [bd] with _ hx using by rw [chop_eq hx]
  rw [← tendsto_congr' e]
  simp only [chop, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact tendsto_finsetSum _ fun i _ => (tendsto_coeff h i).mul (t.pow i)

theorem tendsto_derivative {f : α → ℂ[X]}
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d) (h : Tendsto f l (𝓝 p)) :
    Tendsto (fun x => derivative (f x)) l (𝓝 (derivative p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have le {q : ℂ[X]} (b : q.natDegree ≤ d) : (derivative q).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  apply tendsto_of_coeff (le (degree_limit h bd)) (bd.mono fun _ => le)
  intro i _
  simp only [coeff_derivative]
  exact (tendsto_coeff h _).mul_const _

theorem tendsto_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ℂ[X] →ₗ[ℂ] E) {f : α → ℂ[X]}
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d) (h : Tendsto f l (𝓝 p)) :
    Tendsto (fun x => L (f x)) l (𝓝 (L p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rw [← chop_eq (degree_limit h bd)]
  have e : (fun x => L (chop d (f x))) =ᶠ[l] (fun x => L (f x)) := by
    filter_upwards [bd] with _ hx using by rw [chop_eq hx]
  rw [← tendsto_congr' e]
  simp only [chop, ← smul_eq_C_mul, map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ => (tendsto_coeff h i).smul_const _

theorem tendsto_mul_left {f g : α → ℂ[X]}
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d)
    (h : Tendsto f l (𝓝 p)) (t : Tendsto g l (𝓝 q)) :
    Tendsto (fun x => f x * g x) l (𝓝 (p * q)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rw [← chop_eq (degree_limit h bd)]
  have e : (fun x => chop d (f x) * g x) =ᶠ[l] (fun x => f x * g x) := by
    filter_upwards [bd] with _ hx using by rw [chop_eq hx]
  rw [← tendsto_congr' e]
  simp only [chop, ← smul_eq_C_mul, Finset.sum_mul, smul_mul_assoc]
  exact tendsto_finsetSum _ fun i _ => (tendsto_coeff h i).smul
    ((continuous_const_mul_poly _).continuousAt.tendsto.comp t)

theorem tendsto_power {f : α → ℂ[X]} (n : ℕ)
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d)
    (h : Tendsto f l (𝓝 p)) :
    Tendsto (fun x => f x ^ n) l (𝓝 (p ^ n)) := by
  induction n with
  | zero => simp only [pow_zero]; exact tendsto_const_nhds
  | succ n ih =>
    simp_rw [pow_succ']
    exact tendsto_mul_left bd h ih

private theorem interpolation (d : ℕ) (s : Finset ℂ) (hs : d < s.card) :
    ∃ b : ℂ → ℂ[X], ∀ p : ℂ[X], p.natDegree ≤ d →
      p = ∑ z ∈ s, C (p.eval z) * b z := by
  classical
  refine ⟨Lagrange.basis s id, fun p hp => ?_⟩
  have h : p.degree < (s.card : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt hp hs)
  simpa [Lagrange.interpolate_apply] using Lagrange.eq_interpolate (Set.injOn_id _) h

theorem norm_le_samples (d : ℕ) (s : Finset ℂ) (hs : d < s.card) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℂ[X], p.natDegree ≤ d → ∀ M : ℝ,
      (∀ z ∈ s, ‖p.eval z‖ ≤ M) → ‖p‖ ≤ K * M := by
  obtain ⟨b, h⟩ := interpolation d s hs
  refine ⟨1 + ∑ z ∈ s, ‖b z‖, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),  fun p hp M hm => ?_⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have m0 := (norm_nonneg _).trans (hm z hz)
  rw [h p hp, add_mul, one_mul, Finset.sum_mul]
  refine le_trans ?_ (le_add_of_nonneg_left m0)
  refine norm_sum_le_of_le _ fun w hw => ?_
  rw [norm_C_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hm w hw) (norm_nonneg _)

theorem norm_le_values (d : ℕ) (s : Set ℂ) (hs : s.Infinite) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℂ[X], p.natDegree ≤ d → ∀ M : ℝ,
      (∀ z ∈ s, ‖p.eval z‖ ≤ M) → ‖p‖ ≤ K * M := by
  obtain ⟨t, ht, hcard⟩ := hs.exists_subset_card_eq (d+1)
  obtain ⟨K, Kp, h⟩ := norm_le_samples d t (by omega)
  exact ⟨K, Kp, fun p hp M hm => h p hp M fun z hz => hm z (ht hz)⟩

theorem tendsto_of_samples {f : α → ℂ[X]} (hp : p.natDegree ≤ d)
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d)
    (s : Finset ℂ) (hs : d < s.card)
    (h : ∀ z ∈ s, Tendsto (fun x => (f x).eval z) l (𝓝 (p.eval z))) :
    Tendsto f l (𝓝 p) := by
  obtain ⟨b, e⟩ := interpolation d s hs
  have eq : f =ᶠ[l] fun x => ∑ z ∈ s, C ((f x).eval z) * b z :=
    bd.mono fun _ => e _
  rw [tendsto_congr' eq, e p hp]
  exact tendsto_finsetSum _ fun z hz =>
    (continuous_C_mul _).continuousAt.tendsto.comp (h z hz)

theorem tendsto_of_values {f : α → ℂ[X]} (hp : p.natDegree ≤ d)
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ z ∈ s, Tendsto (fun x => (f x).eval z) l (𝓝 (p.eval z))) :
    Tendsto f l (𝓝 p) := by
  obtain ⟨t, ht, hcard⟩ := hs.exists_subset_card_eq (d+1)
  exact tendsto_of_samples hp bd t (by omega) (fun z hz => h z (ht hz))

theorem tendsto_comp {f g : α → ℂ[X]} {k : ℕ}
    (bf : ∀ᶠ x in l, (f x).natDegree ≤ d)
    (bg : ∀ᶠ x in l, (g x).natDegree ≤ k)
    (h : Tendsto f l (𝓝 p)) (t : Tendsto g l (𝓝 q)) :
    Tendsto (fun x => (f x).comp (g x)) l (𝓝 (p.comp q)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  apply tendsto_of_values (d := d*k) _ _ univ infinite_univ
  · intro z _
    simp only [eval_comp]
    exact tendsto_eval bf h (tendsto_eval bg t tendsto_const_nhds)
  · exact natDegree_comp_le.trans
      (Nat.mul_le_mul (degree_limit h bf) (degree_limit t bg))
  · filter_upwards [bf, bg] with x hx hy using natDegree_comp_le.trans (Nat.mul_le_mul hx hy)

theorem tendsto_zoom {f : α → ℂ[X]} {a b : ℂ} {u v : α → ℂ}
    (bd : ∀ᶠ x in l, (f x).natDegree ≤ d)
    (h : Tendsto f l (𝓝 p)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun x => zoom (u x) (v x) (f x)) l (𝓝 (zoom a b p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  apply tendsto_of_values (degree_zoom (degree_limit h bd) _ _)
    (bd.mono fun _ hx => degree_zoom hx _ _) univ infinite_univ
  intro z _
  simp only [eval_zoom]
  exact tendsto_eval bd h (hu.add (hv.mul_const z))

theorem norm_le_disk (d : ℕ) (a : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℂ[X], p.natDegree ≤ d → ∀ M : ℝ,
      (∀ z, ‖z-a‖ < r → ‖p.eval z‖ ≤ M) → ‖p‖ ≤ K * M :=
  norm_le_values d {z | ‖z-a‖ < r} (infinite_of_mem_nhds a (by
    simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds a hr))

theorem norm_zoom_le_disk (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℂ[X], p.natDegree ≤ d → ∀ (a b : ℂ), b ≠ 0 → ∀ M : ℝ,
      (∀ z, ‖z-a‖ < ‖b‖ → ‖p.eval z‖ ≤ M) → ‖zoom a b p‖ ≤ K * M := by
  obtain ⟨K, Kp, h⟩ := norm_le_disk d 0 1 one_pos
  refine ⟨K, Kp, fun p hp a b hb M hm => h _ (degree_zoom hp a b) M fun z hz => ?_⟩
  rw [eval_zoom]
  apply hm
  simpa using mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hb)

theorem compact (d : ℕ) (R : ℝ) :
    IsCompact {p : ℂ[X] | p.natDegree ≤ d ∧ ‖p‖ ≤ R} := by
  let s := {x : ℕ → ℂ | ∀ i, x i ∈ Metric.closedBall 0 R}
  let g (x : ℕ → ℂ) := ∑ i ∈ Finset.range (d+1), C (x i) * X^i
  have cs : IsCompact s := isCompact_pi_infinite (fun _ => isCompact_closedBall 0 R)
  have cg : Continuous g :=
    continuous_finsetSum _ fun i _ => (continuous_C_mul _).comp (continuous_apply i)
  apply (cs.image cg).of_isClosed_subset
  · exact (closed_degree d).inter (isClosed_le continuous_norm continuous_const)
  · rintro p ⟨hp, hq⟩
    exact ⟨p.coeff, fun i => by simpa using (norm_coeff_le_poly p i).trans hq, chop_eq hp⟩

end OAI.NumberTheory.Langlands.Euler.Poly
