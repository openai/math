module

public import OAI.NumberTheory.Langlands.Concave.Moreau
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Small potential perturbations

Absolute error control relative to radius suffices to control
Moreau values and proximal outputs.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X] [Zero X] {s t : Set X}

/-- Error converging linearly relative to distance from zero. -/
@[expose] def Wobble (s : Set X) (f : X → ℝ) (g : ℕ → X → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ x ∈ s, |g n x - f x| ≤ c n * dist x 0

namespace Wobble

variable {f f' : X → ℝ} {g g' : ℕ → X → ℝ}

lemma restrict (h : Wobble s f g) (e : t ⊆ s) : Wobble t f g :=
  let ⟨_,l,k⟩ := h
  ⟨_,l,fun n x hx => k n x (e hx)⟩

lemma refl (s : Set X) (f : X → ℝ) : Wobble s f (fun _ => f) :=
  ⟨_,tendsto_const_nhds,by simp⟩

lemma congr (h : Wobble s f g) (e : Set.EqOn f f' s)
    (d : ∀ n, Set.EqOn (g n) (g' n) s) : Wobble s f' g' :=
  let ⟨_,l,k⟩ := h
  ⟨_,l,fun n x hx => by rw [← d n hx,← e hx]; exact k n x hx⟩

lemma add (h : Wobble s f g) (k : Wobble s f' g') :
    Wobble s (fun x => f x + f' x) (fun n x => g n x + g' n x) := by
  obtain ⟨a,l,p⟩ := h
  obtain ⟨b,m,q⟩ := k
  refine ⟨fun n => a n + b n, by simpa using l.add m, fun n x hx => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (p n x hx) (q n x hx))

lemma mul (h : Wobble s f g) {r : ℝ} (hr : 0 ≤ r) :
    Wobble s (fun x => r * f x) (fun n x => r * g n x) := by
  obtain ⟨a,l,p⟩ := h
  refine ⟨fun n => r * a n, by simpa using l.const_mul r, fun n x hx => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p n x hx) hr

lemma sum {ι : Type*} {u : Finset ι} {f : ι → X → ℝ} {g : ι → ℕ → X → ℝ}
    (h : ∀ j ∈ u, Wobble s (f j) (g j)) :
    Wobble s (fun x => ∑ j ∈ u, f j x) (fun n x => ∑ j ∈ u, g j n x) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact refl ..
  | @insert _ _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma tendsto (h : Wobble s f g) {x} (hx : x ∈ s) :
    Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨a,l,p⟩ := h
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => p n x hx)
    (by simpa using l.mul_const (dist x 0))

variable [CAT0 X] [CompleteSpace X] {f : Concave X} {g : ℕ → Concave X} {t : ℝ}

lemma M (h : Wobble f.dom f (fun n => g n)) (d : ∀ n, (g n).dom = f.dom) (x : X) (ht : 0 < t) :
    Tendsto (fun n => (g n).M t x) atTop (𝓝 (f.M t x)) := by
  let y := f.prox t x
  have hy := f.prox_mem ht x
  have low := (h.tendsto hy).sub_const (dist x y^2 / (2*t))
  rw [← f.M_eq ht x] at low
  obtain ⟨a,l,p⟩ := h
  have high : Tendsto (fun n => f.M t x + |a n| * dist y 0 + t * |a n|^2/2)
      atTop (𝓝 (f.M t x)) := by
    simpa using ((l.abs.mul_const (dist y 0)).const_add (f.M t x)).add
      (((l.abs.pow 2).const_mul t).div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low high
    (fun n => (g n).le_M ht x ((d n).symm ▸ hy)) ?_
  intro n
  beta_reduce
  rw [(g n).M_eq ht x]
  let z := (g n).prox t x
  have hz : z ∈ f.dom := d n ▸ (g n).prox_mem ht x
  have u := ((abs_le.mp (p n z hz)).2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)).trans
    (mul_le_mul_of_nonneg_left (dist_triangle z y 0) (abs_nonneg _))
  rw [dist_comm z y] at u
  have b : |a n| * dist y z ≤ dist y z ^ 2 / (2*t) + t * |a n|^2/2 := by
    field_simp
    linear_combination sq_nonneg (dist y z - t * |a n|)
  linear_combination u + b + f.gap ht x hz

lemma prox (h : Wobble f.dom f (fun n => g n)) (d : ∀ n, (g n).dom = f.dom)
    (x : X) (ht : 0 < t) :
    Tendsto (fun n => dist ((g n).prox t x) (f.prox t x)) atTop (𝓝 0) := by
  have hy := f.prox_mem ht x
  have low := (h.tendsto hy).sub_const (dist x (f.prox t x)^2 / (2*t))
  rw [← f.M_eq ht x] at low
  have l := (((h.M d x ht).sub low).mul_const (2*t)).sqrt
  rw [sub_self,zero_mul,Real.sqrt_zero] at l
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) l
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (by positivity)).mp
    (le_sub_iff_add_le'.mpr ((g n).gap ht x ((d n).symm ▸ hy))))

end Wobble
end OAI.NumberTheory.Langlands.BlochKato
