module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Tri.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Squared row bounds on lattice simplices

Here we pass from the coordinate secant estimate in a chamber to
row Lipschitz bounds for a common approximant. We interpolate
on mesh simplices; the approximant has a dither formula (`Tri.mean`),
so is canonical even when the chamber is not.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Set

variable {X : Type} [MetricSpace X]

structure Chamber (R : ℝ) (round : ℝ → ℝ → X → X) where
  m : ℕ
  mass : Fin m → ℝ
  mass_nonneg (i) : 0 ≤ mass i
  total : ∑ i, mass i = R
  point : (Fin m → ℝ) → X
  metric {x y} : Antitone x → Antitone y →
    dist (point x) (point y) ^ 2 = ∑ i, mass i * (x i - y i) ^ 2
  rnd {x δ} : Antitone x → 0 < δ → ∀ t, round δ t (point x) = point (Tri.rnd δ t ∘ x)

namespace Chamber

variable {R : ℝ} {round : ℝ → ℝ → X → X} (C : Chamber R round)

def ball (M : ℝ) : Set X :=
  C.point '' {x | Antitone x ∧ ∀ i, |x i| ≤ M}

lemma continuous_point : ContinuousOn C.point {x | Antitone x} := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous fun y : Fin C.m → ℝ => (∑ i, C.mass i * (y i - x i) ^ 2) := by fun_prop
  have h' := (h.sqrt.continuousWithinAt (s := {x | Antitone x}) (x := x)).tendsto
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero,
    Real.sqrt_zero] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← C.metric hy hx, Real.sqrt_sq dist_nonneg]

variable {C} {δ : ℝ} {k : Tri.Code C.m} {q q' : Fin C.m → ℝ}

def simplex (C : Chamber R round) (δ : ℝ) (k : Tri.Code C.m) : Set X :=
  (C.point ∘ k.score δ) '' k.weights

lemma compact (hδ : 0 < δ) (hk : k.Good) : IsCompact (C.simplex δ k) :=
  k.compact_weights.image_of_continuousOn
    (C.continuous_point.comp (k.continuous_score _).continuousOn
      (fun _ h => k.anti hk hδ h))

def node (C : Chamber R round) (δ : ℝ) (k : Tri.Code C.m) (s : Fin (C.m+1)) : X :=
  C.point (k.vertex δ s)

lemma node_mem (δ) (k : Tri.Code C.m) (s) : C.node δ k s ∈ C.simplex δ k :=
  ⟨_, k.corner_mem _, rfl⟩

private lemma d_formula (hδ : 0 < δ) (hk : k.Good) (hq : q ∈ k.weights) (hq' : q' ∈ k.weights) :
    dist (C.point (k.score δ q)) (C.point (k.score δ q')) ^ 2 =
      ∑ i, C.mass (k.π i) * δ ^ 2 * (q (k.π i) - q' (k.π i)) ^ 2 := by
  rw [C.metric (k.anti hk hδ hq) (k.anti hk hδ hq'), ← Equiv.sum_comp k.π]
  exact Finset.sum_congr rfl fun i _ => by unfold Tri.Code.score; ring

lemma dist_le (hδ : 0 < δ) (hk : k.Good) {x y : X}
    (hx : x ∈ C.simplex δ k) (hy : y ∈ C.simplex δ k) :
    dist x y ≤ √R * δ := by
  have hR : 0 ≤ R := C.total ▸ Finset.sum_nonneg (fun i _ => C.mass_nonneg i)
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨q', hq', rfl⟩ := hy
  apply le_of_sq_le_sq _ (by positivity)
  simp only [Function.comp_apply]
  rw [d_formula hδ hk hq hq', mul_pow, Real.sq_sqrt hR]
  have sum : ∑ i, C.mass (k.π i) * δ ^ 2 = R * δ ^ 2 := by
    rw [← Finset.sum_mul, Equiv.sum_comp k.π, C.total]
  rw [← sum]
  refine Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (mul_nonneg (C.mass_nonneg _) (sq_nonneg _)) ?_
  simpa using (sq_le_sq' (a := q (k.π i) - q' (k.π i)) (b := 1)
    (by linarith only [(hq.1 (k.π i)).1, (hq'.1 (k.π i)).2])
    (by linarith only [(hq.1 (k.π i)).2, (hq'.1 (k.π i)).1]))

lemma dist_node (hδ : 0 < δ) (hk : k.Good) (i : Fin C.m) :
    dist (C.node δ k i.succ) (C.node δ k i.castSucc) ^ 2 = C.mass (k.π i) * δ ^ 2 := by
  have a s : Antitone (k.vertex δ s) := k.anti hk hδ (k.corner_mem s)
  unfold node
  rw [C.metric (a _) (a _)]
  simp_rw [k.vertex_succ, add_sub_cancel_left]
  simp

end Chamber

def pl (round : ℝ → ℝ → X → X) (δ : ℝ) (w : X → ℝ) (x : X) :=
  Tri.mean (fun t => w (round δ t x))

namespace Chamber

variable {R : ℝ} {round : ℝ → ℝ → X → X} {C : Chamber R round}
    {δ : ℝ} {k : Tri.Code C.m} {q : Fin C.m → ℝ}
    {H : Type} [NormedAddCommGroup H]

def delta (C : Chamber R round) (δ : ℝ) (k : Tri.Code C.m) (W : X → H) (i : Fin C.m) :=
  W (C.node δ k i.succ) - W (C.node δ k i.castSucc)

def energy (C : Chamber R round) (δ : ℝ) (k : Tri.Code C.m) (W : X → H) :=
  ∑ i : Fin C.m, ‖C.delta δ k W i‖ ^ 2 / (C.mass (k.π i) * δ ^ 2)

lemma pl_eq (hδ : 0 < δ) (hk : k.Good) (hq : q ∈ k.weights) (w : X → ℝ) :
    pl round δ w (C.point (k.score δ q)) =
      w (C.node δ k 0) + ∑ i, q (k.π i) * C.delta δ k w i :=
  k.mean_eq hδ hq (fun s => w (C.node δ k s)) _ fun t _ h =>
    congrArg w ((C.rnd (k.anti hk hδ hq) hδ t).trans (congrArg C.point h))

lemma pl_node (hδ : 0 < δ) (hk : k.Good) (w : X → ℝ) :
    pl round δ w (C.node δ k 0) = w (C.node δ k 0) := by
  simpa [Tri.Code.corner] using! pl_eq hδ hk (k.corner_mem 0) w

lemma denom_nonneg (δ : ℝ) (k : Tri.Code C.m) (i) :
    0 ≤ C.mass (k.π i) * δ ^ 2 :=
  mul_nonneg (C.mass_nonneg _) (sq_nonneg _)

lemma energy_nonneg (δ : ℝ) (k : Tri.Code C.m) (W : X → H) :
    0 ≤ C.energy δ k W :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (denom_nonneg δ k _)

lemma lipschitz_pl (hδ : 0 < δ) (hk : k.Good) (w : X → ℝ) {x y : X}
    (hx : x ∈ C.simplex δ k) (hy : y ∈ C.simplex δ k) :
    dist (pl round δ w x) (pl round δ w y) ≤ √(C.energy δ k w) * dist x y := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨q', hq', rfl⟩ := hy
  simp only [Function.comp_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [pl_eq hδ hk hq, pl_eq hδ hk hq', Real.dist_eq, sq_abs, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, mul_pow, Real.sq_sqrt (energy_nonneg ..), energy,
    d_formula hδ hk hq hq']
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => div_nonneg (sq_nonneg _) (denom_nonneg ..))
    (fun _ _ => mul_nonneg (denom_nonneg ..) (sq_nonneg _)) fun i _ => ?_
  rw [← sub_mul, Real.norm_eq_abs, sq_abs]
  by_cases hz : C.mass (k.π i) * δ ^ 2 = 0
  · have d : C.delta δ k w i = 0 := by
      rw [← dist_node hδ hk i, sq_eq_zero_iff, dist_eq_zero] at hz
      rw [delta, hz, sub_self]
    simp [d]
  · rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ hz]
    exact le_of_eq (mul_comm ..)

lemma sum_row_le [NormedSpace ℝ H] {n}
    (W : X → H) (L : H →ₗ[ℝ] Fin n → ℝ)
    (h : ∀ z, ∑ i, L z i ^ 2 ≤ ‖z‖ ^ 2) :
    ∑ i, C.energy δ k (fun x => L (W x) i) ≤ C.energy δ k W := by
  unfold energy
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (denom_nonneg ..)
  simpa [delta] using h (C.delta δ k W j)

/-- Unscaled estimate: the sum of squared increments on lattice chains
divided by squared lengths of the steps, compared to budget at first vertex. -/
def Secant (C : Chamber R round) (W : X → H) (B : ℝ → X → ℝ) : Prop :=
  ∀ δ, 0 < δ → ∀ k : Tri.Code C.m, k.Good → C.energy δ k W ≤ B δ (C.node δ k 0)

end Chamber

end OAI.NumberTheory.Langlands.BlochKato.HS
