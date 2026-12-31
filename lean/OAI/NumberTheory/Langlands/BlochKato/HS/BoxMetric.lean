module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Box
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Box metric facts

CAT(0) convexity gives a Lipschitz constant on each coordinate line,
controlled by edge lengths. The order of interpolation need not agree with
the coordinate direction being tested.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

variable {n : ℕ}

lemma inCube_iff_mem_Icc (p : Fin n → ℝ) :
    InCube p ↔ p ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
  forall_and

lemma InCube.update {p : Fin n → ℝ} (hp : InCube p) (i) {t}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : InCube (Function.update p i t) := by
  intro j
  by_cases h : j = i
  · subst j; simpa only [Function.update_self] using ht
  · rw [Function.update_of_ne h]; exact hp _

namespace Box

open Langlands

variable {X : Type*} [PseudoMetricSpace X] {s : ℝ}

/-- Restrict the first parameter. -/
def face (v : Box (n+1) X) (b : Bool) : Box n X := fun a => v (Fin.cons b a)

lemma eval_succ (v : Box (n+1) X) (p) :
    v.eval p = interp ((v.face false).eval (fun i => p i.succ))
      ((v.face true).eval (fun i => p i.succ)) (p 0) := by rw [eval]; rfl

lemma Edges.face {v : Box (n+1) X} (h : v.Edges s) (b : Bool) :
    (v.face b).Edges s := by
  intro a i
  simpa only [Box.face, ← Fin.cons_update] using h (Fin.cons b a) i.succ

variable [CAT0 X]

private lemma endpoints {x y x' y' : X} (t : ℝ)
    (hx : dist x x' ≤ s) (hy : dist y y' ≤ s) :
    dist (interp x y t) (interp x' y' t) ≤ s := by
  let q := max 0 (min t 1)
  have q0 : 0 ≤ q := le_max_left ..
  have q1 : q ≤ 1 := max_le zero_le_one (min_le_right ..)
  rw [← interp_clamp _ _ t, ← interp_clamp x' _ t]
  refine (dist_interp_interp_le _ _ _ _ q0 q1).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr q1))
    (mul_le_mul_of_nonneg_left hy q0)).trans ?_
  exact le_of_eq (by ring)

private lemma parameter (x y : X) (t u : ℝ) :
    dist (interp x y t) (interp x y u) ≤ |t-u| * dist x y := by
  rw [← interp_clamp _ _ t, ← interp_clamp _ _ u,
    dist_interp_interp _ _ (le_max_left ..) (max_le zero_le_one (min_le_right ..))
      (le_max_left ..) (max_le zero_le_one (min_le_right ..))]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  rw [max_comm 0, max_comm (0:ℝ)]
  refine (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

lemma dist_eval_le {v w : Box n X} (h : ∀ a, dist (v a) (w a) ≤ s) (p) :
    dist (v.eval p) (w.eval p) ≤ s := by
  induction n with
  | zero => rw [eval, eval]; exact h _
  | succ n ih =>
    rw [eval, eval]
    exact endpoints _ (ih (fun _ => h _) _) (ih (fun _ => h _) _)

lemma Edges.dist_eval_le {v : Box n X} (h : v.Edges s) (p q) :
    dist (v.eval p) (v.eval q) ≤ (∑ i, |p i - q i|) * s := by
  induction n with
  | zero => rw [eval, eval]; simp
  | succ n ih =>
    rw [eval_succ, eval_succ, Fin.sum_univ_succ, add_mul]
    refine (dist_triangle _ _ _).trans (add_le_add ((parameter _ _ _ (q 0)).trans ?_)
      (endpoints _ (ih (h.face false) _ _) (ih (h.face true) _ _)))
    refine mul_le_mul_of_nonneg_left (Box.dist_eval_le (fun a => ?_) _) (abs_nonneg _)
    simpa only [Fin.update_cons_zero, Box.face] using h (Fin.cons false a) 0

lemma Edges.dist_update_le {v : Box n X} (h : v.Edges s) (p) (i) (t u) :
    dist (v.eval (Function.update p i t)) (v.eval (Function.update p i u)) ≤ |t-u| * s := by
  refine (h.dist_eval_le _ _).trans ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [Function.update_self, le_refl]
  · intro j _ hji
    simp only [Function.update_of_ne hji, sub_self, abs_zero]

lemma continuous_eval (v : Box n X) : Continuous v.eval := by
  induction n with
  | zero => simp only [eval]; exact continuous_const
  | succ n ih =>
    rw [show v.eval = _ from funext (eval_succ v)]
    have c : Continuous (fun p : Fin (n+1) → ℝ => fun i => p (Fin.succ i)) :=
      continuous_pi fun _ => continuous_apply _
    exact ((ih _).comp c).interp ((ih _).comp c) (continuous_apply 0)

end Box
end OAI.NumberTheory.Langlands.BlochKato.HS
