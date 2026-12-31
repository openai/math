module

public import OAI.NumberTheory.Langlands.Concave.Perturb
public import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Tax as a penalty

Concavity preserved. Slope change bounded by radial speed in both
directions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]

def debit (f : Concave X) (a : ℝ) (o : X) : Concave X :=
  f.perturb fun x => -(a * dist o x ^ 2 / 2)

@[simp] lemma debit_dom (f : Concave X) (a o) : (f.debit a o).dom = f.dom := rfl

variable [CAT0 X] {f : Concave X} {a s : ℝ} {o x : X}

lemma debit_apply (ha : 0 ≤ a) :
    f.debit a o x = f x - a * dist o x ^ 2 / 2 := by
  rw [debit, f.perturb_apply (by fun_prop), sub_eq_add_neg]
  refine ⟨f.concave.1, ?_⟩
  intro x hx y hy t ht ht'
  dsimp only
  rw [dist_comm o x, dist_comm o y, dist_comm o]
  have d := (dist_interp_sq_le x y o ht ht').trans
    (sub_le_self _ (mul_nonneg (mul_nonneg ht (by linarith)) (sq_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_left d ha, f.concave.2 hx hy ht ht']

lemma SlopeLe.debit (h : f.SlopeLe x s) (ha : 0 ≤ a) (o : X) :
    (f.debit a o).SlopeLe x (s + a * dist o x) := by
  refine ⟨h.mem, add_nonneg h.nonneg (by positivity), ?_⟩
  intro y hy
  rw [debit_apply ha, debit_apply ha]
  have : dist o x ^ 2 - dist o y ^ 2 ≤ 2 * dist o x * dist x y := by
    nlinarith only [sq_nonneg (dist o x - dist o y),
      mul_le_mul_of_nonneg_left (dist_triangle_right o x y) (show 0 ≤ dist o x from dist_nonneg)]
  linarith only [mul_le_mul_of_nonneg_left this ha, h.le hy]

open _root_.Filter Topology

lemma SlopeLe.undebit (h : (f.debit a o).SlopeLe x s) (ha : 0 ≤ a) :
    f.SlopeLe x (s + a * dist o x) := by
  refine ⟨h.mem, add_nonneg h.nonneg (by positivity), ?_⟩
  intro y hy
  suffices f y - f x ≤ (s + a * dist o x) * dist x y + a * 0 * dist x y ^ 2 / 2 by
    simpa using this
  refine ge_of_tendsto
    (f := fun t => (s + a * dist o x) * dist x y + a * t * dist x y ^ 2 / 2)
    (x := 𝓝[>] (0 : ℝ)) (ContinuousWithinAt.tendsto (by fun_prop)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t (ht : 0 < t) (ht' : t ≤ 1)
  have i := h.le (f.concave.1 h.mem hy ht.le ht')
  have d : dist x (interp x y t) = t * dist x y := by
    rw [dist_comm, dist_interp_left x y ht.le ht']
  rw [debit_apply ha, debit_apply ha, d] at i
  have u := pow_le_pow_left₀ dist_nonneg (dist_triangle o x (interp x y t)) 2
  rw [d] at u
  exact le_of_mul_le_mul_left (by
    linarith only [i, f.concave.2 h.mem hy ht.le ht', mul_le_mul_of_nonneg_left u ha]) ht

