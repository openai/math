module
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Grid

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Finset
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

section Positions

variable (v : ι → E)

/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ) : E := ∑ i, ((x i : ℝ) / n) • v i

/-- Sum of lengths; bounds distance used through the box. -/
def extent : ℝ := ∑ i, ‖v i‖

omit [InnerProductSpace ℝ E] in
lemma extent_nonneg : 0 ≤ extent v := sum_nonneg fun _ _ => norm_nonneg _

omit [InnerProductSpace ℝ E] in
lemma norm_le_extent (i : ι) : ‖v i‖ ≤ extent v :=
  single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (mem_univ _)

lemma pos_add (n : ℕ) (x y : ι → ℕ) : pos v n (x + y) = pos v n x + pos v n y := by
  simp [pos, add_div, add_smul, sum_add_distrib]

lemma pos_step (n : ℕ) (i : ι) (k : ℕ) :
    pos v n (step i k) = ((k : ℝ) / n) • v i := by
  unfold pos
  rw [sum_eq_single i]
  · rw [step_self]
  · intro j _ h
    simp [step_of_ne h]
  · simp

lemma dist_pos_step (n : ℕ) (x : ι → ℕ) (i : ι) (k : ℕ) :
    dist (pos v n x) (pos v n (x + step i k)) = ((k : ℝ) / n) * ‖v i‖ := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, pos_step,
    norm_smul, Real.norm_of_nonneg (by positivity)]

lemma norm_pos (hx : x ∈ box ι m) (n : ℕ) :
    ‖pos v n x‖ ≤ ((m : ℝ) / n) * extent v := by
  refine (norm_sum_le ..).trans ?_
  rw [extent, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact mem_box.mp hx i

lemma norm_pos_self (hn : 0 < n) (hx : x ∈ box ι n) : ‖pos v n x‖ ≤ extent v := by
  simpa [show (n : ℝ) ≠ 0 by positivity] using norm_pos v hx n

lemma dist_pos_add (x : ι → ℕ) (hy : y ∈ box ι m) (n : ℕ) :
    dist (pos v n x) (pos v n (x + y)) ≤ ((m : ℝ) / n) * extent v := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left]
  exact norm_pos v hy n

end Positions

section Cells

variable {b : ℕ}

lemma cell_dist (hb : 0 < b) (v : ι → E) (n : ℕ) (x : ι → ℕ) :
    dist (pos v n (cell b x)) (pos v (n * b) x) ≤ (n : ℝ)⁻¹ * extent v := by
  let y : ι → ℕ := fun i => cell b x i * b
  let z : ι → ℕ := fun i => x i % b
  have py : pos v n (cell b x) = pos v (n * b) y := by
    simp [pos, y, mul_div_mul_right _ _ (show (b : ℝ) ≠ 0 by positivity)]
  have hz : z ∈ box ι b := mem_box.mpr fun _ => (Nat.mod_lt _ hb).le
  have e : y + z = x := by
    ext i
    change (x i / b) * b + _ = _
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ..
  rw [py]
  have := dist_pos_add v y hz (n * b)
  rw [e, Nat.cast_mul, div_mul_eq_div_div_swap, div_self (by positivity), one_div] at this
  exact this

end Cells

variable (r b : Batch)

/-- Reference placement. -/
def refPos (v : ι → E) : Boundary ι r → E
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n : ℝ) • v i
  | .inr none => Classical.epsilon (fun x => ‖x‖ = 1)

variable {r b}

lemma ref_anchor (v : ι → E) (hx : x ∈ box ι (r.side + 1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor, refPos, val_clip hx]

lemma ref_unit [Nontrivial E] (r) (v : ι → E) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simpa [pos, refPos] using Classical.epsilon_spec (exists_norm_eq E zero_le_one)

lemma ref_pins (v : ι → E) (c : Cell ι r) (z : Corner ι) :
    dist (refPos r v (anchor r c.val)) (refPos r v (pins c z)) ≤ r.h ^ 2 * extent v := by
  rw [ref_anchor _ (cell_plus c), pins, ref_anchor _ (pins_mem c z), ← r.inv_side]
  simpa only [Nat.cast_one, one_div] using dist_pos_add v c.val z.property r.side

end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
