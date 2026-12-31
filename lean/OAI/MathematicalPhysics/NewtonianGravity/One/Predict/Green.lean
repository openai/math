module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Summing inwards and solving at the center

Half-chain solver, Paper I §§ZB.2, ZC.2. The independent variable is the encounter
index, increasing outwards on *either* half. The unknowns at each encounter are a pair
of reals (roll correction, weighted axial component). After removing a primitive
of the limiting roll increments and factoring out a simple diagonal transfer, the
remaining increments are summable; their Lipschitz costs sum to less than 1.
Consequently we can both solve on the whole half and do parallel approximate solves
by Picard iteration after explicitly summing against the diagonal kernel.
This plays the role of §ZC.2's affine correction/Newton iteration.

We also give a similar Picard scheme for solving at the center, exploiting
triangularity of the limiting equations.

Main results (in `OAI.MathematicalPhysics.NewtonianGravity.One.Predict`):

* `Green.Bounds.step`, `Green.Bounds.compare`, `Green.Bounds.approx_error`:
  propagation identity, perturbation bound, and finite solver accuracy for the
  exact inward solution `Green.sol` on one half.
* `Tri.Regular.root_eq`, `Tri.Regular.approx_error`: the exact solution
  `Tri.root` at the center and accuracy of its approximation with noisy inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Predict

/-- Two reals with the max norm. -/
abbrev Duo := ℝ × ℝ

namespace Green

/-- Budget for all finite subsums in the tail beginning at `i`. -/
def Cost (i : ℕ) (w : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ j ∈ s, i ≤ j) → ∑ j ∈ s, w j ≤ B

/-- Diagonal transfer of discrepancy, from encounter `j` to `i ≤ j`. -/
def transfer (U : ℕ → ℝ) (i j : ℕ) (x : Duo) : Duo :=
  (x.1, U i / U j * x.2)

/-- One simultaneous Picard correction. `e j` is the increment left after
subtracting the linear transfer from the step at flight `j`. -/
def update (U : ℕ → ℝ) (e : ℕ → Duo → Duo) (x : ℕ → Duo) (i : ℕ) : Duo :=
  ∑' k, transfer U i (i + k) (e (i + k) (x (i + k + 1)))

/-- Hypothesis for summing discrepancies from infinity by contraction. -/
structure Bounds (U : ℕ → ℝ) (e : ℕ → Duo → Duo) (B : ℝ) (lip : ℕ → ℝ) : Prop where
  Upos : ∀ i, 0 < U i
  mono : Monotone U
  cost (x : ℕ → Duo) : Cost 0 (fun i => ‖e i (x (i + 1))‖) B
  lip_nonneg : ∀ i, 0 ≤ lip i
  change (i : ℕ) (x y : Duo) : ‖e i x - e i y‖ ≤ lip i * ‖x - y‖
  small : Cost 0 lip (1 / 2)

/-- Canonical exact solution (arbitrary unless the bounds hold). -/
def sol (U : ℕ → ℝ) (e : ℕ → Duo → Duo) : ℕ → Duo :=
  Classical.epsilon fun x => x = update U e x

/-! ## Budgets -/

namespace Cost
variable {i j : ℕ} {v w : ℕ → ℝ} {A B : ℝ}

lemma nonneg (h : Cost i w B) : 0 ≤ B := by
  have := h ∅ (by simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true])
  rwa [Finset.sum_empty] at this

lemma zero : Cost i (fun _ => 0) 0 := fun _ _ => (Finset.sum_const_zero).le

lemma weaken (h : Cost i w A) (hle : A ≤ B) : Cost i w B :=
  fun s hs => (h s hs).trans hle

lemma later (h : Cost i w B) (hij : i ≤ j) : Cost j w B :=
  fun s hs => h s fun n hn => hij.trans (hs n hn)

lemma tail (h : Cost 0 w B) (i : ℕ) : Cost i w B := h.later (Nat.zero_le i)

lemma mono (h : Cost i w B) (hle : ∀ n, i ≤ n → v n ≤ w n) : Cost i v B :=
  fun s hs => (Finset.sum_le_sum fun n hn => hle n (hs n hn)).trans (h s hs)

lemma add (h : Cost i v A) (h' : Cost i w B) : Cost i (fun n => v n + w n) (A + B) := by
  intro s hs
  rw [Finset.sum_add_distrib]
  exact add_le_add (h s hs) (h' s hs)

lemma mul_left (h : Cost i w B) (ha : 0 ≤ A) : Cost i (fun n => A * w n) (A * B) := by
  intro s hs
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h s hs) ha

lemma mul_right (h : Cost i w B) (ha : 0 ≤ A) : Cost i (fun n => w n * A) (B * A) := by
  intro s hs
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h s hs) ha

lemma shift (h : Cost i w B) : Cost 0 (fun n => w (i + n)) B := by
  intro s _
  let add : ℕ ↪ ℕ := ⟨(i + ·), fun _ _ => Nat.add_left_cancel⟩
  refine (Finset.sum_map s add w).symm.le.trans ?_
  refine h _ fun n hn => ?_
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hn
  exact Nat.le_add_right ..

lemma mask (h : Cost i w B) (j : ℕ) :
    Cost j (fun n => if i ≤ n then w n else 0) B := by
  intro s _
  rw [← Finset.sum_filter]
  exact h _ fun _ hn => (Finset.mem_filter.mp hn).2

lemma sum (h : Cost 0 w B) (s : Finset ℕ) : ∑ n ∈ s, w n ≤ B :=
  h s fun _ _ => Nat.zero_le _

lemma unshift (h : Cost 0 (fun n => w (i + n)) B) : Cost i w B := by
  intro s hs
  have inv (n) (hn : n ∈ s) : i + (n - i) = n := Nat.add_sub_of_le (hs n hn)
  have inj : Set.InjOn (· - i) (s : Set ℕ) := by
    intro a ha b hb e
    exact (inv a ha).symm.trans ((congrArg (i + ·) e).trans (inv b hb))
  refine le_trans ?_ (h.sum (s.image (· - i)))
  rw [Finset.sum_image inj]
  exact Finset.sum_le_sum fun n hn => (congrArg w (inv n hn)).symm.le

lemma flat (i J : ℕ) (h : 0 ≤ A) :
    Cost i (fun n => if n < J then A else 0) (J * A) := by
  intro s _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) h
  refine (Finset.card_le_card (t := Finset.range J) ?_).trans_eq (Finset.card_range _)
  exact fun _ hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2

lemma geometric {r : ℝ} (h : 0 ≤ r) (hl : r < 1) :
    Cost 0 (fun n => r ^ n) ((1 - r)⁻¹) := by
  intro s _
  have sum := hasSum_geometric_of_lt_one h hl
  exact (sum.summable.sum_le_tsum s fun _ _ => pow_nonneg h _).trans_eq sum.tsum_eq

lemma of_geometric {r : ℝ} (h : 0 ≤ r) (hl : r < 1) (ha : 0 ≤ A)
    (hw : ∀ k, w (i + k) ≤ r ^ k * A) :
    Cost i w ((1 - r)⁻¹ * A) :=
  (((geometric h hl).mul_right ha).mono fun k _ => hw k).unshift

lemma of_ratio {r : ℝ} (h : 0 ≤ r) (hl : r < 1) (hi : 0 ≤ w i)
    (hw : ∀ n, w (n + 1) ≤ r * w n) :
    Cost i w ((1 - r)⁻¹ * w i) := by
  apply of_geometric h hl hi
  intro k
  induction k with
  | zero => rw [pow_zero, one_mul, Nat.add_zero]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (hw _).trans (mul_le_mul_of_nonneg_left ih h)

variable {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}

lemma summable [CompleteSpace E] (h : Cost 0 (fun n => ‖f n‖) B) : Summable f :=
  (summable_of_sum_le (fun n => norm_nonneg (f n)) h.sum).of_norm

lemma bound (h : Cost 0 (fun n => ‖f n‖) B) {x : E} (hx : HasSum f x) : ‖x‖ ≤ B :=
  le_of_tendsto' (Filter.Tendsto.norm hx) fun s => (norm_sum_le s f).trans (h.sum s)

end Cost

/-! ## The sum operator -/

variable {U : ℕ → ℝ} {e : ℕ → Duo → Duo} {lip : ℕ → ℝ} {B : ℝ}

private def transferHom (U : ℕ → ℝ) (i j : ℕ) : Duo →+ Duo :=
  AddMonoidHom.mk' (transfer U i j) fun _ _ => Prod.ext rfl (mul_add ..)

/-- The diagonal sum of increments `f` on the tail at `i` is `x`. -/
def Tail (U : ℕ → ℝ) (i : ℕ) (f : ℕ → Duo) (x : Duo) : Prop :=
  HasSum (fun k => transfer U i (i + k) (f (i + k))) x

lemma Tail.sub {i : ℕ} {f g} {x y} (hx : Tail U i f x) (hy : Tail U i g y) :
    Tail U i (fun j => f j - g j) (x - y) :=
  (HasSum.sub hx hy).congr_fun fun _ => map_sub (transferHom ..) _ _

private lemma Tail.cons {i : ℕ} {f x} (h : Tail U (i + 1) f x) (u : ∀ j, 0 < U j) :
    Tail U i f (transfer U i (i + 1) x + f i) := by
  let g (n : ℕ) := transfer U i (i + n) (f (i + n))
  let t := transferHom U i (i + 1)
  have ct : Continuous t :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have mapped : HasSum (fun n => g (n + 1)) (t x) := by
    refine (HasSum.map h t ct).congr_fun fun n => ?_
    have e : i + (n + 1) = i + 1 + n := Nat.add_right_comm i n 1
    dsimp only [g, Function.comp_apply]
    rw [e]
    refine Prod.ext rfl ?_
    change U i / U _ * _ = U i / U _ * (_ * _)
    rw [← mul_assoc, div_mul_div_cancel₀ (u (i + 1)).ne']
  have gz : g 0 = f i := by
    refine Prod.ext rfl ?_
    change U i / U i * (f i).2 = (f i).2
    rw [div_self (u i).ne', one_mul]
  have full := (hasSum_nat_add_iff (f := g) 1).mp mapped
  rw [Finset.sum_range_one, gz] at full
  exact full

namespace Bounds
variable (h : Bounds U e B lip)
include h

lemma norm_transfer {i j : ℕ} (hij : i ≤ j) (x : Duo) : ‖transfer U i j x‖ ≤ ‖x‖ := by
  refine max_le (le_max_left ..) (le_trans ?_ (le_max_right ..))
  change |U i / U j * x.2| ≤ |x.2|
  rw [abs_mul, abs_of_pos (div_pos (h.Upos i) (h.Upos j))]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (h.Upos j)).mpr (h.mono hij))

private lemma reduced {f : ℕ → Duo} {i : ℕ} {C : ℝ} (c : Cost i (fun j => ‖f j‖) C) :
    Cost 0 (fun k => ‖transfer U i (i + k) (f (i + k))‖) C :=
  c.shift.mono fun k _ => h.norm_transfer (Nat.le_add_right i k) _

lemma bound {f : ℕ → Duo} {i : ℕ} {x : Duo} (t : Tail U i f x) {C : ℝ}
    (c : Cost i (fun j => ‖f j‖) C) : ‖x‖ ≤ C :=
  (h.reduced c).bound t

lemma tail_update (x : ℕ → Duo) (i : ℕ) :
    Tail U i (fun j => e j (x (j + 1))) (update U e x i) :=
  (h.reduced ((h.cost x).tail i)).summable.hasSum

lemma norm_update (x : ℕ → Duo) (i : ℕ) : ‖update U e x i‖ ≤ B :=
  h.bound (h.tail_update x i) ((h.cost x).tail i)

lemma contraction {x y : ℕ → Duo} {i : ℕ} {C D : ℝ}
    (l : Cost i lip C) (r : ∀ j, i ≤ j → ‖x j - y j‖ ≤ D) :
    ‖update U e x i - update U e y i‖ ≤ C * D :=
  h.bound ((h.tail_update x i).sub (h.tail_update y i))
    ((l.mul_right ((norm_nonneg _).trans (r i le_rfl))).mono fun j hj =>
      (h.change j _ _).trans
        (mul_le_mul_of_nonneg_left (r _ (Nat.le_succ_of_le hj)) (h.lip_nonneg j)))

/-! ## Exact solution -/

open BoundedContinuousFunction in
lemma fixed : sol U e = update U e (sol U e) := by
  let f (x : ℕ →ᵇ Duo) : ℕ →ᵇ Duo := mkOfDiscrete (update U e x) (B + B)
    fun i j => (dist_le_norm_add_norm ..).trans (add_le_add (h.norm_update x i) (h.norm_update x j))
  have hc : ContractingWith ⟨1 / 2, (half_pos one_pos).le⟩ f := by
    refine ⟨show (1 / 2 : ℝ) < 1 from half_lt_self one_pos,
      .of_dist_le_mul fun x y => dist_le_iff_of_nonempty.mpr fun i => ?_⟩
    rw [dist_eq_norm]
    refine h.contraction (h.small.tail i) fun j _ => ?_
    rw [← dist_eq_norm]
    exact dist_coe_le_dist j
  let x := hc.fixedPoint f
  exact Classical.epsilon_spec (p := fun z => z = update U e z)
    ⟨x, congrArg (fun a : ℕ →ᵇ Duo => (a : ℕ → Duo)) hc.fixedPoint_isFixedPt.symm⟩

lemma tail_sol (i : ℕ) : Tail U i (fun j => e j (sol U e (j + 1))) (sol U e i) := by
  conv => rhs; rw [h.fixed]
  exact h.tail_update _ _

lemma norm_le (i : ℕ) : ‖sol U e i‖ ≤ B := by
  rw [h.fixed]
  exact h.norm_update _ _

lemma step (i : ℕ) :
    sol U e i = transfer U i (i + 1) (sol U e (i + 1)) + e i (sol U e (i + 1)) :=
  HasSum.unique (h.tail_sol i) ((h.tail_sol (i + 1)).cons h.Upos)

end Bounds

/-! ## Perturbation estimates -/

lemma decay_step {r D E : ℝ} (hr : r ≤ 1 / 2) (he : 0 ≤ E) (k : ℕ) :
    r * (r ^ k * D + 2 * E) + E ≤ r ^ (k + 1) * D + 2 * E := by
  rw [mul_add, ← mul_assoc, add_assoc, pow_succ']
  refine add_le_add le_rfl ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hr (mul_nonneg zero_le_two he)) le_rfl).trans_eq ?_
  rw [one_div, inv_mul_cancel_left₀ (two_ne_zero' ℝ), two_mul]

namespace Bounds
variable (h : Bounds U e B lip)
include h

private lemma tracks {i : ℕ} {r D E : ℝ} (x : ℕ → ℕ → Duo)
    (l : Cost i lip r) (hr : r ≤ 1 / 2)
    (start : ∀ j, i ≤ j → ‖sol U e j - x 0 j‖ ≤ D)
    (err : ∀ k j, i ≤ j → ‖update U e (x k) j - x (k + 1) j‖ ≤ E)
    (k : ℕ) :
    ‖sol U e i - x k i‖ ≤ r ^ k * D + 2 * E := by
  have he := (norm_nonneg _).trans (err 0 i le_rfl)
  suffices ∀ j, i ≤ j → ‖sol U e j - x k j‖ ≤ r ^ k * D + 2 * E from this i le_rfl
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact fun j hj => (start j hj).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two he))
  | succ k ih =>
    intro j hj
    rw [h.fixed]
    refine (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add ?_ (err k j hj)).trans (decay_step hr he k))
    exact h.contraction (l.later hj) fun n hn => ih n (hj.trans hn)

/-- Perturbation bound for solutions in terms of the cost (tail sum) of the change
in increments from the given index out. -/
lemma compare {e' lip' B'} (h' : Bounds U e' B' lip')
    {i : ℕ} {E : ℝ}
    (err : ∀ x : ℕ → Duo, Cost i (fun j => ‖e j (x (j + 1)) - e' j (x (j + 1))‖) E) :
    ‖sol U e i - sol U e' i‖ ≤ 2 * E := by
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one (half_pos one_pos).le
    (half_lt_self one_pos)).mul_const (B + B')).add_const (2 * E))
  rw [zero_mul, zero_add] at ht
  refine ge_of_tendsto' ht (h.tracks (fun _ => sol U e') (h.small.tail i) le_rfl ?_ ?_)
  · exact fun j _ => (norm_sub_le ..).trans (add_le_add (h.norm_le j) (h'.norm_le j))
  · exact fun _ j hj => h.bound ((h.tail_update _ j).sub (h'.tail_sol j)) ((err _).later hj)

end Bounds

/-! ## Parallel finite solver -/

/-- One update, omitting increments from `J` on. Only queries indices `< J`
(for `U, e`) and `≤ J` (for `x`). -/
def finiteUpdate (U : ℕ → ℝ) (e : ℕ → Duo → Duo) (J : ℕ) (x : ℕ → Duo) (i : ℕ) : Duo :=
  ∑ k ∈ Finset.range (J - i), transfer U i (i + k) (e (i + k) (x (i + k + 1)))

/-- Approximate solution from `k` finite updates. -/
def approx (U : ℕ → ℝ) (e : ℕ → Duo → Duo) (J k : ℕ) : ℕ → Duo :=
  (finiteUpdate U e J)^[k] (fun _ => 0)

lemma approx_succ (U : ℕ → ℝ) (e : ℕ → Duo → Duo) (J k : ℕ) :
    approx U e J (k + 1) = finiteUpdate U e J (approx U e J k) :=
  Function.iterate_succ_apply' ..

private lemma tail_finite (x : ℕ → Duo) (J i : ℕ) :
    Tail U i (fun j => if j < J then e j (x (j + 1)) else 0) (finiteUpdate U e J x i) := by
  let f (k : ℕ) :=
    transfer U i (i + k) (if i + k < J then e (i + k) (x (i + k + 1)) else 0)
  have eq : finiteUpdate U e J x i = ∑ k ∈ Finset.range (J - i), f k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold f; rw [ite_eq_left (Nat.lt_sub_iff_add_lt'.mp (Finset.mem_range.mp hk))]
  rw [eq]
  refine hasSum_sum_of_ne_finset_zero (f := f) fun k hk => ?_
  have h : ¬ i + k < J := fun h => hk (Finset.mem_range.mpr (Nat.lt_sub_iff_add_lt'.mpr h))
  unfold f; rw [ite_eq_right h]
  exact map_zero (transferHom ..)

/-- Error of the approximate solution, allowing changed increments on the finite range.
No regularity of the perturbed system is needed. -/
lemma Bounds.approx_error (h : Bounds U e B lip) (e' : ℕ → Duo → Duo)
    {i J : ℕ} {r E : ℝ} (l : Cost i lip r) (hr : r ≤ 1 / 2)
    (err : ∀ x : ℕ → Duo, Cost i
      (fun j => ‖e j (x (j + 1)) - if j < J then e' j (x (j + 1)) else 0‖) E)
    (k : ℕ) :
    ‖sol U e i - approx U e' J k i‖ ≤ r ^ k * B + 2 * E := by
  refine h.tracks _ l hr (fun j _ => ?_) (fun k j hj => ?_) k
  · rw [show approx U e' J 0 j = 0 from rfl, sub_zero]
    exact h.norm_le j
  · rw [approx_succ]
    exact h.bound ((h.tail_update _ j).sub (tail_finite ..)) ((err _).later hj)

end Green

/-! ## Center solver

Following §§ZB.5-6 and ZC.3, solve the roll and divided axial matching equations
on a normalized parameter box. As in the half-solver we can do this without
Newton or derivative queries, because suitable Lipschitz costs are small:

* Improve the first (roll) equation by a single correction.
* Improve the second parameter via the second equation at the **new** first parameter.
  In that vertical direction the equation is almost affine with slope readable using
  a couple of fixed vertical probes.

Show that a discrepancy in the starting point only has a small effect on the output:
the first parameter difference has a small factor, and given the new value, the second
output hardly depends on the old second parameter. Thus iterate to converge very quickly.
-/

namespace Tri

/-- Triangular regularity on the unit box. `r` is the size of nonlinear error.
`C` bounds Lipschitz costs. -/
structure Regular (D : Duo → Duo) (r C : ℝ) : Prop where
  r0 : 0 ≤ r
  C0 : 0 ≤ C
  small : r ≤ 1 / 8
  roll : ∀ x, ‖x‖ ≤ 1 → |x.1 - (D x).1| ≤ 1
  shear : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    |(x.1 - (D x).1) - (y.1 - (D y).1)| ≤ r * ‖x - y‖
  intercept : ∀ q, |q| ≤ 1 → |(D (q, 0)).2| ≤ 1 / 4
  shaft : ∀ q, |q| ≤ 1 → ∃ s : ℝ, 2 ≤ s ∧ ∀ u v, |u| ≤ 1 → |v| ≤ 1 →
    |s * (u - v) - ((D (q, u)).2 - (D (q, v)).2)| ≤ r * |u - v|
  lip : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖D x - D y‖ ≤ C * ‖x - y‖

def clamp (u : ℝ) : ℝ := max (min u 1) (-1)

def den (f : ℝ → ℝ) : ℝ := max (f 1 - f 0) 1

def vertical (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (den f * u - f u) / den f

/-- One correction, clamped for safety when using approximate discrepancies. -/
def turn (D : Duo → Duo) (x : Duo) : Duo :=
  let q := clamp (x.1 - (D x).1)
  (q, clamp (vertical (fun u => (D (q, u)).2) x.2))

/-- The limit, characterized by invariance. -/
def root (D : Duo → Duo) : Duo :=
  Classical.epsilon fun x => x = turn D x

/-- Numerical solve in the center parameters. -/
def approx (D : Duo → Duo) (k : ℕ) : Duo :=
  (turn D)^[k] 0

lemma approx_succ (D : Duo → Duo) (k : ℕ) : approx D (k + 1) = turn D (approx D k) :=
  Function.iterate_succ_apply' ..

lemma abs_clamp (u : ℝ) : |clamp u| ≤ 1 :=
  abs_le.mpr ⟨le_max_right .., max_le (min_le_right ..) (neg_le_self zero_le_one)⟩

lemma clamp_eq {u : ℝ} (h : |u| ≤ 1) : clamp u = u := by
  obtain ⟨a, b⟩ := abs_le.mp h
  rw [clamp, min_eq_left b, max_eq_left a]

lemma clamp_lip (u v : ℝ) : |clamp u - clamp v| ≤ |u - v| :=
  (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans
    (max_le le_rfl (by rw [sub_self, abs_zero]; exact abs_nonneg _)))

lemma turn_box (D : Duo → Duo) (x : Duo) : ‖turn D x‖ ≤ 1 :=
  max_le (abs_clamp _) (abs_clamp _)

lemma approx_box (D : Duo → Duo) (k : ℕ) : ‖approx D k‖ ≤ 1 := by
  cases k with
  | zero => exact (norm_zero (E := Duo)).le.trans zero_le_one
  | succ k => rw [approx_succ]; exact turn_box ..

variable {D E : Duo → Duo} {r C s δ u v : ℝ} {f g : ℝ → ℝ}

lemma den_ge_one (f : ℝ → ℝ) : 1 ≤ den f := le_max_right ..

private lemma div_den_le (f : ℝ → ℝ) (a : ℝ) : |a / den f| ≤ |a| := by
  rw [abs_div]
  exact div_le_self (abs_nonneg _) ((den_ge_one f).trans (le_abs_self _))

private lemma zero_small : |(0 : ℝ)| ≤ 1 := abs_zero.le.trans zero_le_one

private lemma vertical_lip (hs : 2 ≤ s)
    (h : ∀ u v, |u| ≤ 1 → |v| ≤ 1 → |s * (u - v) - (f u - f v)| ≤ r * |u - v|)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |vertical f u - vertical f v| ≤ 2 * (r * |u - v|) := by
  have h1 := h 1 0 abs_one.le zero_small
  rw [sub_zero, mul_one, abs_one, mul_one] at h1
  have hd : |den f - s| ≤ r := by
    have hm := abs_max_sub_max_le_abs (f 1 - f 0) s 1
    rw [max_eq_left (one_le_two.trans hs)] at hm
    exact hm.trans ((abs_sub_comm ..).le.trans h1)
  unfold vertical
  rw [← sub_div, sub_sub_sub_comm, ← mul_sub, two_mul]
  refine (div_den_le ..).trans ((abs_sub_le _ (s * (u - v)) _).trans (add_le_add ?_ (h u v hu hv)))
  rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

private lemma den_ne_zero (f : ℝ → ℝ) : den f ≠ 0 :=
  (one_pos.trans_le (den_ge_one f)).ne'

private lemma vertical_eq (f : ℝ → ℝ) (u : ℝ) : den f * (u - vertical f u) = f u := by
  rw [mul_sub, vertical, mul_div_cancel₀ _ (den_ne_zero _), sub_sub_cancel]

private lemma vertical_compare (diff : ∀ z, |z| ≤ 1 → |g z - f z| ≤ δ)
    (hu : |u| ≤ 1) (small : |vertical f u| ≤ 1) :
    |vertical g u - vertical f u| ≤ 5 * δ := by
  have den : |den g - den f| ≤ 2 * δ := by
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_comm, two_mul]
    exact (abs_sub ..).trans (add_le_add (diff 1 abs_one.le) (diff _ zero_small))
  have le : |u - vertical f u| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add hu small).trans_eq one_add_one_eq_two)
  rw [vertical, div_sub' (den_ne_zero _), sub_right_comm, ← mul_sub]
  refine (div_den_le ..).trans ((abs_sub_le _ (f u) _).trans ?_)
  rw [show (5 : ℝ) * δ = (2 * δ) * 2 + δ by ring]
  refine add_le_add ?_ ((abs_sub_comm ..).le.trans (diff u hu))
  rw [← vertical_eq f u, ← sub_mul, abs_mul]
  exact mul_le_mul den le (abs_nonneg _) ((abs_nonneg _).trans den)

/-- Stability cost. -/
def cost (C : ℝ) : ℝ := 5 * (1 + C) + 2

lemma cost_ge_one (h : 0 ≤ C) : 1 ≤ cost C :=
  one_le_two.trans (le_add_of_nonneg_left (by positivity))

private def row (D : Duo → Duo) (q u : ℝ) : ℝ := (D (q, u)).2

namespace Regular
variable (h : Regular D r C) {x y : Duo} {p q : ℝ}
include h

private lemma vert_change (hq : |q| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |vertical (row D q) u - vertical (row D q) v| ≤ 2 * (r * |u - v|) := by
  obtain ⟨s, hs, slope⟩ := h.shaft q hq
  exact vertical_lip hs slope hu hv

private lemma vert_box (hq : |q| ≤ 1) (hu : |u| ≤ 1) :
    |vertical (row D q) u| ≤ 1 := by
  have at0 : |vertical (row D q) 0| ≤ 1 / 4 := by
    refine (div_den_le ..).trans ?_
    rw [mul_zero, zero_sub, abs_neg]
    exact h.intercept q hq
  have lip := h.vert_change hq hu zero_small
  rw [sub_zero] at lip
  rw [← sub_add_cancel (vertical (row D q) u) (vertical (row D q) 0)]
  refine (abs_add_le ..).trans ((add_le_add lip at0).trans ?_)
  have hh := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right h.r0 hu).trans h.small) zero_le_two
  exact (add_le_add_left hh _).trans (by norm_num)

private lemma row_le (err : ∀ x, ‖x‖ ≤ 1 → ‖E x - D x‖ ≤ δ)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hu : |u| ≤ 1) :
    |row E p u - row D q u| ≤ δ + C * |p - q| := by
  have a := err (p, u) (max_le hp hu)
  have b := h.lip (p, u) (q, u) (max_le hp hu) (max_le hq hu)
  have dist : ‖(p, u) - (q, u)‖ = |p - q| := by
    change max |p - q| |u - u| = _
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  rw [dist] at b
  exact (abs_sub_le _ (row D p u) _).trans (add_le_add (max_le_iff.mp a).2 (max_le_iff.mp b).2)

/-- Contraction and stability of a correction step. -/
lemma turn_compare (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (err : ∀ z, ‖z‖ ≤ 1 → ‖E z - D z‖ ≤ δ) :
    ‖turn E x - turn D y‖ ≤ cost C * (δ + r * ‖x - y‖) := by
  let p := clamp (x.1 - (E x).1)
  let q := clamp (y.1 - (D y).1)
  let t := δ + r * ‖x - y‖
  have hδ := (norm_nonneg _).trans (err x hx)
  have dt : δ ≤ t := le_add_of_nonneg_right (mul_nonneg h.r0 (norm_nonneg _))
  have tp := hδ.trans dt
  have horiz : |p - q| ≤ t := by
    refine (clamp_lip ..).trans ((abs_sub_le ..).trans (add_le_add ?_ (h.shear x y hx hy)))
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (max_le_iff.mp (err x hx)).1
  refine max_le (horiz.trans (le_mul_of_one_le_left tp (cost_ge_one h.C0))) ?_
  have hq : |q| ≤ 1 := abs_clamp _
  have row_bound (u) (hu : |u| ≤ 1) : |row E p u - row D q u| ≤ (1 + C) * t := by
    rw [add_mul, one_mul]
    exact (h.row_le err (abs_clamp _) hq hu).trans
      (add_le_add dt (mul_le_mul_of_nonneg_left horiz h.C0))
  have a := vertical_compare row_bound (max_le_iff.mp hx).2 (h.vert_box hq (max_le_iff.mp hx).2)
  have b := h.vert_change hq (max_le_iff.mp hx).2 (max_le_iff.mp hy).2
  refine (clamp_lip ..).trans ((abs_sub_le ..).trans ((add_le_add a b).trans ?_))
  rw [cost, add_mul _ 2, mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_right ..) h.r0) (le_add_of_nonneg_left hδ)

variable (tiny : cost C * r ≤ 1 / 2)
include tiny

private lemma fixed : root D = turn D (root D) := by
  let s := {x : Duo | ‖x‖ ≤ 1}
  have complete : IsComplete s :=
    (isClosed_le continuous_norm continuous_const).isComplete
  have maps : Set.MapsTo (turn D) s s := fun _ _ => turn_box _ _
  have hc : ContractingWith ⟨1 / 2, (half_pos one_pos).le⟩
      (Set.MapsTo.restrict _ _ _ maps) := by
    refine ⟨show (1 / 2 : ℝ) < 1 from half_lt_self one_pos, .of_dist_le_mul fun x y => ?_⟩
    change dist (turn D x) (turn D y) ≤ 1 / 2 * dist (x : Duo) (y : Duo)
    have le := h.turn_compare (x := x) (y := y) (E := D) (δ := 0) x.2 y.2
      (fun _ _ => by rw [sub_self, norm_zero])
    rw [zero_add, ← mul_assoc] at le
    rw [dist_eq_norm, dist_eq_norm]
    exact le.trans (mul_le_mul_of_nonneg_right tiny (norm_nonneg _))
  have h0 : (0 : Duo) ∈ s := norm_zero.le.trans zero_le_one
  obtain ⟨x, _, e, _⟩ := ContractingWith.exists_fixedPoint' complete maps hc h0 (edist_ne_top _ _)
  exact Classical.epsilon_spec (p := fun y => y = turn D y) ⟨x, e.symm⟩

lemma root_box : ‖root D‖ ≤ 1 := by
  rw [h.fixed tiny]; exact turn_box ..

lemma root_eq : D (root D) = 0 := by
  let x := root D
  have hx : ‖x‖ ≤ 1 := h.root_box tiny
  have hp : clamp (x.1 - (D x).1) = x.1 :=
    congrArg Prod.fst (h.fixed tiny).symm
  have hu : clamp (vertical (row D (clamp (x.1 - (D x).1))) x.2) = x.2 :=
    congrArg Prod.snd (h.fixed tiny).symm
  obtain ⟨hq, hv⟩ := max_le_iff.mp hx
  rw [hp, clamp_eq (h.vert_box hq hv)] at hu
  rw [clamp_eq (h.roll x hx)] at hp
  refine Prod.ext (sub_eq_self.mp hp) ?_
  have e := vertical_eq (row D x.1) x.2
  rw [hu, sub_self, mul_zero] at e
  exact e.symm

/-- After `k` corrections using discrepancies approximated with error `δ`. -/
lemma approx_error (err : ∀ z, ‖z‖ ≤ 1 → ‖E z - D z‖ ≤ δ) (k : ℕ) :
    ‖approx E k - root D‖ ≤ (cost C * r) ^ k + 2 * (cost C * δ) := by
  have c0 := zero_le_one.trans (cost_ge_one h.C0)
  have he := mul_nonneg c0 ((norm_nonneg _).trans (err _ (h.root_box tiny)))
  induction k with
  | zero =>
    rw [show approx E 0 = 0 from rfl, zero_sub, norm_neg, pow_zero]
    exact (h.root_box tiny).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two he))
  | succ k ih =>
    rw [approx_succ, h.fixed tiny]
    refine (h.turn_compare (approx_box ..) (h.root_box tiny) err).trans ?_
    rw [mul_add, ← mul_assoc, add_comm]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (mul_nonneg c0 h.r0)) le_rfl).trans ?_
    have := Green.decay_step (D := 1) tiny he k
    rwa [mul_one, mul_one] at this

end Regular
end Tri
end OAI.MathematicalPhysics.NewtonianGravity.One.Predict
