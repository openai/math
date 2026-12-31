module

public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Mixed end data and the Green operator

Stable solution formula for recurrences

`x(j+1) = A (x j) + f j`,  `edge (x 0) (x n) = c`.

`A` is a fixed linear operator. The condition `edge` can for instance read some
coordinates at the left, the others at the right. The Green operator for these
linear equations is specified as the response to the boundary data (`base`) and
the response to each individual forcing term (`pulse`). The lengths considered
may be unbounded, and we want stability: norms of all these response operators
≤ 1. This allows unit-rate coordinates (no geometric decay).

We bundle these data and properties into `Green`. To build examples one may
assemble products of scalar-rate systems, prescribing the boundary value at
either end as allowed by the rate (`Green.left`, `Green.right`). This will
be used to solve nonlinear perturbations, via linear estimates, analytic
contraction and Newton iteration.

Sequences use natural-number indexing; values of x after n and of f from n on
are irrelevant.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

namespace Legs

open Finset Metric
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coefficients, boundary condition and response operators. -/
structure Kernel (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : E →L[ℝ] E
  edge : E → E → E
  base : ℕ → ℕ → E →L[ℝ] E
  pulse : ℕ → ℕ → E →L[ℝ] E

namespace Kernel

/-- The Green operator, acting on boundary data and forcing. -/
def response (g : Kernel E) (n : ℕ) (c : E) (f : ℕ → E) (j : ℕ) : E :=
  g.base n j c + ∑ i ∈ range n, g.pulse j i (f i)

def Solves (g : Kernel E) (n : ℕ) (c : E) (f x : ℕ → E) : Prop :=
  (∀ i < n, x (i + 1) = g.A (x i) + f i) ∧ g.edge (x 0) (x n) = c

theorem response_congr (g : Kernel E) {n : ℕ} (c : E) {f f' : ℕ → E}
    (h : ∀ i < n, f i = f' i) :
    g.response n c f = g.response n c f' :=
  funext fun _ =>
    congrArg (_ + ·) (sum_congr rfl fun i hi => congrArg _ (h i (mem_range.mp hi)))

end Kernel

/-- Green operator with all coefficients bounded by one. -/
structure Green (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] extends Kernel E where
  solves_iff {n : ℕ} {c : E} {f x : ℕ → E} :
    toKernel.Solves n c f x ↔ ∀ j ≤ n, x j = toKernel.response n c f j
  base_le (n j : ℕ) : ‖base n j‖ ≤ 1
  pulse_le (j i : ℕ) : ‖pulse j i‖ ≤ 1

namespace Green

/-! ## Stability -/

variable (g : Green E)

private theorem map_le {T : E →L[ℝ] E} (h : ‖T‖ ≤ 1) (x : E) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_of_opNorm_le h x).trans_eq (one_mul _)

theorem norm_base_le (n j : ℕ) (c : E) : ‖g.base n j c‖ ≤ ‖c‖ :=
  map_le (g.base_le ..) c

theorem response_le (n : ℕ) (c : E) (f : ℕ → E) (j : ℕ) :
    ‖g.response n c f j‖ ≤ ‖g.base n j c‖ + ∑ i ∈ range n, ‖f i‖ :=
  norm_add_le_of_le le_rfl (norm_sum_le_of_le _ fun _ _ => map_le (g.pulse_le ..) _)

variable {n : ℕ} {c : E} {f x : ℕ → E} {L : ℕ → ℝ}

/-- A perturbation estimate retaining any decay in the linear response to
the boundary data. Used for convergence at a seam. -/
theorem stable (hx : g.Solves n c f x)
    (hL : ∀ i < n, 0 ≤ L i) (hs : ∑ i ∈ range n, L i ≤ 1 / 2)
    (hf : ∀ i < n, ‖f i‖ ≤ L i * ‖x i‖)
    {b : ℕ → ℝ} (hb : ∀ j ≤ n, ‖g.base n j c‖ ≤ b j) :
    ∀ j ≤ n, ‖x j‖ ≤ b j + 2 * ∑ i ∈ range n, L i * b i := by
  let s := ∑ i ∈ range n, ‖f i‖
  have hu : ∀ j ≤ n, ‖x j‖ ≤ b j + s := by
    intro j hj
    rw [g.solves_iff.mp hx j hj]
    exact (g.response_le ..).trans (add_le_add_left (hb j hj) _)
  have hs' : s ≤ (∑ i ∈ range n, L i * b i) + 1 / 2 * s := calc
    _ ≤ ∑ i ∈ range n, L i * (b i + s) := sum_le_sum fun i hi => by
      have hi' := mem_range.mp hi
      exact (hf i hi').trans (mul_le_mul_of_nonneg_left (hu i hi'.le) (hL i hi'))
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hs (sum_nonneg fun _ _ => norm_nonneg _)) _
  intro j hj
  exact (hu j hj).trans (add_le_add_right (by linarith only [hs']) _)

theorem stable_le (hx : g.Solves n c f x)
    (hL : ∀ i < n, 0 ≤ L i) (hs : ∑ i ∈ range n, L i ≤ 1 / 2)
    (hf : ∀ i < n, ‖f i‖ ≤ L i * ‖x i‖)
    {j : ℕ} (hj : j ≤ n) :
    ‖x j‖ ≤ 2 * ‖c‖ := by
  refine (g.stable hx hL hs hf (fun _ _ => g.norm_base_le ..) j hj).trans ?_
  rw [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg c)]

end Green

/-! ## Products -/

namespace Kernel

def prod (g : Kernel E) (h : Kernel F) : Kernel (E × F) where
  A := g.A.prodMap h.A
  edge x y := (g.edge x.1 y.1, h.edge x.2 y.2)
  base n j := (g.base n j).prodMap (h.base n j)
  pulse j i := (g.pulse j i).prodMap (h.pulse j i)

theorem prod_response (g : Kernel E) (h : Kernel F)
    (n : ℕ) (c : E × F) (f : ℕ → E × F) (j : ℕ) :
    (g.prod h).response n c f j =
      (g.response n c.1 (fun i => (f i).1) j, h.response n c.2 (fun i => (f i).2) j) := by
  apply Prod.ext
  · unfold response
    rw [Prod.fst_add, Prod.fst_sum]
    rfl
  · unfold response
    rw [Prod.snd_add, Prod.snd_sum]
    rfl

theorem prod_solves (g : Kernel E) (h : Kernel F)
    {n : ℕ} {c : E × F} {f x : ℕ → E × F} :
    (g.prod h).Solves n c f x ↔
      g.Solves n c.1 (fun i => (f i).1) (fun j => (x j).1) ∧
      h.Solves n c.2 (fun i => (f i).2) (fun j => (x j).2) := by
  simp only [Solves, Prod.ext_iff, forall_and]
  exact and_and_and_comm

end Kernel

namespace Green

theorem prodMap_norm_le {L : E →L[ℝ] E} {M : F →L[ℝ] F} {r : ℝ}
    (h : ‖L‖ ≤ r) (k : ‖M‖ ≤ r) :
    ‖L.prodMap M‖ ≤ r := by
  have hr := (norm_nonneg L).trans h
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  rw [Prod.norm_def]
  exact max_le
    ((L.le_of_opNorm_le h x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hr))
    ((M.le_of_opNorm_le k x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hr))

def prod (g : Green E) (h : Green F) : Green (E × F) where
  toKernel := g.toKernel.prod h.toKernel
  solves_iff := by
    intro n c f x
    rw [Kernel.prod_solves, g.solves_iff, h.solves_iff]
    simp only [Kernel.prod_response, Prod.ext_iff, forall_and]
  base_le _ _ := prodMap_norm_le (g.base_le ..) (h.base_le ..)
  pulse_le _ _ := prodMap_norm_le (g.pulse_le ..) (h.pulse_le ..)

/-! ## A single scalar rate -/

/-- Multiply by a scalar. -/
def scale (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) : E →L[ℝ] E :=
  a • ContinuousLinearMap.id ℝ E

theorem scale_norm_le (a : ℝ) : ‖scale E a‖ ≤ |a| := by
  rw [scale, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg a) ContinuousLinearMap.norm_id_le

/-- A choice of direction (`true`: left boundary condition) is stable at rate a. -/
def stableDir (left : Bool) (a : ℝ) : Prop :=
  if left then |a| ≤ 1 else 1 ≤ |a|

namespace Scalar

variable (l : Bool) (a : ℝ)

def b (n j : ℕ) : ℝ :=
  if l then a ^ j else a⁻¹ ^ (n - j)

def p (j i : ℕ) : ℝ :=
  if l then
    if i < j then a ^ (j - 1 - i) else 0
  else
    if i < j then 0 else -(a⁻¹ ^ (i + 1 - j))

def data (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Bool) (a : ℝ) : Kernel E where
  A := scale E a
  edge x y := if l then x else y
  base n j := scale E (b l a n j)
  pulse j i := scale E (p l a j i)

private theorem inv_le {a : ℝ} (ha : 1 ≤ |a|) : |a⁻¹| ≤ 1 :=
  (abs_inv a).trans_le (inv_le_one_of_one_le₀ ha)

private theorem pow_le {a : ℝ} (ha : |a| ≤ 1) (n : ℕ) : |a ^ n| ≤ 1 :=
  (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) ha)

variable {l a}

theorem b_le (ha : stableDir l a) (n j : ℕ) : |b l a n j| ≤ 1 := by
  cases l
  · exact pow_le (inv_le ha) _
  · exact pow_le ha _

theorem p_le (ha : stableDir l a) (j i : ℕ) : |p l a j i| ≤ 1 := by
  unfold p
  cases l
  · rw [ite_eq_right Bool.false_ne_true]
    split
    · exact (abs_zero).trans_le zero_le_one
    · rw [abs_neg]
      exact pow_le (inv_le ha) _
  · rw [ite_eq_left rfl]
    split
    · exact pow_le ha _
    · exact (abs_zero).trans_le zero_le_one

private theorem ne_zero (ha : stableDir false a) : a ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le zero_lt_one ha)

theorem b_step (ha : stableDir l a) {n j : ℕ} (h : j < n) :
    b l a n (j + 1) = a * b l a n j := by
  cases l
  · show a⁻¹ ^ (n - (j + 1)) = a * a⁻¹ ^ (n - j)
    rw [show n - j = n - (j + 1) + 1 by omega, pow_succ', mul_inv_cancel_left₀ (ne_zero ha)]
  · exact pow_succ' _ _

theorem p_step (ha : stableDir l a) (j i : ℕ) :
    p l a (j + 1) i = a * p l a j i + if j = i then 1 else 0 := by
  cases l <;> simp only [p, Bool.false_eq_true, ↓reduceIte]
  · rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, ite_eq_right h.ne', mul_zero, add_zero]
    · rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        Nat.add_sub_cancel_left, pow_one, mul_neg, mul_inv_cancel₀ (ne_zero ha), neg_add_cancel]
    · rw [ite_eq_right (Nat.not_lt.mpr h), ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne, add_zero,
        show i + 1 - j = i + 1 - (j + 1) + 1 by omega, pow_succ', mul_neg,
        mul_inv_cancel_left₀ (ne_zero ha)]
  · rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, ite_eq_right h.ne', add_zero,
        show j + 1 - 1 - i = j - 1 - i + 1 by omega, pow_succ']
    · rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_zero, zero_add]
    · rw [ite_eq_right (Nat.not_lt.mpr h), ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne,
      mul_zero, add_zero]

variable {n : ℕ} {c : E} {f x : ℕ → E}

theorem response_eq (l : Bool) (a : ℝ) (n : ℕ) (c : E) (f : ℕ → E) (j : ℕ) :
    (data E l a).response n c f j =
      b l a n j • c + ∑ i ∈ range n, p l a j i • f i :=
  rfl

theorem solves_response (ha : stableDir l a) (n : ℕ) (c : E) (f : ℕ → E) :
    (data E l a).Solves n c f ((data E l a).response n c f) := by
  constructor
  · intro j hj
    change _ = a • (data E l a).response n c f j + f j
    have key (i : ℕ) :
        p l a (j + 1) i • f i = a • p l a j i • f i + if j = i then f i else 0 := by
      rw [p_step ha, add_smul, mul_smul, ite_smul, one_smul, zero_smul]
    simp_rw [response_eq, key]
    rw [b_step ha hj, mul_smul, sum_add_distrib, ← Finset.smul_sum, sum_ite_eq,
      ite_eq_left (mem_range.mpr hj), ← add_assoc, ← smul_add]
  · cases l
    · change (data E false a).response n c f n = c
      rw [response_eq]
      have hb : b false a n n = 1 := by simp [b]
      rw [hb, one_smul, sum_eq_zero, add_zero]
      intro i hi
      have hp : p false a n i = 0 := ite_eq_left (mem_range.mp hi)
      rw [hp, zero_smul]
    · change (data E true a).response n c f 0 = c
      rw [response_eq]
      simp [b, p]

theorem unique (ha : stableDir l a) {y : ℕ → E}
    (hx : (data E l a).Solves n c f x)
    (hy : (data E l a).Solves n c f y) :
    ∀ j ≤ n, x j = y j := by
  intro j hj
  cases l
  · induction hj using Nat.decreasingInduction with
    | self => exact hx.2.trans hy.2.symm
    | of_succ j hj ih =>
      rw [hx.1 j hj, hy.1 j hj] at ih
      exact smul_right_injective E (ne_zero ha) (add_right_cancel ih)
  · induction j with
    | zero => exact hx.2.trans hy.2.symm
    | succ j ih =>
      rw [hx.1 j hj, hy.1 j hj, ih (Nat.le_of_succ_le hj)]

theorem solves_iff (ha : stableDir l a) :
    (data E l a).Solves n c f x ↔
      ∀ j ≤ n, x j = (data E l a).response n c f j := by
  have hs := solves_response ha n c f
  refine ⟨fun hx => unique ha hx hs, fun he => ⟨?_, ?_⟩⟩
  · intro j hj
    rw [he _ hj, he _ hj.le]
    exact hs.1 j hj
  · rw [he _ (Nat.zero_le _), he _ le_rfl]
    exact hs.2

end Scalar

variable (E)

/-- Constant scalar rate; `true` for left boundary condition. -/
def scalar (l : Bool) (a : ℝ) (ha : stableDir l a) : Green E where
  toKernel := Scalar.data E l a
  solves_iff := Scalar.solves_iff ha
  base_le n j := (scale_norm_le _).trans (Scalar.b_le ha n j)
  pulse_le j i := (scale_norm_le _).trans (Scalar.p_le ha j i)

/-- Constant scalar rate, left boundary condition. -/
def left (a : ℝ) (ha : |a| ≤ 1) : Green E := scalar E true a ha

/-- Constant scalar rate, right boundary condition. -/
def right (a : ℝ) (ha : 1 ≤ |a|) : Green E := scalar E false a ha

end Green

/-! ## Analytic solution of the nonlinear problem

Here the forcing at each step may depend on the state there, and be small
on a fixed ball. Provided the total such analytic bound, plus size of the
boundary data, is less than half the ball radius, the Green operator applied
to these data gives a contraction on a smaller closed ball. We use the
sup norm on a finite tuple (`Segment`). -/

namespace Green

abbrev Segment (E : Type) (n : ℕ) := Fin (n + 1) → E

def segment (n : ℕ) (x : ℕ → E) : Segment E n := fun j => x j

/-- Read as a sequence; values past n immaterial. -/
def read {n : ℕ} (u : Segment E n) (i : ℕ) : E :=
  u ⟨min i n, Nat.lt_succ_of_le (min_le_right ..)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem read_segment (x : ℕ → E) {i n : ℕ} (hi : i ≤ n) :
    read (segment n x) i = x i :=
  congrArg x (min_eq_left hi)

omit [NormedSpace ℝ E] in
theorem segment_norm_lt {n : ℕ} {x : ℕ → E} {r : ℝ} (hr : 0 < r)
    (h : ∀ i ≤ n, ‖x i‖ < r) : ‖segment n x‖ < r :=
  (pi_norm_lt_iff hr).mpr fun i => h i (Nat.le_of_lt_succ i.isLt)

omit [NormedSpace ℝ E] in
theorem norm_read_le {n : ℕ} (u : Segment E n) (i : ℕ) : ‖read u i‖ ≤ ‖u‖ :=
  norm_le_pi_norm u _

variable (g : Green E)

/-- Green step, to be solved as a fixed point in segments. -/
def update (n : ℕ) (c : E) (f : ℕ → E → E) (u : Segment E n) : Segment E n :=
  segment n (g.response n c (fun i => f i (read u i)))

theorem fixed_of_solves {n : ℕ} {c : E} {f : ℕ → E → E} {x : ℕ → E}
    (h : g.Solves n c (fun i => f i (x i)) x) :
    segment n x = g.update n c f (segment n x) := by
  have he := g.response_congr (n := n) c (fun i hi => congrArg (f i) (read_segment x hi.le))
  rw [update, he]
  exact funext fun i => g.solves_iff.mp h i (Nat.le_of_lt_succ i.isLt)

theorem solves_of_fixed {n : ℕ} {c : E} {f : ℕ → E → E} {u : Segment E n}
    (h : u = g.update n c f u) :
    g.Solves n c (fun i => f i (read u i)) (read u) := by
  refine g.solves_iff.mpr fun i hi => ?_
  exact (congrArg (fun x => read x i) h).trans (read_segment _ hi)

variable {n : ℕ} {r d : ℝ} {L : ℕ → ℝ}

private theorem ab_apply {f : F → E} {p : F} (hr : 0 < r) (h : ABound r f p d)
    {B : E →L[ℝ] E} (hB : ‖B‖ ≤ 1) :
    ABound r (fun x => B (f x)) p d :=
  (h.clm B).mono (mul_le_of_le_one_left (h.nonneg hr) hB)

theorem ab_response {c : F → E} {f : F → ℕ → E} {p : F} (hr : 0 < r)
    (hc : ABound r c p d)
    (hf : ∀ i < n, ABound r (fun x => f x i) p (L i)) (j : ℕ) :
    ABound r (fun x => g.response n (c x) (f x) j) p (d + ∑ i ∈ range n, L i) :=
  (ab_apply hr hc (g.base_le ..)).add
    (ABound.sum (fun i hi => ab_apply hr (hf i (mem_range.mp hi)) (g.pulse_le ..)))

private theorem ab_segment {v : F → ℕ → E} {p : F} (hr : 0 < r)
    (h : ∀ j, ABound r (fun x => v x j) p d) :
    ABound r (fun x => segment n (v x)) p d :=
  ABound.pi ((h 0).nonneg hr) (fun i => h i)

theorem ab_update (hr : 0 < r) (c : E) {f : ℕ → E → E}
    (hf : ∀ i < n, ABound r (f i) 0 (L i)) :
    ABound r (g.update n c f) 0 (‖c‖ + ∑ i ∈ range n, L i) := by
  apply ab_segment hr
  apply g.ab_response hr (ABound.const c)
  intro i hi
  exact ABound.comp (hf i hi) (ABound.sub_center.apply _) hr

theorem ab_update_params (hr : 0 < r)
    {c : F → E} {f : F → ℕ → E → E} {p : F}
    (hc : ABound r c p d)
    (hf : ∀ i < n, ABound r (fun z : F × E => f z.1 i z.2) (p, 0) (L i)) :
    ABound r (fun z : F × Segment E n => g.update n (c z.1) (f z.1) z.2)
      (p, 0) (d + ∑ i ∈ range n, L i) := by
  apply ab_segment hr
  apply g.ab_response hr (ABound.comp (f := Prod.fst) hc ABound.sub_center.fst hr)
  intro i hi
  refine ABound.comp (x := (p, 0)) (f := fun z : F × Segment E n => (z.1, read z.2 i))
    (hf i hi) ?_ hr
  have hu := ABound.sub_center (r := r) (x := (p, (0 : Segment E n)))
  exact (hu.fst.prodMk (hu.snd.apply _)).mono (max_le le_rfl le_rfl)

/-- Solution chosen as the fixed point near zero; see `solve_spec`. -/
def solve (n : ℕ) (c : E) (f : ℕ → E → E) : ℕ → E :=
  read (rootNear (fun u => u - g.update n c f u) 0)

/-- Analytic solution with small data. -/
theorem solve_spec [CompleteSpace E] (hr : 0 < r)
    {c : F → E} {f : F → ℕ → E → E} {p : F}
    (hc : ABound r c p d)
    (hf : ∀ i < n, ABound r (fun z : F × E => f z.1 i z.2) (p, 0) (L i))
    (hs : d + ∑ i ∈ range n, L i < r / 2) :
    let x := fun q => g.solve n (c q) (f q)
    (∀ j, ABound r (fun q => x q j) p (d + ∑ i ∈ range n, L i)) ∧
    ∀ q ∈ ball p r, g.Solves n (c q) (fun i => f q i (x q i)) (x q) := by
  obtain ⟨hab, he⟩ := (g.ab_update_params hr hc hf).fixed hr hs
  exact ⟨fun _ => hab.apply _, fun q hq => g.solves_of_fixed (he q hq).1⟩

/-- Small solution, with data small enough for parallel Newton. -/
structure Small (r : ℝ) (n : ℕ) (c : E) (f : ℕ → E → E) (x : ℕ → E) : Prop where
  solves : g.Solves n c (fun i => f i (x i)) x
  size : ∀ j ≤ n, ‖x j‖ < r
  data : ∃ L : ℕ → ℝ, ‖c‖ + ∑ i ∈ range n, L i ≤ r / 4 ∧
    ∀ i < n, ABound r (f i) 0 (L i)

theorem Small.fixed {g : Green E} {c : E} {f : ℕ → E → E} {x : ℕ → E}
    (h : g.Small r n c f x) (hr : 0 < r) :
    ABound r (g.update n c f) 0 (r / 4) ∧
    ‖segment n x‖ < r ∧
    segment n x = g.update n c f (segment n x) := by
  obtain ⟨_, hs, hf⟩ := h.data
  exact ⟨(g.ab_update hr c hf).mono hs, segment_norm_lt hr h.size, g.fixed_of_solves h.solves⟩

end Green

end Legs

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
