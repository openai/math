module

public import Mathlib.Topology.Instances.ENat
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.RadialSpec
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Corner.DwellTheorem
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Euler Filter Real
open scoped Topology ContDiff FastNormed FastBox

open ContinuousLinearMap

/-- Stable and unstable coordinates, including parameters.
Stable parameter is scaled spin, unstable parameter scaled energy. -/
abbrev Seed (S U : Type) := (ℝ × S) × ℝ × U
variable {S U : Type} [FastBox S] [FastBox U]

section
variable (c : W ≃L[ℝ] S × U)

/-- Decode shape coordinates on a cut. -/
def shape : Seed S U →L[ℝ] W :=
  c.symm.toContinuousLinearMap.comp (prodMap (snd ..) (snd ..))

lemma code_shape (z : Seed S U) : c (shape c z) = (z.1.2, z.2.2) :=
  c.apply_symm_apply _

/-- Combine parameters and shape. -/
def seed (H J : ℝ) (w : W) : Seed S U := ((J, (c w).1), H, (c w).2)

lemma shape_seed (H J : ℝ) (w : W) : shape c (seed c H J w) = w :=
  c.symm_apply_apply _

lemma seed_shape (z : Seed S U) : seed c z.2.1 z.1.1 (shape c z) = z := by
  unfold seed
  rw [code_shape]

lemma seed_zero : seed c 0 0 0 = 0 := by unfold seed; rw [c.map_zero]; rfl

end

/-- Ratio of consecutive radial cuts (inward). -/
def down (t : ℝ) : ℝ := (exp t)⁻¹

lemma down_pos (t : ℝ) : 0 < down t := inv_pos.mpr (exp_pos _)
lemma down_lt {t : ℝ} (ht : 0 < t) : down t < 1 := inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr ht)

/-- One step, including parameters. -/
def advance (o : PFrame) (s : Side) (t : ℝ) (c : W ≃L[ℝ] S × U) (z : Seed S U) : Seed S U :=
  seed c (exp t ^ 2 * z.2.1) (down t * z.1.1) (o.step s t z.2.1 z.1.1 (shape c z))

private lemma advance_zero {o : PFrame} {t : ℝ} {c : W ≃L[ℝ] S × U}
    (h : o.StepAt .future t 0 0 (shape c 0)) :
    advance o .future t c 0 = 0 := by
  rw [(shape c).map_zero] at h
  rw [advance, (shape c).map_zero]
  change seed c (_ * 0) (_ * 0) (o.step .future t 0 0 0) = 0
  rw [h.step_zero, mul_zero, mul_zero, seed_zero]

/-- A radial dwell chart. `c` organizes the stable and unstable directions of shape. -/
structure Linger (o : PFrame) (t : ℝ) (c : W ≃L[ℝ] S × U) where
  good : o.Good
  t_pos : 0 < t
  /-- Radius of the neighborhood. -/
  r : ℝ
  /-- Rate of decay. -/
  q : ℝ
  r_pos : 0 < r
  q_pos : 0 < q
  q_lt : q < 1
  reg : ∀ {z : Seed S U}, ‖z‖ < r → o.StepAt .future t z.2.1 z.1.1 (shape c z)
  cost : ∃ b, 1 ≤ b ∧ ∀ ⦃x y⦄, ‖x‖ < r → ‖y‖ < r →
    dist (advance o .future t c x) (advance o .future t c y) ≤ b * dist x y ∧
    dist x y ≤ b * dist (advance o .future t c x) (advance o .future t c y)

  sol : ℕ∞ × ℕ∞ → Seed S U → Seed S U
  step : ∀ {z}, ‖z‖ < r → ∀ i j,
    advance o .future t c (sol (i, j + 1) z) = sol (i + 1, j) z
  start : ∀ {z}, ‖z‖ < r → ∀ j, (sol (0, j) z).1 = z.1
  stop : ∀ {z}, ‖z‖ < r → ∀ i, (sol (i, 0) z).2 = z.2
  conv : ∀ {z}, ‖z‖ < r → ∀ {a : ℕ → ℕ∞ × ℕ∞} {p}, Tendsto a atTop (𝓝 p) →
    CConv ω atTop z (sol ∘ a) (sol p)

  bound : ∀ {z}, ‖z‖ < r → ∀ i j, ‖sol (i, j) z‖ < r
  decay : ∀ {z}, ‖z‖ < r → ∀ i j : ℕ, ‖sol (i, j) z‖ ≤ q ^ min i j * ‖z‖
  rate : ∀ {z}, ‖z‖ < r → ∀ n : ℕ, dist (sol (n, 0) z) (sol (⊤, 0) z) ≤ q ^ n * (2 * r)

  left_unique : ∀ {z}, ‖z‖ < r → ∀ x : ℕ → Seed S U, (∀ i, ‖x i‖ < r) →
    (∀ i, advance o .future t c (x i) = x (i + 1)) → (x 0).1 = z.1 → sol (0, ⊤) z = x 0
  right_unique : ∀ {z}, ‖z‖ < r → ∀ x : ℕ → Seed S U, (∀ i, ‖x i‖ < r) →
    (∀ i, advance o .future t c (x (i + 1)) = x i) → (x 0).2 = z.2 → sol (⊤, 0) z = x 0

  tangent_left :
    HasFDerivAt (fun s => sol (0, ⊤) (s, 0)) (inl ℝ (ℝ × S) (ℝ × U)) 0
  tangent_right :
    HasFDerivAt (fun u => sol (⊤, 0) (0, u)) (inr ℝ (ℝ × S) (ℝ × U)) 0

lemma pair_lt {E F : Type*} [Norm E] [Norm F] {x : E} {y : F} {r : ℝ}
    (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖(x, y)‖ < r :=
  max_lt hx hy

lemma left_lt {E F : Type*} [Norm E] [Norm F] {z : E × F} {r : ℝ}
    (h : ‖z‖ < r) : ‖z.1‖ < r := (le_max_left ..).trans_lt h

lemma right_lt {E F : Type*} [Norm E] [Norm F] {z : E × F} {r : ℝ}
    (h : ‖z‖ < r) : ‖z.2‖ < r := (le_max_right ..).trans_lt h

lemma near_lt {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ}
    (hx : ‖x‖ < r) : ∀ᶠ y in 𝓝 x, ‖y‖ < r :=
  (continuous_norm.tendsto x).eventually (gt_mem_nhds hx)

lemma continuousAt_index {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace I] [DiscreteTopology I]
    {n : X → I} {F : I → X → Y} {x : X}
    (hn : ContinuousAt n x) (h : ContinuousAt (F (n x)) x) :
    ContinuousAt (fun z => F (n z) z) x :=
  h.congr (hn.eventually (show ∀ᶠ i in 𝓝 (n x), i = n x by
    rw [nhds_discrete]; exact eventually_pure.mpr rfl) |>.mono (fun z hz => by rw [← hz]))

namespace Linger
variable {o : PFrame} {t : ℝ} {c : W ≃L[ℝ] S × U} (d : Linger o t c)
  {z : Seed S U} {s : ℝ × S} {u : ℝ × U}

lemma zero_lt {E : Type*} [SeminormedAddCommGroup E] : ‖(0 : E)‖ < d.r :=
  (norm_zero).trans_lt d.r_pos

lemma analytic (hz : ‖z‖ < d.r) (a : ℕ∞ × ℕ∞) : AnalyticAt ℝ (d.sol a) z :=
  (d.conv hz (tendsto_const_nhds (x := a))).contDiffAt.analyticAt

lemma converges (hz : ‖z‖ < d.r) {a : ℕ → ℕ∞ × ℕ∞} {p} (ha : Tendsto a atTop (𝓝 p)) :
    Tendsto (fun n => d.sol (a n) z) atTop (𝓝 (d.sol p z)) :=
  (d.conv hz ha).tendsto_apply tendsto_const_nhds

lemma spin (hz : ‖z‖ < d.r) (i : ℕ) (j : ℕ∞) :
    (d.sol (i, j) z).1.1 = down t ^ i * z.1.1 := by
  induction i generalizing j with
  | zero => rw [Nat.cast_zero, pow_zero, one_mul, d.start hz]
  | succ i ih =>
    rw [Nat.cast_succ, ← d.step hz]
    change down t * _ = _
    rw [ih, pow_succ', mul_assoc]

private lemma energy_cancel (t b : ℝ) : b = down t ^ 2 * (exp t ^ 2 * b) := by
  rw [down, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (exp_pos t).ne')]

lemma energy (hz : ‖z‖ < d.r) (i : ℕ∞) (j : ℕ) :
    (d.sol (i, j) z).2.1 = (down t ^ j) ^ 2 * z.2.1 := by
  induction j generalizing i with
  | zero => rw [Nat.cast_zero, pow_zero, one_pow, one_mul, d.stop hz]
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ' _ j, mul_pow, mul_assoc, ← ih (i + 1), ← d.step hz]
    exact energy_cancel ..

lemma spin_top (hz : ‖z‖ < d.r) (j : ℕ∞) : (d.sol (⊤, j) z).1.1 = 0 := by
  apply tendsto_nhds_unique
    (d.converges hz (ENat.tendsto_natCast_nhds_top.prodMk_nhds
      (tendsto_const_nhds (x := j)))).fst_nhds.fst_nhds
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (down_pos t).le
    (down_lt d.t_pos)).mul_const z.1.1
  rw [zero_mul] at h
  exact h.congr (fun i => (d.spin hz i j).symm)

lemma energy_top (hz : ‖z‖ < d.r) (i : ℕ∞) : (d.sol (i, ⊤) z).2.1 = 0 := by
  apply tendsto_nhds_unique
    (d.converges hz ((tendsto_const_nhds (x := i)).prodMk_nhds
      ENat.tendsto_natCast_nhds_top)).snd_nhds.fst_nhds
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (down_pos t).le
    (down_lt d.t_pos)).pow 2).mul_const z.2.1
  rw [zero_pow two_ne_zero, zero_mul] at h
  exact h.congr (fun j => (d.energy hz i j).symm)

lemma corner (hz : ‖z‖ < d.r) : d.sol (⊤, ⊤) z = 0 := by
  apply norm_le_zero_iff.mp
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one d.q_pos.le d.q_lt).mul_const ‖z‖
  rw [zero_mul] at h
  have t' := ENat.tendsto_natCast_nhds_top
  exact le_of_tendsto_of_tendsto' (d.converges hz (t'.prodMk_nhds t')).norm h
    (fun n => by simpa only [min_self] using d.decay hz n n)

/-- Shape on the inner cut. -/
def left (n : ℕ) (a : Seed S U) : W := shape c (d.sol (0, n) a)

/-- Shape on the outer cut. -/
def right (n : ℕ) (a : Seed S U) : W := shape c (d.sol (n, 0) a)

/-- Limit on the inner cut; zero energy. -/
def stable (p : ℝ × S) : W := shape c (d.sol (0, ⊤) (p, 0))

/-- Limit on the outer cut; zero angular momentum. -/
def unstable (p : ℝ × U) : W := shape c (d.sol (⊤, 0) (0, p))

lemma left_step (hz : ‖z‖ < d.r) (i : ℕ) :
    advance o .future t c (d.sol (i, ⊤) z) = d.sol ((i + 1 : ℕ), ⊤) z := by
  simpa only [top_add, Nat.cast_add, Nat.cast_one] using d.step hz i ⊤

lemma right_step (hz : ‖z‖ < d.r) (j : ℕ) :
    advance o .future t c (d.sol (⊤, (j + 1 : ℕ)) z) = d.sol (⊤, j) z := by
  simpa only [top_add, Nat.cast_add, Nat.cast_one] using d.step hz ⊤ j

lemma stable_sol (hz : ‖z‖ < d.r) :
    d.stable z.1 = shape c (d.sol (0, ⊤) z) := by
  have e := d.left_unique (pair_lt (left_lt hz) d.zero_lt) (fun i => d.sol (i, ⊤) z)
    (fun i => d.bound hz ..) (d.left_step hz)
    (by dsimp only; rw [Nat.cast_zero, d.start hz])
  rw [Nat.cast_zero] at e
  exact congrArg (shape c) e

lemma unstable_sol (hz : ‖z‖ < d.r) :
    d.unstable z.2 = shape c (d.sol (⊤, 0) z) := by
  have e := d.right_unique (pair_lt d.zero_lt (right_lt hz)) (fun j => d.sol (⊤, j) z)
    (fun j => d.bound hz ..) (d.right_step hz)
    (by dsimp only; rw [Nat.cast_zero, d.stop hz])
  rw [Nat.cast_zero] at e
  exact congrArg (shape c) e

lemma code_left (hz : ‖z‖ < d.r) (n : ℕ) : (c (d.left n z)).1 = z.1.2 := by
  rw [left, code_shape, d.start hz]

lemma code_stable (hs : ‖s‖ < d.r) : (c (d.stable s)).1 = s.2 := by
  rw [stable, code_shape, d.start (pair_lt hs d.zero_lt)]

lemma code_unstable (hu : ‖u‖ < d.r) : (c (d.unstable u)).2 = u.2 := by
  rw [unstable, code_shape, d.stop (pair_lt d.zero_lt hu)]

lemma conv_left (hz : ‖z‖ < d.r) :
    CConv ∞ atTop z d.left (fun a => d.stable a.1) := by
  have h := (d.conv hz ((tendsto_const_nhds (x := 0)).prodMk_nhds
    ENat.tendsto_natCast_nhds_top)).clm (shape c)
  exact (h.of_le le_top).congr (Eventually.of_forall (fun _ => rfl))
    ((near_lt hz).mono fun _ ha => d.stable_sol ha)

lemma conv_right (hz : ‖z‖ < d.r) :
    CConv ∞ atTop z d.right (fun a => d.unstable a.2) := by
  have h := (d.conv hz (ENat.tendsto_natCast_nhds_top.prodMk_nhds
    (tendsto_const_nhds (x := 0)))).clm (shape c)
  exact (h.of_le le_top).congr (Eventually.of_forall (fun _ => rfl))
    ((near_lt hz).mono fun _ ha => d.unstable_sol ha)

private lemma dist_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (A : E →L[ℝ] F) {x y : E} {r : ℝ} (h : dist x y ≤ r) :
    dist (A x) (A y) ≤ ‖A‖ * r :=
  (A.lipschitzWith.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma unstable_rate (hz : ‖z‖ < d.r) (n : ℕ) :
    dist (d.right n z) (d.unstable z.2) ≤ ‖shape c‖ * (d.q ^ n * (2 * d.r)) := by
  rw [d.unstable_sol hz]
  exact dist_le _ (d.rate hz n)

lemma analytic_stable (hs : ‖s‖ < d.r) : AnalyticAt ℝ d.stable s :=
  ((shape c).analyticAt _).comp ((d.analytic (pair_lt hs d.zero_lt) (0, ⊤)).comp
    (f := fun s => (s, 0)) (analyticAt_id.prod analyticAt_const))

lemma analytic_unstable (hu : ‖u‖ < d.r) : AnalyticAt ℝ d.unstable u :=
  ((shape c).analyticAt _).comp ((d.analytic (pair_lt d.zero_lt hu) (⊤, 0)).comp
    (analyticAt_const.prod analyticAt_id))

lemma stable_tangent (s : ℝ × S) :
    fderiv ℝ d.stable 0 s = c.symm (s.2, 0) := by
  have h : HasFDerivAt d.stable _ 0 := (shape c).hasFDerivAt.comp _ d.tangent_left
  rw [h.fderiv]
  rfl

lemma unstable_tangent (u : ℝ × U) :
    fderiv ℝ d.unstable 0 u = c.symm (0, u.2) := by
  have h : HasFDerivAt d.unstable _ 0 := (shape c).hasFDerivAt.comp _ d.tangent_right
  rw [h.fderiv]
  rfl

lemma stable_hom {J : ℝ} (hJ : ‖J‖ < d.r) : d.stable (J, 0) = 0 := by
  let x (i : ℕ) := seed c 0 (down t ^ i * J) 0
  have bx (i : ℕ) : ‖x i‖ < d.r := by
    have h : ‖down t ^ i * J‖ ≤ ‖J‖ := by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (down_pos _).le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (down_pos _).le
        (down_lt d.t_pos).le)
    unfold x seed
    rw [c.map_zero]
    exact pair_lt (pair_lt (h.trans_lt hJ) d.zero_lt) d.zero_lt
  have step (i : ℕ) : advance o .future t c (x i) = x (i + 1) := by
    rw [advance, show shape c (x i) = 0 from shape_seed .., (d.reg (bx i)).step_zero]
    unfold x
    change seed c (_ * 0) (_ * (down t ^ i * J)) _ = _
    rw [mul_zero, pow_succ' _ i, mul_assoc]
  have h0 : (x 0).1 = (J, 0) := by
    unfold x seed
    rw [pow_zero, one_mul, c.map_zero]
    rfl
  unfold stable
  rw [d.left_unique (pair_lt (pair_lt hJ d.zero_lt) d.zero_lt) x bx step h0]
  exact shape_seed ..

lemma stable_zero : d.stable 0 = 0 := d.stable_hom d.zero_lt

lemma unstable_zero : d.unstable 0 = 0 := by
  rw [unstable, d.right_unique (pair_lt d.zero_lt d.zero_lt) (fun _ => 0) (fun _ => d.zero_lt)
    (fun _ => advance_zero (d.reg d.zero_lt)) rfl, (shape c).map_zero]

/-! ### Tangential cost, via two-point estimates -/

private lemma dist_seed_le {a b : Seed S U} (hJ : a.1.1 = b.1.1) (hH : a.2.1 = b.2.1) :
    dist a b ≤ ‖c.toContinuousLinearMap‖ * dist (shape c a) (shape c b) := by
  calc
    dist a b = dist (c (shape c a)) (c (shape c b)) := by
      rw [code_shape, code_shape, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, hJ, hH,
        dist_self, dist_self, max_eq_right dist_nonneg, max_eq_right dist_nonneg]
      rfl
    _ ≤ _ := c.lipschitzWith.dist_le_mul ..

private lemma cost_comp {a b a' b' : Seed S U} {R : ℝ} (hR : 0 ≤ R)
    (hJ : a.1.1 = b.1.1) (hH : a.2.1 = b.2.1)
    (h : dist a' b' ≤ R * dist a b) :
    dist (shape c a') (shape c b') ≤
      max 1 (‖shape c‖ * (R * ‖c.toContinuousLinearMap‖)) *
      dist (shape c a) (shape c b) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
  rw [mul_assoc, mul_assoc R]
  exact dist_le _ (h.trans (mul_le_mul_of_nonneg_left (dist_seed_le hJ hH) hR))

private lemma cost_nat (f : ℕ → ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i j, f (i + 1) j ≤ R * f i (j + 1) ∧ f i (j + 1) ≤ R * f (i + 1) j) (i n : ℕ) :
    f (i + n) 0 ≤ R ^ n * f i n ∧ f i n ≤ R ^ n * f (i + n) 0 := by
  induction n generalizing i with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]; exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm]
    constructor
    · rw [pow_succ, mul_assoc]
      exact (ih (i + 1)).1.trans (mul_le_mul_of_nonneg_left (h i n).1 (pow_nonneg hR _))
    · rw [pow_succ', mul_assoc]
      exact (h i n).2.trans (mul_le_mul_of_nonneg_left (ih (i + 1)).2 hR)

/-- Exponential bi-Lipschitz bound on each finite dwell with fixed parameters. -/
lemma endpoint_cost : ∃ B, 1 ≤ B ∧ ∀ ⦃x y : Seed S U⦄, ‖x‖ < d.r → ‖y‖ < d.r →
    x.1.1 = y.1.1 → x.2.1 = y.2.1 → ∀ n,
    dist (d.right n x) (d.right n y) ≤ B ^ n * dist (d.left n x) (d.left n y) ∧
    dist (d.left n x) (d.left n y) ≤ B ^ n * dist (d.right n x) (d.right n y) := by
  obtain ⟨R, hR, h⟩ := d.cost
  have hR₀ := zero_le_one.trans hR
  let B := max 1 (‖shape c‖ * (R * ‖c.toContinuousLinearMap‖))
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨B, hB, ?_⟩
  intro x y hx hy hJ hH n
  let f (i j : ℕ) := dist (shape c (d.sol (i, j) x)) (shape c (d.sol (i, j) y))
  have eJ (i j : ℕ) : (d.sol (i, j) x).1.1 = (d.sol (i, j) y).1.1 := by
    rw [d.spin hx, d.spin hy, hJ]
  have eH (i j : ℕ) : (d.sol (i, j) x).2.1 = (d.sol (i, j) y).2.1 := by
    rw [d.energy hx, d.energy hy, hH]
  have g (i j : ℕ) : f (i + 1) j ≤ B * f i (j + 1) ∧ f i (j + 1) ≤ B * f (i + 1) j := by
    have a := h (d.bound hx i (j + 1)) (d.bound hy i (j + 1))
    rw [d.step hx, d.step hy, ← Nat.cast_succ, ← Nat.cast_succ] at a
    exact ⟨cost_comp hR₀ (eJ ..) (eH ..) a.1, cost_comp hR₀ (eJ ..) (eH ..) a.2⟩
  have a := cost_nat f (zero_le_one.trans hB) g 0 n
  rw [zero_add] at a
  exact a

/-! ### The actual passage -/

variable {R ρ h j : ℝ} {n : ℕ}

lemma unstable_on (hu : ‖u‖ < d.r) (hR : 0 < R) (hH : u.1 = h * R ^ 2) :
    o.On R h 0 (d.unstable u) := by
  have hz := pair_lt (d.zero_lt (E := ℝ × S)) hu
  refine (d.reg (d.bound hz ⊤ 0)).source hR ?_ ?_
  · rw [d.stop hz]
    exact hH
  · rw [d.spin_top hz, zero_div]

lemma left_on (hz : ‖z‖ < d.r) (hR : 0 < R)
    (hH : z.2.1 = h * R ^ 2) (hJ : z.1.1 * (R * down t ^ n) = j) :
    o.On (R * down t ^ n) h j (d.left n z) := by
  have hr := mul_pos hR (pow_pos (down_pos t) n)
  refine (d.reg (d.bound hz 0 n)).source hr ?_ ?_
  · rw [d.energy hz, hH, mul_pow R, mul_comm, mul_assoc]
  · rw [d.start hz]; exact (eq_div_iff hr.ne').mpr hJ

lemma right_on (hz : ‖z‖ < d.r) (hR : 0 < R)
    (hH : z.2.1 = h * R ^ 2) (hJ : z.1.1 * (R * down t ^ n) = j) :
    o.On R h j (d.right n z) := by
  refine (d.reg (d.bound hz n 0)).source hR ?_ ?_
  · rw [d.stop hz]; exact hH
  · apply (eq_div_iff hR.ne').mpr
    rw [d.spin hz, mul_comm (down t ^ n), mul_assoc, mul_comm _ R]
    exact hJ

/-- One actual step, with its fee on the small ball. -/
lemma advance_passage (hρ : 0 < ρ) :
    ∃ F : Seed S U → Pair, ∀ z, ‖z‖ < d.r → ∀ h j,
      z.2.1 = h * ρ ^ 2 → z.1.1 = j / ρ →
      ContinuousAt F z ∧
      o.On (ρ * exp t) h j (shape c (advance o .future t c z)) ∧
      Hop o.m h (o.slice .future ρ h (j, shape c z))
        (o.slice .future (ρ * exp t) h (j, shape c (advance o .future t c z))) (F z) ∧
      0 < (F z).1 := by
  let f := fun z : Seed S U => o.fee .future t z.2.1 z.1.1 (shape c z)
  refine ⟨fun z => (ρ ^ 3 * (f z).1, (f z).2), ?_⟩
  intro z hz h j hH hJ
  have hf : ContinuousAt f z :=
    (d.reg hz).fee_analytic.continuousAt.comp
      (f := fun z : Seed S U => (t, z.2.1, z.1.1, shape c z))
      (continuousAt_const.prodMk (continuousAt_snd.fst.prodMk
        (continuousAt_fst.fst.prodMk (shape c).continuous.continuousAt)))
  rw [advance, shape_seed]
  exact ⟨(continuousAt_const.mul hf.fst).prodMk hf.snd, (d.reg hz).target hρ hH hJ,
    (d.reg hz).hop hρ hH hJ, mul_pos (pow_pos hρ _) ((d.reg hz).elapsed_pos d.t_pos)⟩

private lemma fees (hR : 0 < R) (n i : ℕ) :
    ∃ F : Seed S U → Pair, ∀ z, ‖z‖ < d.r → ∀ h j,
      z.2.1 = h * R ^ 2 → z.1.1 * (R * down t ^ (n + i)) = j →
      ContinuousAt F z ∧
      Hop o.m h (o.slice .future (R * down t ^ n) h (j, shape c (d.sol (i, n) z)))
        (o.slice .future R h (j, d.right (n + i) z)) (F z) ∧
      0 ≤ (F z).1 ∧ (0 < n → 0 < (F z).1) := by
  have pos := d.good.central.pos
  induction n generalizing i with
  | zero =>
    rw [zero_add, pow_zero, mul_one, Nat.cast_zero]
    refine ⟨fun _ => 0, fun z hz h j hH hJ => ⟨continuousAt_const, Hop.refl ?_ pos,
      le_rfl, fun hp => (lt_irrefl _ hp).elim⟩⟩
    exact (d.good.sliceAt _ (d.right_on hz hR hH hJ)).good
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih (i + 1)
    have hr := mul_pos hR (pow_pos (down_pos t) (n + 1))
    obtain ⟨G, hG⟩ := d.advance_passage hr
    refine ⟨fun z => G (d.sol (i, n + 1) z) + F z, ?_⟩
    intro z hz h j hH hJ
    have eH : (d.sol (i, (n + 1 : ℕ)) z).2.1 = h * (R * down t ^ (n + 1)) ^ 2 := by
      rw [d.energy hz, hH, mul_pow R, mul_comm, mul_assoc]
    have eJ : (d.sol (i, (n + 1 : ℕ)) z).1.1 = j / (R * down t ^ (n + 1)) := by
      apply (eq_div_iff hr.ne').mpr
      rw [d.spin hz, mul_comm (_ ^ i), mul_assoc, mul_comm (_ ^ i), mul_assoc,
        ← pow_add]
      exact hJ
    obtain ⟨hc, _, hstep, hp⟩ := hG _ (d.bound hz ..) h j eH eJ
    rw [Nat.cast_succ] at hc hstep hp ⊢
    have er : R * down t ^ (n + 1) * exp t = R * down t ^ n := by
      rw [pow_succ, ← mul_assoc, mul_assoc (R * _), down, inv_mul_cancel₀ (exp_pos _).ne',
        mul_one]
    rw [d.step hz, er, ← Nat.cast_succ] at hstep
    rw [Nat.add_right_comm, Nat.add_assoc] at hJ ⊢
    obtain ⟨hc', hrest, hp', _⟩ := hF z hz h j hH hJ
    have p := add_pos_of_pos_of_nonneg hp hp'
    exact ⟨(hc.comp (d.analytic hz _).continuousAt).add hc',
      hstep.trans hrest pos (.inl rfl), p.le, fun _ => p⟩

lemma passage {X : Type*} [TopologicalSpace X] {l : Filter X} {R : ℝ}
    {b : X → Seed S U} {n : X → ℕ} {h j : X → ℝ} (hR : 0 < R)
    (h' : ∀ᶠ x in l, ‖b x‖ < d.r ∧ ContinuousAt b x ∧ ContinuousAt n x ∧ 0 < n x ∧
      (b x).2.1 = h x * R ^ 2 ∧ (b x).1.1 * (R * down t ^ n x) = j x) :
    FlowsAlong l (fun _ => o.m) h
      (fun x => o.slice .future (R * down t ^ n x) (h x) (j x, d.left (n x) (b x)))
      (fun x => o.slice .future R (h x) (j x, d.right (n x) (b x))) := by
  choose F hF using fun k => d.fees hR k 0
  refine ⟨fun x => F (n x) (b x), h'.mono ?_⟩
  rintro x ⟨hx, hb, hn, hpos, hH, hJ⟩
  obtain ⟨hc, hp, _, hd⟩ := hF (n x) (b x) hx _ _ hH hJ
  exact ⟨continuousAt_index (F := fun k y => F k (b y)) hn (hc.comp hb), hp, hd hpos⟩

end Linger

/-! ### Lagrange and Euler charts -/

structure Spiral (o : PFrame) : Prop where
  good : o.Good
  real : o.IsReal
  k₁_pos : 0 < o.k₁
  k₂_lt : o.k₂ < -1 / 8

open Hom
variable (o : PFrame)

/-- Lagrange: two decaying coordinates and two growing coordinates. -/
@[no_expose] def lchart : W ≃L[ℝ] Pair × Pair :=
  (groups o .future).trans (.prodComm ℝ Pair Pair)

lemma lchart_apply (x : W) : lchart o x = (groups o .future x).swap := by rfl

lemma lchart_inv (s u : Pair) :
    (lchart o).symm (s, u) =
      ((saddle .future o.b o.k₂).symm (u.1, s.1), (saddle .future o.b o.k₁).symm (u.2, s.2)) := by
  rfl

abbrev ES := ℂ × ℝ

/-- Euler: spiral (decaying), decaying, growing. -/
@[no_expose] def echart (s : Side) : W ≃L[ℝ] ES × ℝ :=
  ((center s o.b o.k₂).prodCongr
    ((saddle s o.b o.k₁).trans (.prodComm ℝ ℝ ℝ))).trans
      (ContinuousLinearEquiv.prodAssoc ..).symm

lemma echart_apply (s : Side) (x : W) :
    echart o s x =
      let b := saddle s o.b o.k₁ x.2
      ((center s o.b o.k₂ x.1, b.2), b.1) := by rfl

abbrev LDwell (t : ℝ) := Linger o t (lchart o)

abbrev EDwell (t : ℝ) := Linger o t (echart o .future)

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
end
end

/-!
## Existence of radial dwell charts

We apply the discrete hyperbolic boundary problem (`Corner.Dwell`) to
the map `advance` in each of the two types of chart. Among other things,
the corner formulation gives the smooth convergence as the dwell
length goes to infinity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Corner Euler Filter Real ContinuousLinearMap
open scoped Topology ContDiff FastNormed FastBox

section
variable {X Y : Type} [FastBox X] [FastBox Y]

lemma cost {f : X → Y} {f' : X ≃L[ℝ] Y}
    (hf : HasStrictFDerivAt f f'.toContinuousLinearMap 0) :
    ∃ b, 1 ≤ b ∧ ∃ s ∈ 𝓝 (0 : X), ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
      dist (f x) (f y) ≤ b * dist x y ∧ dist x y ≤ b * dist (f x) (f y) := by
  obtain ⟨b, s, hs, h⟩ := hf.exists_lipschitzOnWith
  obtain ⟨c, t, ht, h'⟩ := hf.to_localInverse.exists_lipschitzOnWith
  let d := max 1 (max (b : ℝ) c)
  have hb : b ≤ d := (le_max_left ..).trans (le_max_right ..)
  have hc : c ≤ d := (le_max_right ..).trans (le_max_right ..)
  refine ⟨d, le_max_left .., _, inter_mem hs (inter_mem
    (hf.continuousAt.preimage_mem_nhds ht) hf.eventually_left_inverse), ?_⟩
  rintro x ⟨hx, hfx, ex⟩ y ⟨hy, hfy, ey⟩
  have g := h'.dist_le_mul (f x) hfx (f y) hfy
  rw [ex, ey] at g
  exact ⟨(h.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hb dist_nonneg),
    g.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)⟩

/-! ### Reading off a corner solution -/

variable {F : ℝ → X × Y → X × Y} {A : X →L[ℝ] X} {B : Y ≃L[ℝ] Y}
  {Ω : Set ℝ} {r q ε : ℝ} (d : Dwell ω F A B Ω r q ε)
  {z : X × Y} (hp : (0 : ℝ) ∈ Ω) (h0 : F 0 0 = 0)

include hp h0 in
lemma dw_decay (hz : ‖z‖ < r) (i j : ℕ) :
    ‖d.sol (0, z) (i, j)‖ ≤ q ^ min i j * ‖z‖ := by
  have hz' : Segment (F 0) r (i + j) (fun _ => 0) :=
    ⟨fun _ _ => (norm_zero).trans_lt d.r_pos, fun _ _ => h0⟩
  have h := d.compare hp (d.segment hp hz (i + j)) hz' (Nat.le_add_right i j)
  rw [d.path_zero hp hz, d.path_last hp hz] at h
  change ‖d.sol (0, z) _ - 0‖ ≤ max (_ * ‖z.1 - 0‖) (_ * ‖z.2 - 0‖) at h
  rw [sub_zero, sub_zero, sub_zero, Nat.add_sub_cancel_left] at h
  refine h.trans (max_le ?_ ?_)
  · exact mul_le_mul (pow_le_pow_of_le_one d.q_pos.le d.hq.le (min_le_left ..))
      (le_max_left ..) (norm_nonneg _) (pow_nonneg d.q_pos.le _)
  · exact mul_le_mul (pow_le_pow_of_le_one d.q_pos.le d.hq.le (min_le_right ..))
      (le_max_right ..) (norm_nonneg _) (pow_nonneg d.q_pos.le _)

include hp in
lemma dw_rate (hz : ‖z‖ < r) (n : ℕ) :
    dist (d.sol (0, z) (n, 0)) (d.sol (0, z) (⊤, 0)) ≤ q ^ n * (2 * r) := by
  rw [d.right hp hz, Prod.dist_eq, (d.boundary hp hz).snd]
  rw [show (d.unstable 0 z.2, z.2).2 = z.2 from rfl, dist_self,
    max_eq_left dist_nonneg, dist_eq_norm]
  apply le_trans _ (d.ends_rate hp hz n)
  exact le_max_left ..

include hp in
lemma dw_conv
    (hz : ‖z‖ < r) {a : ℕ → ℕ∞ × ℕ∞} {p} (ha : Tendsto a atTop (𝓝 p)) :
    CConv ω atTop z (fun n z => d.sol (0, z) (a n)) (fun z => d.sol (0, z) p) :=
  (d.conv_sol hp hz ha).comp_clm (inr ℝ ℝ (X × Y))

include hp h0

lemma dw_left (hT : fderiv ℝ (F 0) 0 = A.prodMap B) :
    HasFDerivAt (fun s => d.sol (0, s, 0) (0, ⊤)) (inl ℝ X Y) 0 := by
  have h := d.tangent hp h0 hT 0 ⊤
  rw [linear, decay_zero, decay_top] at h
  exact h.comp (0 : X) (inl ℝ X Y).hasFDerivAt

lemma dw_right (hT : fderiv ℝ (F 0) 0 = A.prodMap B) :
    HasFDerivAt (fun u => d.sol (0, 0, u) (⊤, 0)) (inr ℝ X Y) 0 := by
  have h := d.tangent hp h0 hT ⊤ 0
  rw [linear, decay_zero, decay_top] at h
  exact h.comp (0 : Y) (inr ℝ X Y).hasFDerivAt

end

/-! ### Linger from a splitting into modes -/

variable {S U : Type} [FastBox S] [FastBox U]

variable {o : PFrame} {t : ℝ} {c : W ≃L[ℝ] S × U}

def Small {X : Type} [FastBox X] (A : X ≃L[ℝ] X) :=
  ‖A.toContinuousLinearMap‖ < 1

/-- A hyperbolic chart for regular analytic stepping.
The stable and unstable blocks include spin and energy respectively. -/
@[expose] public def Hyper (o : PFrame) (s : Side) (t : ℝ) (c : W ≃L[ℝ] S × U) :=
  AnalyticAt ℝ (advance o s t c) 0 ∧
  (∀ᶠ z in 𝓝 0, o.StepAt s t z.2.1 z.1.1 (shape c z)) ∧
  ∃ A : (ℝ × S) ≃L[ℝ] (ℝ × S), ∃ B : (ℝ × U) ≃L[ℝ] (ℝ × U),
    ‖A.toContinuousLinearMap‖ < 1 ∧ ‖B.symm.toContinuousLinearMap‖ < 1 ∧
    HasFDerivAt (advance o s t c) (A.prodCongr B).toContinuousLinearMap 0

lemma dwell {X Y : Type} [FastBox X] [FastBox Y]
    {f : X × Y → X × Y} {A : X ≃L[ℝ] X} {B : Y ≃L[ℝ] Y}
    (hA : Small A) (hB : Small B.symm)
    (hT : HasFDerivAt f (A.prodCongr B).toContinuousLinearMap 0)
    (ha : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    {P : X × Y → Prop} (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∃ Ω : Set ℝ, 0 ∈ Ω ∧ ∃ r q,
      Nonempty (Dwell ω (fun _ => f) A.toContinuousLinearMap B Ω r q 1) ∧
      (∀ ⦃z⦄, ‖z‖ < r → P z) ∧
      ∃ b, 1 ≤ b ∧ ∀ ⦃x y⦄, ‖x‖ < r → ‖y‖ < r →
        dist (f x) (f y) ≤ b * dist x y ∧ dist x y ≤ b * dist (f x) (f y) := by
  have hs := ha.hasStrictFDerivAt
  rw [hT.fderiv] at hs
  obtain ⟨b, hb, s, hs, h⟩ := cost hs
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hp)
  obtain ⟨q, hq, hq'⟩ := exists_between (max_lt hA hB)
  obtain ⟨l, l'⟩ := max_lt_iff.mp hq
  have hf : AnalyticAt ℝ (fun z : ℝ × X × Y => f z.2) (0, 0) :=
    ha.comp (f := Prod.snd) analyticAt_snd
  obtain ⟨r, _, hr, Ω, hΩ, d⟩ := dwell_local (k := ω) (F := fun _ : ℝ => f) (p₀ := 0) le_top
    l l' hq' (hf.eventually_analyticAt.mono fun _ h => h.contDiffAt)
    h0 hT.fderiv hR zero_lt_one
  have hr' {x} (hx : ‖x‖ < r) : x ∈ s ∧ P x := hball (Metric.mem_ball.2
    ((dist_zero_right x).trans_lt (hx.trans hr)))
  exact ⟨Ω, hΩ, r, q, d, fun _ hx => (hr' hx).2, b, hb,
    fun _ _ hx hy => h (hr' hx).1 (hr' hy).1⟩

lemma make (ho : o.Good) (ht : 0 < t) (hh : Hyper o .future t c) :
    Nonempty (Linger o t c) := by
  obtain ⟨ha, hreg, A, B, hA, hB, hT⟩ := hh
  have h0 := advance_zero hreg.self_of_nhds
  obtain ⟨Ω, hp, r, q, ⟨d⟩, hr, hcost⟩ := dwell hA hB hT ha h0 hreg
  refine ⟨{
    good := ho
    t_pos := ht
    r := r
    q := q
    r_pos := d.r_pos
    q_pos := d.q_pos
    q_lt := d.hq
    reg := fun hz => hr hz
    cost := hcost
    sol := fun p z => d.sol (0, z) p
    step := fun hz => d.step hp hz
    start := fun hz => (d.boundary hp hz).fst
    stop := fun hz => (d.boundary hp hz).snd
    conv := fun hz _ _ hab => dw_conv d hp hz hab
    bound := fun hz => d.bound hp hz
    decay := fun hz => dw_decay d hp h0 hz
    rate := fun hz => dw_rate d hp hz
    tangent_left := dw_left d hp h0 hT.fderiv
    tangent_right := dw_right d hp h0 hT.fderiv
    left_unique := fun hz _ b e h => d.left_unique hp hz b e h 0
    right_unique := fun hz _ b e h => d.right_unique hp hz b e h 0
  }⟩

/-! ### Linearization -/

lemma derivative_split {X : Type} [FastBox X]
    {f : S × X → X} (hf : DifferentiableAt ℝ f 0)
    (h0 : ∀ᶠ s in 𝓝 0, f (s, 0) = 0)
    (s : S) (x : X) :
    Dx 0 (s, x) f (fderiv ℝ (fun a => f (0, a)) 0 x) := by
  let L := fderiv ℝ f 0
  have hu : Dx 0 s (fun a => f (a, 0)) (L (s, 0)) :=
    (Dx.fderiv hf (s, 0)).comp (f := fun a => (a, 0)) (x := 0) ((Dx.id ..).prodMk (.const ..))
  have hx : Dx 0 x (fun a => f (0, a)) (L (0, x)) :=
    (Dx.fderiv hf (0, x)).comp (f := fun a => (0, a)) (x := 0) ((Dx.const ..).prodMk (.id ..))
  have hv := (hu.congr_of_eventuallyEq (g := fun _ => 0)
    (h0.mono fun _ h => h.symm)).eq.symm.trans (Dx.const ..).eq
  refine (Dx.fderiv hf _).congr ?_
  change L _ = _
  rw [hx.eq, show (s, x) = (s, 0) + (0, x) by simp, L.map_add, hv, zero_add]

/-- Regularity and linearization of radial stepping: the derivative in
parameters doesn't affect the shape at zero (homographic trajectory). -/
public lemma linearize (o : PFrame) (ho : o.Good) (side : Side) (t) (c : W ≃L[ℝ] S × U)
    (r : RadialSpec) :
    AnalyticAt ℝ (advance o side t c) 0 ∧
    (∀ᶠ z in 𝓝 0, o.StepAt side t z.2.1 z.1.1 (shape c z)) ∧
    ∀ z, Dx 0 z (advance o side t c) (seed c (exp t ^ 2 * z.2.1) (down t * z.1.1)
      (fderiv ℝ (o.step side t 0 0) 0 (shape c z))) := by
  let g (z : Seed S U) := ((z.2.1, z.1.1), shape c z)
  let h (p : Pair × W) := (t, p.1.1, p.1.2, p.2)
  let f (p : Pair × W) := o.step side t p.1.1 p.1.2 p.2
  have ag : AnalyticAt ℝ g 0 :=
    ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_fst.comp analyticAt_fst)).prod
      ((shape c).analyticAt _)
  have g0 : g 0 = 0 := by dsimp only [g]; rw [(shape c).map_zero]; rfl
  have ah : AnalyticAt ℝ h 0 :=
    analyticAt_const.prod ((analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
  have reg := ah.continuousAt.eventually (r.regular ho side t)
  have af₀ := (r.at_zero ho side t).analytic.comp (f := h) (x := 0) ah
  have af : AnalyticAt ℝ f 0 := af₀
  have T := ag.continuousAt.tendsto
  rw [g0] at T
  refine ⟨?_, T.eventually reg, ?_⟩
  · rw [← g0] at af
    have k := (c.toContinuousLinearMap.analyticAt _).comp (af.comp ag)
    exact ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_fst)).prod
      (analyticAt_fst.comp k)).prod
      ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp k))
  · have h0 : ∀ᶠ s in 𝓝 0, f (s, 0) = 0 := by
      have T : Tendsto (fun s : Pair => (s, (0 : W))) (𝓝 0) (𝓝 0) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      exact (T.eventually reg).mono fun _ hh => hh.step_zero
    intro z
    have i := Dx.id 0 z
    have R := derivative_split af.differentiableAt h0 (z.2.1, z.1.1) (shape c z)
    have i' : Dx 0 z g (g z) := (i.snd.fst.prodMk i.fst.fst).prodMk (.clm ..)
    have k : Dx 0 z (fun x => f (g x)) _ := Dx.comp (by rw [g0]; exact R) i'
    have k := k.clm_comp c.toContinuousLinearMap
    exact ((i.fst.fst.const_mul _).prodMk k.fst).prodMk
      ((i.snd.fst.const_mul _).prodMk k.snd)

lemma Small.prod {A : S ≃L[ℝ] S} {B : U ≃L[ℝ] U} (hA : Small A) (hB : Small B) :
    Small (A.prodCongr B) := by
  refine lt_of_le_of_lt ?_ (max_lt hA hB)
  have nn := norm_nonneg A.toContinuousLinearMap
  have nn' := norm_nonneg B.toContinuousLinearMap
  refine opNorm_le_bound _ (nn.trans (le_max_left ..)) fun x => ?_
  exact max_le
    ((A.toContinuousLinearMap.le_opNorm _).trans <| mul_le_mul (le_max_left ..)
      (le_max_left ..) (norm_nonneg _) (nn.trans (le_max_left ..)))
    ((B.toContinuousLinearMap.le_opNorm _).trans <| mul_le_mul (le_max_right ..)
      (le_max_right ..) (norm_nonneg _) (nn'.trans (le_max_right ..)))

def scale (t : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (exp_pos t).ne')

lemma scale_apply (t x : ℝ) : scale t x = exp t * x := (mul_comm x _)

lemma scale_inv (t x : ℝ) : (scale t).symm x = exp (-t) * x := by
  rw [exp_neg]; exact (mul_comm x _)

lemma small_scale (ht : t < 0) : Small (scale t) := by
  refine lt_of_le_of_lt ?_ (exp_lt_one_iff.mpr ht)
  apply opNorm_le_bound _ (exp_pos t).le
  intro x
  change ‖scale t x‖ ≤ _
  rw [scale_apply, norm_mul, norm_of_nonneg (exp_pos _).le]

lemma small_inv (ht : 0 < t) : Small (scale t).symm := by
  have : (scale t).symm = scale (-t) :=
    ContinuousLinearEquiv.ext <| funext fun x => (scale_inv ..).trans (scale_apply ..).symm
  rw [this]
  exact small_scale (neg_lt_zero.mpr ht)

lemma Small.prod' {A : S ≃L[ℝ] S} {B : U ≃L[ℝ] U}
    (hA : Small A.symm) (hB : Small B.symm) : Small (A.prodCongr B).symm := by
  rw [ContinuousLinearEquiv.prodCongr_symm]
  exact hA.prod hB

/-- With the linearization block-diagonal in modes. -/
lemma of_modes {side : Side}
    (r : RadialSpec) (ho : o.Good) (ht : 0 < t) {A : S ≃L[ℝ] S} {B : U ≃L[ℝ] U}
    (hA : Small A) (hB : Small B.symm)
    (diag : ∀ x, c (fderiv ℝ (o.step side t 0 0) 0 x) =
      (A (c x).1, B (c x).2)) :
    Hyper o side t c := by
  obtain ⟨ha, reg, h⟩ := linearize o ho side t c r
  refine ⟨ha, reg, ((scale t).symm.prodCongr A), ((scale (t + t)).prodCongr B),
      (small_inv ht).prod hA, (small_inv (add_pos ht ht)).prod' hB, Dx.hasFDerivAt fun z => ?_⟩
  refine (h z).congr ?_
  unfold seed
  rw [diag, code_shape]
  change ((down t * z.1.1, A z.1.2), exp t ^ 2 * z.2.1, B z.2.2) =
    (((scale t).symm z.1.1, A z.1.2), scale (t + t) z.2.1, B z.2.2)
  rw [scale_inv, scale_apply, exp_neg, down, exp_add, sq]

/-! ### The modes -/
open Hom

def decaying (t k : ℝ) := scale ((-μ k - 1 / 2) * t)
def growing (t k : ℝ) := scale ((μ k - 1 / 2) * t)

lemma small_decaying (ht : 0 < t) (k : ℝ) : Small (decaying t k) :=
  small_scale (mul_neg_of_neg_of_pos (sub_neg.mpr
    ((neg_nonpos.mpr (sqrt_nonneg _)).trans_lt (by norm_num))) ht)

lemma small_growing (ht : 0 < t) {k : ℝ} (hk : 0 < k) : Small (growing t k).symm :=
  small_inv (mul_pos (sub_pos.mpr (half_lt_μ hk)) ht)

lemma saddle_mode {s b k x y} (h : Transport s b k t x y) (hk : 0 < k) :
    saddle s b k y =
      (growing t k (saddle s b k x).1, decaying t k (saddle s b k x).2) := by
  rw [growing, decaying, scale_apply, scale_apply]
  exact h.saddle (lt_trans (by norm_num) hk)

def factor (t k : ℝ) : ℂ :=
  exp (-t / 2) • Complex.exp (↑(freq k * t) * Complex.I)

lemma factor_norm (t k) : ‖factor t k‖ = exp (-t / 2) := by
  rw [factor, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_of_nonneg (exp_pos _).le]

lemma factor_ne (t k) : factor t k ≠ 0 :=
  norm_pos_iff.mp (by rw [factor_norm]; exact exp_pos _)

def spiral (t k : ℝ) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ (factor_ne t k))).restrictScalars ℝ

lemma spiral_apply (t k x) : spiral t k x = factor t k * x := mul_comm x _

lemma small_spiral (ht : 0 < t) (k : ℝ) : Small (spiral t k) := by
  have h : -t / 2 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) zero_lt_two
  refine lt_of_le_of_lt ?_ (exp_lt_one_iff.mpr h)
  apply opNorm_le_bound _ (exp_pos _).le
  intro x
  change ‖spiral t k x‖ ≤ _
  rw [spiral_apply, norm_mul, factor_norm]

lemma spiral_mode {s b k x y} (h : Transport s b k t x y) (hk : k < -1 / 8) :
    center s b k y = spiral t k (center s b k x) := by
  rw [h.center hk, spiral_apply, factor, smul_mul_assoc]

public theorem l_dwell (r : RadialSpec) (ho : o.Lagrange) (ht : 0 < t) :
    Nonempty (LDwell o t) := by
  apply make ho.good ht
  refine of_modes r ho.good ht ((small_decaying ht o.k₂).prod (small_decaying ht o.k₁))
    ((small_growing ht ho.k₂_pos).prod' (small_growing ht ho.k₁_pos)) ?_
  intro x
  obtain ⟨a, b⟩ := r.linear ho.good .future t x
  rw [lchart_apply, lchart_apply, groups_apply, groups_apply, saddle_mode a ho.k₂_pos,
    saddle_mode b ho.k₁_pos]
  rfl

public theorem e_hyper (r : RadialSpec) (ho : Spiral o) (ht : 0 < t) (s : Side) :
    Hyper o s t (echart o s) := by
  refine of_modes r ho.good ht ((small_spiral ht o.k₂).prod (small_decaying ht o.k₁))
    (small_growing ht ho.k₁_pos) ?_
  intro x
  obtain ⟨a, b⟩ := r.linear ho.good s t x
  rw [echart_apply, echart_apply, spiral_mode a ho.k₂_lt, saddle_mode b ho.k₁_pos]
  rfl

public theorem e_dwell (r : RadialSpec) (ho : Spiral o) (ht : 0 < t) :
    Nonempty (EDwell o t) :=
  make ho.good ht (e_hyper r ho ht .future)

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
