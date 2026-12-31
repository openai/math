module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The four source rates

Numerical parameters and dilation conventions at the red source. See Za4.2,
[V] F1 and Hc4.1. We are in I and use chamber time; in particular forward
means towards the contracting physical scales.

Here `a : ℕ` fixes the *common* angular weight `common a = 1 / (a+1/2)`.
The two *actual* weights `α i` are close to it. By choice of the common
weight there are useful nonresonances: e.g. pure angular monomials of
degree `a` follow dilation strictly more slowly than the longitudinal
coordinate; those of degree `a+1` strictly faster.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

def common (a : ℕ) : ℝ := (a + 0.5 : ℝ)⁻¹

/-- Source rates: longitudinal, two angular, spin. -/
abbrev Rates := ℝ × V 2 × ℝ

namespace Rates

variable (r : Rates)

/-- Longitudinal rate (negative of the frequency rate). -/
def κ : ℝ := r.1

/-- Slow angular rates. -/
def b : V 2 := r.2.1

/-- Rotation rate of the components of a parallel screen vector. -/
def ω : ℝ := r.2.2

/-- Actual angular weights. -/
def α (i : Fin 2) : ℝ := r.b i / r.κ

/-- Mean of actual angular weights (written α with bar in Hc4.1,
as opposed to common angular weight). -/
def mean : ℝ := (r.α 0 + r.α 1) / 2

def s : ℝ := r.κ⁻¹ + 1 / 2
def m : ℝ := r.s - 1 / 2 - r.mean

def speed : V 3 := tx r.κ r.b

def weight : V 3 := tx 1 r.α

/-- Vector of dilation factors after a chamber time increment of `t`. -/
def dil (t : ℝ) : V 3 := fun i => Real.exp (t * r.speed i)

structure Valid (a : ℕ) : Prop where
  large : 100 ≤ a
  κ_pos : 0 < r.κ
  near (i : Fin 2) : |r.α i - common a| < common a ^ 3
  gap : common a ^ 3 / 4 < r.α 1 - r.α 0

lemma ext {r r' : Rates} (h : r.κ = r'.κ) (hb : r.b = r'.b) (hw : r.ω = r'.ω) : r = r' :=
  Prod.ext h (Prod.ext hb hw)

@[simp] lemma speed_zero : r.speed 0 = r.κ := rfl
@[simp] lemma speed_succ (i : Fin 2) : r.speed i.succ = r.b i := rfl
@[simp] lemma weight_zero : r.weight 0 = 1 := rfl
@[simp] lemma weight_succ (i : Fin 2) : r.weight i.succ = r.α i := rfl

lemma dil_pos (t : ℝ) (i : Fin 3) : 0 < r.dil t i := Real.exp_pos _
lemma dil_add (s t : ℝ) : r.dil (s + t) = r.dil s * r.dil t := by
  funext i
  simp [dil, add_mul, Real.exp_add]

lemma dil_zero : r.dil 0 = 1 := by funext i; simp [dil]

lemma dil_neg (t : ℝ) : r.dil (-t) = (r.dil t)⁻¹ := by
  funext i
  simp [dil, Real.exp_neg]

end Rates

lemma common_pos (a : ℕ) : 0 < common a := by
  unfold common
  positivity

lemma common_small {a : ℕ} (ha : 100 ≤ a) : common a < 0.01 := by
  have ha' : (100 : ℝ) ≤ a := by exact_mod_cast ha
  exact (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by norm_num; linarith)

lemma common_mul (a : ℕ) : common a * a = 1 - common a / 2 := by
  unfold common
  field_simp
  ring

lemma cube_common_small {a : ℕ} (ha : 100 ≤ a) : common a ^ 3 ≤ 0.01 * common a ^ 2 := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (common_small ha).le (sq_nonneg _)

lemma sq_common_small {a : ℕ} (ha : 100 ≤ a) : common a ^ 2 ≤ 0.01 * common a := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (common_small ha).le (common_pos _).le

namespace Rates.Valid

variable {r : Rates} {a : ℕ}

lemma κ_mul_α (h : r.Valid a) (i : Fin 2) : r.κ * r.α i = r.b i := by
  rw [Rates.α, mul_div_cancel₀ _ h.κ_pos.ne']

lemma κ_mul_weight (h : r.Valid a) (i : Fin 3) : r.κ * r.weight i = r.speed i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [h.κ_mul_α]

lemma κ_mul_m (h : r.Valid a) : r.κ * r.m = 1 - (r.b 0 + r.b 1) / 2 := by
  rw [Rates.m, Rates.s, add_sub_cancel_right, mul_sub, mul_inv_cancel₀ h.κ_pos.ne',
    Rates.mean, ← mul_div_assoc, mul_add, h.κ_mul_α, h.κ_mul_α]

lemma α_lower (h : r.Valid a) (i : Fin 2) : common a - common a ^ 3 < r.α i := by
  linarith only [(abs_lt.mp (h.near i)).1]

lemma α_upper (h : r.Valid a) (i : Fin 2) : r.α i < common a + common a ^ 3 := by
  linarith only [(abs_lt.mp (h.near i)).2]

lemma α_lower' (h : r.Valid a) (i : Fin 2) : 0.999 * common a < r.α i := by
  linarith only [h.α_lower i, cube_common_small h.large, sq_common_small h.large,
    common_pos a]

lemma α_upper' (h : r.Valid a) (i : Fin 2) : r.α i < 1.001 * common a := by
  linarith only [h.α_upper i, cube_common_small h.large, sq_common_small h.large,
    common_pos a]

lemma α_small (h : r.Valid a) (i : Fin 2) : r.α i < 0.011 := by
  linarith only [h.α_upper' i, common_small h.large]

lemma α_pos (h : r.Valid a) (i : Fin 2) : 0 < r.α i :=
  (mul_pos (by norm_num) (common_pos a)).trans (h.α_lower' i)

lemma b_pos (h : r.Valid a) (i : Fin 2) : 0 < r.b i :=
  h.κ_mul_α i ▸ mul_pos h.κ_pos (h.α_pos i)

lemma speed_pos (h : r.Valid a) (i : Fin 3) : 0 < r.speed i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h.κ_pos
  · exact h.b_pos j

lemma weight_pos (h : r.Valid a) (i : Fin 3) : 0 < r.weight i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact zero_lt_one
  · exact h.α_pos j

lemma α_lt (h : r.Valid a) : r.α 0 < r.α 1 :=
  sub_pos.mp ((div_pos (pow_pos (common_pos _) _) (by norm_num)).trans h.gap)

private lemma either : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

lemma α_min (h : r.Valid a) (i : Fin 2) : r.α 0 ≤ r.α i := by
  rcases either i with rfl | rfl
  · exact le_rfl
  · exact h.α_lt.le

lemma α_max (h : r.Valid a) (i : Fin 2) : r.α i ≤ r.α 1 := by
  rcases either i with rfl | rfl
  · exact h.α_lt.le
  · exact le_rfl

lemma α_injective (h : r.Valid a) : Function.Injective r.α := by
  intro i j e
  rcases either i with rfl | rfl <;>
    rcases either j with rfl | rfl
  · rfl
  · exact (h.α_lt.ne e).elim
  · exact (h.α_lt.ne e.symm).elim
  · rfl

lemma weight_min (h : r.Valid a) (i : Fin 3) : r.α 0 ≤ r.weight i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (h.α_small _).le.trans (by rw [weight_zero]; norm_num)
  · exact h.α_min j

lemma weight_le_one (h : r.Valid a) (i : Fin 3) : r.weight i ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_rfl
  · exact (h.α_small j).le.trans (by norm_num)

lemma α_dev (h : r.Valid a) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) :
    |r.α i * x - common a * x| ≤ 0.01 * common a := by
  rw [← sub_mul, abs_mul, abs_of_nonneg hx]
  refine (mul_le_mul (h.near i).le hxa hx (pow_nonneg (common_pos _).le _)).trans ?_
  rw [pow_succ, mul_assoc, common_mul]
  refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans (sq_common_small h.large)
  exact sub_le_self _ (half_pos (common_pos _)).le

lemma α_mul_a (h : r.Valid a) (i : Fin 2) :
    r.α i * a ≤ 1 - 0.49 * common a := by
  have e := (abs_le.mp (h.α_dev i (Nat.cast_nonneg _) le_rfl)).2
  rw [common_mul] at e
  linarith only [e]

lemma α_mul_a_add_one (h : r.Valid a) (i : Fin 2) :
    1 + 0.48 * common a < r.α i * (a + 1) := by
  have e := (abs_le.mp (h.α_dev i (Nat.cast_nonneg _) le_rfl)).1
  rw [common_mul] at e
  linarith only [e, h.α_lower' i, common_pos a]

lemma α_mul_lt (h : r.Valid a) (i j : Fin 2) {n m : ℕ} (hn : n ≤ a) (hnm : n < m) :
    r.α i * n < r.α j * m := by
  have hna : (n : ℝ) ≤ a := by exact_mod_cast hn
  have les : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left les (h.α_pos j).le)
  linarith only [(abs_le.mp (h.α_dev i (Nat.cast_nonneg n) hna)).2,
    (abs_le.mp (h.α_dev j (Nat.cast_nonneg n) hna)).1, h.α_lower' j, common_pos a]

end Rates.Valid

/-! Smooth dependence and persistence of the rate inequalities. -/

open scoped ContDiff
open Set Filter Topology

namespace Rates

variable {k : ℕ∞ω} {r : Rates}

lemma contDiff_κ : ContDiff ℝ k κ := contDiff_fst
lemma contDiff_b : ContDiff ℝ k b := contDiff_snd.fst
lemma contDiff_ω : ContDiff ℝ k Rates.ω := contDiff_snd.snd

lemma contDiff_speed : ContDiff ℝ k speed :=
  (txCLE 2).contDiff.comp (contDiff_κ.prodMk contDiff_b)

lemma contDiffAt_α (hr : r.κ ≠ 0) : ContDiffAt ℝ k α r :=
  contDiffAt_pi.mpr fun i =>
    ((contDiff_pi.mp contDiff_b) i).contDiffAt.div contDiff_κ.contDiffAt hr

lemma contDiffAt_s (hr : r.κ ≠ 0) : ContDiffAt ℝ k s r :=
  (contDiff_κ.contDiffAt.inv hr).add contDiffAt_const

lemma contDiffAt_mean (hr : r.κ ≠ 0) : ContDiffAt ℝ k mean r :=
  ((contDiffAt_pi.mp (contDiffAt_α hr) 0).add (contDiffAt_pi.mp (contDiffAt_α hr) 1)).div_const _

lemma contDiffAt_m (hr : r.κ ≠ 0) : ContDiffAt ℝ k m r :=
  ((contDiffAt_s hr).sub contDiffAt_const).sub (contDiffAt_mean hr)

lemma contDiffAt_weight (hr : r.κ ≠ 0) : ContDiffAt ℝ k weight r :=
  (txCLE 2).contDiff.comp_contDiffAt _ (contDiffAt_const.prodMk (contDiffAt_α hr))

lemma Valid.eventually {a : ℕ} (h : r.Valid a) : ∀ᶠ r' in 𝓝 r, r'.Valid a := by
  have hκ := (contDiff_κ (k := 0)).continuous.continuousAt (x := r)
  have ha := contDiffAt_pi.mp (contDiffAt_α (k := 0) h.κ_pos.ne')
  have hu i := ((ha i).continuousAt.sub continuousAt_const).abs.eventually
    (gt_mem_nhds (h.near i))
  filter_upwards [hκ.eventually (lt_mem_nhds h.κ_pos), eventually_all.mpr hu,
      ((ha 1).continuousAt.sub (ha 0).continuousAt).eventually (lt_mem_nhds h.gap)]
    with y h1 h2 h3
  exact ⟨h.large, h1, h2, h3⟩

lemma isOpen_valid (a : ℕ) : IsOpen {r : Rates | r.Valid a} :=
  isOpen_iff_mem_nhds.mpr (fun _ h => Valid.eventually h)

end Rates

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
