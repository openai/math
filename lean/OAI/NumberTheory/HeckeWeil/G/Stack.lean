module
public import OAI.NumberTheory.HeckeWeil.G.Subweb
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Block calculus (stacks)
-/

open OAI.NumberTheory.HeckeWeil.AR Finset Filter
open scoped BigOperators Topology

lemma tendsto_avg {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α}
    {f : α → ι → ℝ} {y : ι → ℝ}
    (h : ∀ i, Tendsto (fun t => f t i) l (𝓝 (y i))) :
    Tendsto (fun t => 𝔼 i, f t i) l (𝓝 (𝔼 i, y i)) := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ fun i _ => h i).div_const _

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A B : F}
variable (I : Slots)

open Blocks Web

lemma stack_congr {x y : I → W A} (h : ∀ i, x i = y i) :
    stack I x = stack I y := congrArg (stack I) (funext h)

@[simp] lemma stack_zero : stack I (fun _ => (0 : W A)) = 0 := by simp [stack_const]
@[simp] lemma stack_zero' : stack I (0 : I → W A) = 0 := stack_zero I

lemma dist_sq_stack (x y : I → W A) :
    dist (stack I x) (stack I y) ^ 2 = 𝔼 i, dist (x i) (y i) ^ 2 := by
  rw [dist_stack, Fintype.expect_eq_sum_div_card]

@[simp] lemma stack_eq_iff (x y : I → W A) :
    stack I x = stack I y ↔ ∀ i, x i = y i := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_stack,
      expect_eq_zero_iff_of_nonneg (by intros; positivity)]
  simp

@[simp] lemma stack_le_iff (x y : I → W A) :
    stack I x ≤ stack I y ↔ ∀ i, x i ≤ y i := by
  rw [← inf_eq_left, ← stack_inf, stack_eq_iff]
  simp

lemma stack_mono {x y : I → W A} (h : ∀ i, x i ≤ y i) :
    stack I x ≤ stack I y := (stack_le_iff ..).mpr h

@[simp] lemma stack_anchor (r : ℝ) :
    stack I (fun _ => (anchor r : W A)) = anchor r := by
  simp [anchor, stack_shift]

lemma size_sq_stack (x : I → W A) :
    size (stack I x) ^ 2 = 𝔼 i, size (x i) ^ 2 := by
  simpa [size] using dist_sq_stack I x 0

lemma pair_stack (x y : I → W A) :
    pair (stack I x) (stack I y) = 𝔼 i, pair (x i) (y i) := by
  simp only [pair, size_sq_stack, dist_sq_stack, ← expect_div,
    expect_sub_distrib, expect_add_distrib]

lemma len_stack (x : I → W A) :
    len (stack I x) = 𝔼 i, len (x i) := by
  simpa using pair_stack I x (fun _ => anchor 1)

lemma dist_stack_eq (x y : I → W A) :
    dist (stack I x) (stack I y) = √(𝔼 i, dist (x i) (y i) ^ 2) := by
  rw [← dist_sq_stack, Real.sqrt_sq dist_nonneg]

lemma dist_stack_le {x y : I → W A} {r : ℝ} (h : ∀ i, dist (x i) (y i) ≤ r) :
    dist (stack I x) (stack I y) ≤ r := by
  inhabit I.idx
  apply le_of_sq_le_sq _ (dist_nonneg.trans (h default))
  rw [dist_sq_stack]
  exact expect_le univ_nonempty fun i _ => pow_le_pow_left₀ dist_nonneg (h i) _

@[fun_prop] lemma continuous_stack : Continuous (stack I (A := A) (W := W)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact dist_stack_le I fun i => dist_le_pi_dist x y i

lemma tendsto_stack {α : Type*} {l : Filter α} {x : α → I → W A} {y}
    (h : ∀ i, Tendsto (fun t => x t i) l (𝓝 (y i))) :
    Tendsto (fun t => stack I (x t)) l (𝓝 (stack I y)) :=
  ((continuous_stack I).tendsto y).comp (tendsto_pi_nhds.mpr h)

lemma stack_chord (x y : I → W A) (t : unitInterval) :
    stack I (fun i => chord (x i) (y i) t) = chord (stack I x) (stack I y) t := by
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg (unitInterval.nonneg _) dist_nonneg)
    simp [mul_pow, dist_sq_stack, dist_chord_left, ← mul_expect]
  · apply le_of_sq_le_sq _ (mul_nonneg (unitInterval.one_minus_nonneg _) dist_nonneg)
    simp [mul_pow, dist_sq_stack, dist_chord_right, ← mul_expect]

lemma stack_dil [Conic W] (x : I → W A) (s : ℝ) :
    stack I (fun i => dil s (x i)) = dil s (stack I x) := by
  refine radial_extends (fun s x i => dil s (x i))
    (by intros; funext; simp [dil_nonpos, *])
    (by intro _ h _; funext; simp [inv_dil_dil h])
    (stack I) ?_ s x
  intro t z
  simp only [← chord_zero_left, stack_chord, stack_zero]

lemma stack_cadd [Conic W] (x y : I → W A) :
    stack I (fun i => cadd (x i) (y i)) = cadd (stack I x) (stack I y) := by
  simp [cadd_eq, stack_dil, stack_chord]

lemma clip_stack (x : I → W A) (a b : ℝ) :
    clip (stack I x) a b = stack I (fun i => clip (x i) a b) := by
  simp [clip, stack_sup, stack_inf]

lemma inCap_stack {x : I → W A} {a b} (h : ∀ i, InCap a b (x i)) :
    InCap a b (stack I x) :=
  ⟨by simpa using stack_mono I fun i => (h i).1, by simpa using stack_mono I fun i => (h i).2⟩

lemma tight_stack {x : I → W A} (h : ∀ i, Tight (x i)) : Tight (stack I x) :=
  isClosed_tight.mem_of_tendsto (tendsto_stack I fun i => (h i).tendsto_clip)
    (Eventually.of_forall fun _ => by rw [← clip_stack]; exact (capped_clip ..).tight)

lemma coupling_stack (x x' : I → W A) (y y' : W B) :
    coupling (stack I x) (stack I x') y y' = 𝔼 i, coupling (x i) (x' i) y y' := by
  unfold coupling
  rw [← W.dist_act (F.assoc ..)]
  simp [stack_ten, dist_sq_stack, expect_sub_distrib]

section
omit [Copies F] [Blocks W]

lemma size_sq_dev (x : W A) : size (dev x) ^ 2 = size x ^ 2 - len x ^ 2 := by
  simpa [size] using dist_sq_dev x 0

lemma coupling_dev (x x' : W A) (hx : Center (dev x)) (hx' : Center (dev x'))
    (y y' : W B) :
    coupling x x' y y' = 2 * (len x - len x') * (len y - len y') := by
  rw [coupling, dist_sq_ten_dev hx hx']
  ring

lemma center_dev_iff (x : W A) :
    Center (dev x) ↔ coupling x 0 x 0 = 2 * len x * len x := by
  unfold Center coupling
  rw [← dev_ten, size_sq_dev, size_sq_dev, len_ten, ten_zero]
  unfold size
  constructor <;> intro h <;> linarith

lemma Center.dev_center {x : W A} (hx : Center x) : Center (G.dev x) := by rwa [hx.dev]

lemma center_iff_dev (x : W A) : Center x ↔ Center (dev x) ∧ len x = 0 :=
  ⟨fun h => ⟨h.dev_center, h.len_zero⟩, fun ⟨h, e⟩ => by simpa [dev, e] using h⟩
end

lemma center_dev_stack {x : I → W A} (h : ∀ i, Center (dev (x i))) :
    Center (dev (stack I x)) := by
  rw [center_dev_iff, ← stack_zero I, coupling_stack]
  rw [stack_zero]
  refine (expect_congr rfl fun i _ => coupling_dev _ 0 (h i) (by simp) _ _).trans ?_
  simp [len_stack, ← expect_mul, ← mul_expect]

lemma center_stack {x : I → W A} (h : ∀ i, Center (x i)) :
    Center (stack I x) :=
  (center_iff_dev _).mpr ⟨center_dev_stack I (fun i => (h i).dev_center),
    by simp [len_stack, fun i => (h i).len_zero]⟩

end OAI.NumberTheory.HeckeWeil.G
