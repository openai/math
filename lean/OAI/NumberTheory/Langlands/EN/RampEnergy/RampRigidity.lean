module

public import OAI.NumberTheory.Langlands.Ramp.Ramp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A rigidity lemma for ramps

For identifying the metric from translated meets (EN2). If the
squared-speed excess over mean squared displacement satisfies
the hypotheses below, it's zero on bounded ramps.

* Vertical translation invariance comes from the longitude axiom.
* Sorting with a constant gives nonnegativity by iteration.
* For the upper bound, use sorting and gluing on an overlap region.
  On a small multiple of the ramp, there is room for the gluing ramp to
  look like a jump; yields the result without needing a closure on
  measurable functions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN
open Ramp Filter MeasureTheory Topology

public structure RampEnergy (μ : Measure ℝ) (E : Ramp → ℝ) : Prop where
  zero : E 0 = 0
  add (f) (a : ℝ) : E (Ramp.add f a) = E f
  scale (f) {s : ℝ} : 0 ≤ s → s ≤ 1 → E (mix 0 f s) = s ^ 2 * E f
  sort (f g) : E (f ⊔ g) + E (f ⊓ g) ≤ E f + E g
  lower {f : Ramp} {a : ℝ} :
    0 ≤ f → f ≤ const a → -E f ≤ μ.real Set.univ * a ^ 2
  upper {f : Ramp} {a : ℝ} :
    0 ≤ f → f ≤ const a → E f ≤ ∫ x, f x * (a - f x) ∂μ

namespace RampEnergy

private def Bound (F : Ramp → ℝ) (C : ℝ) :=
  ∀ ⦃f : Ramp⦄ ⦃a⦄, 0 ≤ f → f ≤ const a → F f ≤ C * a ^ 2

private theorem improve {F : Ramp → ℝ} (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    {C₀} (init : Bound F C₀) (step : ∀ {C}, Bound F C → Bound F (C*r)) :
    Bound F 0 := by
  have all (n : ℕ) : Bound F (C₀ * r ^ n) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact step ih
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C₀
  rw [mul_zero] at t
  intro f a h₁ h₂
  exact ge_of_tendsto' (t.mul_const _) fun n => all n h₁ h₂

private theorem shift {f : Ramp} {b a d : ℝ} (h : const b ≤ f) (k : f ≤ const a)
    (le : a - b ≤ d) :
    0 ≤ f.add (-b) ∧ f.add (-b) ≤ const d := by
  constructor
  · intro x; have hx : b ≤ f x := h x
    change 0 ≤ f x + -b; linarith
  · intro x; have hx : f x ≤ a := k x
    change f x + -b ≤ d; linarith

variable {μ : Measure ℝ} {E : Ramp → ℝ} (H : RampEnergy μ E)

include H

private theorem lower_step {C} (b : Bound (fun f => -E f) C) :
    Bound (fun f => -E f) (C*(1/2)) := by
  intro f a h k
  have ha : 0 ≤ a := (h.trans k) 0
  let g := const (a/2)
  have h0 : 0 ≤ g := fun _ => div_nonneg ha (by norm_num)
  have kg : g ≤ const a := fun _ => half_le_self ha
  have e : E g = 0 := by
    rw [show g = (0 : Ramp).add (a/2) by ext; simp [g], H.add, H.zero]
  have l := b (le_inf h h0) inf_le_right
  obtain ⟨hl, hu⟩ := shift (b := a/2) (d := a/2) le_sup_right (sup_le k kg) (by linarith)
  have r := b hl hu
  dsimp only at l r ⊢
  rw [H.add] at r
  linarith [H.sort f g]

private theorem nonneg {f a} (h : 0 ≤ f) (k : f ≤ const a) : 0 ≤ E f := by
  have b : Bound (fun f => -E f) 0 :=
    improve (1/2) (by norm_num) (by norm_num) (fun _ _ => H.lower) H.lower_step
  simpa using b h k

variable [IsFiniteMeasure μ]

private theorem upper_init : Bound E (μ.real Set.univ) := by
  intro f a h k
  refine (H.upper h k).trans ?_
  rw [← smul_eq_mul, ← integral_const]
  apply integral_mono_of_nonneg _ (integrable_const _)
  · exact Eventually.of_forall fun x => by
      have l : 0 ≤ f x := h x
      have u : f x ≤ a := k x
      change f x * (a - f x) ≤ _
      nlinarith
  · exact Eventually.of_forall fun x => mul_nonneg (h x) (sub_nonneg.mpr (k x))

omit H

/-- Ramp for gluing the low- and high-range clips of s f. -/
private def jump (f : Ramp) (a s : ℝ) : Ramp :=
  const (s*a) ⊓ (f.add (-(a/3)) ⊔ 0)

private theorem jump_bounds (f : Ramp) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    0 ≤ jump f a s ∧ jump f a s ≤ const (s*a) :=
  ⟨le_inf (fun _ => mul_nonneg hs ha) le_sup_right, inf_le_left⟩

private theorem jump_lim (f : Ramp) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun s => (∫ x, jump f a s x * (s*a - jump f a s x) ∂μ) / s ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  simp_rw [← integral_div]
  conv_rhs => rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => a ^ 2)
    (Eventually.of_forall fun s => ?_) ?_ (integrable_const _) (Eventually.of_forall fun x => ?_)
  · exact (((jump f a s).continuous.mul
      (continuous_const.sub (jump f a s).continuous)).div_const _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine Eventually.of_forall fun x => ?_
    have l : 0 ≤ jump f a s x := (jump_bounds f ha hs.le).1 x
    have u : jump f a s x ≤ s*a := (jump_bounds f ha hs.le).2 x
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg l (sub_nonneg.mpr u))
          (sq_nonneg s)), div_le_iff₀ (by positivity)]
    calc
      _ ≤ (s*a) * (s*a) := by gcongr; linarith
      _ = _ := by ring
  · refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt (f x) (a/3) with hx|hx
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have e : jump f a s x = 0 := by
        change min (s*a) (max (f x + -(a/3)) 0) = 0
        rw [max_eq_right (by linarith), min_eq_right (by positivity)]
      simp [e]
    · have hz : (0 : ℝ) * a < f x - a/3 := by linarith
      filter_upwards [(tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        (tendsto_id.mul_const a)).eventually (gt_mem_nhds hz)] with s hs
      have e : jump f a s x = s*a :=
        min_eq_left (le_sup_of_le_left hs.le)
      simp [e]

private theorem glue {f : Ramp} {a s : ℝ} (h : 0 ≤ f) (k : f ≤ const a)
    (hs : 0 ≤ s) (hs' : s ≤ 1/3) :
    let v := mix 0 f s
    (v ⊓ const (2*(s*a)/3)) ⊔ ((v ⊔ const (s*a/3)) ⊓ jump f a s) = v := by
  dsimp only
  ext x
  simp only [sup_apply, inf_apply, const_apply, jump, add_apply, zero_apply,
    mix_apply _ _ hs (by linarith), mul_zero, zero_add]
  have hl : 0 ≤ f x := h x
  have hu : f x ≤ a := k x
  have u := mul_le_mul_of_nonneg_left hu hs
  apply le_antisymm
  · refine max_le (min_le_left ..) ?_
    rcases le_total (f x) (a/3) with lo|hi
    · exact inf_le_of_right_le (inf_le_of_right_le <|
        max_le ((show f x + -(a/3) ≤ 0 by linarith).trans (by positivity)) (by positivity))
    · exact inf_le_of_left_le (max_le le_rfl (by nlinarith))
  · rcases le_total (f x) (2*a/3) with lo|hi
    · exact le_sup_of_le_left (le_min le_rfl (by nlinarith))
    · refine le_sup_of_le_right (le_min (le_max_left ..) (le_min u (le_sup_of_le_left ?_)))
      nlinarith

include H

private theorem upper_step {C} (b : Bound E C) :
    Bound E (C * (8/9)) := by
  intro f a h k
  have ha : 0 ≤ a := (h.trans k) 0
  rw [← sub_nonpos]
  refine ge_of_tendsto (jump_lim (μ := μ) f ha) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))] with
    s (hs : 0 < s) (hs' : s < 1/3)
  rw [le_div_iff₀ (by positivity)]
  let v := mix 0 f s
  have pos := mul_nonneg hs.le ha
  have hv : 0 ≤ v := by
    intro x
    simp only [v, mix_apply _ _ hs.le (by linarith), zero_apply, mul_zero, zero_add]
    exact mul_nonneg hs.le (h x)
  have kv : v ≤ const (s*a) := by
    intro x
    simp only [v, mix_apply _ _ hs.le (by linarith), zero_apply, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (k x) hs.le
  let p := v ⊓ const (2*(s*a)/3)
  let q := v ⊔ const (s*a/3)
  have hp : 0 ≤ p := le_inf hv (fun _ => by simpa using (by positivity : 0 ≤ 2*(s*a)/3))
  have kp : p ≤ const (s*a) := inf_le_of_left_le kv
  have hq : 0 ≤ q := le_sup_of_le_left hv
  have kq : q ≤ const (s*a) := sup_le kv (fun _ => show s*a/3 ≤ s*a by linarith)
  have lo : E p ≤ C * (2*(s*a)/3)^2 := b hp inf_le_right
  have hi : E q ≤ C * (2*(s*a)/3)^2 := by
    obtain ⟨hl, hu⟩ := shift (b := s*a/3) (d := 2*(s*a)/3) le_sup_right kq (by linarith)
    rw [← H.add q (-(s*a/3))]
    exact b hl hu
  obtain ⟨hj, kj⟩ := jump_bounds f ha hs.le
  have e : p ⊔ (q ⊓ jump f a s) = mix 0 f s := glue h k hs.le hs'.le
  have left := H.sort p (q ⊓ jump f a s)
  rw [e, H.scale _ hs.le (by linarith)] at left
  have right := H.sort q (jump f a s)
  linarith [H.nonneg (le_inf hp (le_inf hq hj)) (inf_le_of_left_le kp),
    H.nonneg (le_sup_of_le_left hq) (sup_le kq kj), H.upper hj kj]

public theorem eq_zero {f : Ramp} {a b : ℝ} (h : const a ≤ f) (k : f ≤ const b) :
    E f = 0 := by
  obtain ⟨hl, hu⟩ := shift h k le_rfl
  rw [← H.add f (-a)]
  refine le_antisymm ?_ (H.nonneg hl hu)
  have t := improve (8/9) (by norm_num) (by norm_num) H.upper_init H.upper_step
  simpa using t hl hu

end RampEnergy
end OAI.NumberTheory.Langlands.EN
