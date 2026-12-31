module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# The slow-cutoff filter

`Slow` packages taking a positive infinitesimal, arbitrarily slowly.
It has a spill principle: internal tests true of all sufficiently small
positive standard numbers also hold eventually here. The filter admits
countable intersections and is nontrivial by countable saturation.
Thus one can use `filter_upwards` instead of repeated diagonal arguments.

The API does not require sets to contain full final intervals below
the standard cut.

Use explicit binder types `∀ᶠ (δ : Hy ℝ) in Slow, ...` to avoid
silent function comparisons. See also `SlowProbe`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

open Filter Set SmoothBranching.Ultra
open scoped Topology

set_option autoImplicit false

def Slow : Filter (Hy ℝ) :=
  countableGenerate {s | ∃ p : Hy (ℝ → Prop), (∀ᶠ x in 𝓝[>] (0 : ℝ), Ev (p x)) ∧
    ∀ δ : Hy ℝ, (∀ i : UIdx, @δ i ∈ Ioo 0 1) → Ev (p δ) → @δ ∈ s}
deriving CountableInterFilter

namespace Slow
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

theorem spill {p : Hy (ℝ → Prop)} (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), Ev (p x)) :
    ∀ᶠ (δ : Hy ℝ) in Slow, Ev (p δ) :=
  CountableGenerateSets.basic ⟨p, h, fun _ _ => id⟩

theorem range : ∀ᶠ (δ : Hy ℝ) in Slow, ∀ i : UIdx, @δ i ∈ Ioo 0 1 :=
  CountableGenerateSets.basic
    ⟨fun _ => True, Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => trivial)),
      fun _ hδ _ => hδ⟩

theorem pos : ∀ᶠ (δ : Hy ℝ) in Slow, Ev (0 < δ) :=
  range.mono fun _ h => Eventually.of_forall fun i => (h i).1

theorem tiny : ∀ᶠ (δ : Hy ℝ) in Slow, δ ≺ 1 := by
  have h (n : ℕ) : ∀ᶠ (δ : Hy ℝ) in Slow, Ev (δ < (1 : ℝ)/(n+1)) := by
    apply spill (p := fun x => x < (1 : ℝ)/(n+1))
    exact mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℝ) < 1/(n+1) by positivity))
      fun _ h => Eventually.of_forall fun _ => h.2
  filter_upwards [eventually_countable_forall.mpr h, pos] with δ hδ hpos
  rw [← little_one_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hδ n, hpos] with i h₁ h₂
  rw [abs_of_pos h₂, abs_one, mul_one]
  exact le_of_lt (lt_trans h₁ hn)

private theorem diagonal (p : Hy (ℕ → ℝ → Prop))
    (hp : ∀ k : ℕ, ∀ᶠ x in 𝓝[>] (0 : ℝ), Ev (p k x)) :
    ∃ δ : Hy ℝ, (∀ i : UIdx, @δ i ∈ Ioo 0 1) ∧ ∀ k : ℕ, Ev (p k δ) := by
  have hh (n : ℕ) : ∃ x : ℝ, x ∈ Ioo 0 1 ∧ Ev (∀ k ≤ n, p k x) := by
    refine Eventually.exists (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) ?_)
    exact ((eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => hp k).mono fun _ hx =>
      (eventually_all_finite (Set.finite_Iic n)).mpr hx
  choose x hx hp using hh

  obtain ⟨n, hinf, hn⟩ := overspill (fun n => ∀ k ≤ n, p k (x n)) hp
  refine ⟨x n, fun i => hx _, fun k => ?_⟩
  filter_upwards [near_atTop.mp hinf k, hn] with i h₁ h₂
  exact h₂ k h₁

instance : Slow.NeBot := by
  classical
  rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot]
  intro h
  obtain ⟨S, hS, hct, hempty⟩ := mem_countableGenerate_iff.mp h
  rcases S.eq_empty_or_nonempty with rfl|hne
  · have hf : (0 : Hy ℝ) ∈ ⋂₀ (∅ : Set (Set (Hy ℝ))) := by simp
    exact hempty hf
  obtain ⟨f, rfl⟩ := hct.exists_eq_range hne
  choose p hp h using fun k => hS (show f k ∈ _ from mem_range_self k)
  obtain ⟨δ, hδ, hd⟩ := diagonal (fun k => p k) hp
  exact hempty (a := @δ) (fun _ hs => by
    obtain ⟨k, rfl⟩ := hs
    exact h k δ hδ (hd k))

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Hy (Measure X)}

/-- Transfer major-envelope predicates with internal conclusions. -/
theorem spill_major (p : Hy (ℝ → X → ℝ → Prop))
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Major μ fun x A => Ev (p r x A)) :
    ∀ᶠ (δ : Hy ℝ) in Slow, Major μ fun x A => Ev (p δ x A) := by
  have H := spill (p := fun r => ∃ (s : X → Prop) (w : X → ℝ),
    (∀ᵐ x ∂μ, s x) ∧ Gauge.L1 μ w 1 ∧ ∀ x A, s x → 0 ≤ A → |w x| ≤ r⁻¹ * |A^2| → p r x A)
  refine (Eventually.mp (H ?_) ?_)
  · filter_upwards [h, eventually_mem_nhdsWithin] with r hr hr0
    obtain ⟨s, w, hs, hw, hp⟩ := hr
    rw [ev_exists]
    refine ⟨s, ev_exists.mpr ⟨w, ev_and.mpr ⟨hs, ev_and.mpr ⟨hw, ?_⟩⟩⟩⟩
    simp only [ev_forall, ev_imp]
    exact fun x A h₁ h₂ h₃ => hp x A h₁ h₂ ⟨r⁻¹, inv_pos.mpr hr0, h₃⟩
  · filter_upwards [pos, tiny] with δ hδ ht h
    simp only [ev_exists, ev_and, ev_forall, ev_imp] at h
    obtain ⟨s, w, hs, hw, hp⟩ := h
    refine ⟨s, w, hs, hw, fun x A h₁ h₂ h₃ => hp x A h₁ h₂ ?_⟩
    obtain ⟨C, hC, h₃⟩ := h₃
    have ht' := ht.little (inv_pos.mpr hC)
    filter_upwards [ht', hδ, h₃] with i ht' hδ h₃
    rw [abs_of_pos hδ, abs_one, mul_one] at ht'
    exact h₃.trans (mul_le_mul_of_nonneg_right ((le_inv_comm₀ hC hδ).mpr ht') (abs_nonneg _))

/-- For use with `spill`, `spill_major` or `spill_probe`. Condition true
internally for standard test radii (`test_std`) and interpreted at the slow
radius (`test_soft`). The radius cutoff can be disabled by setting x=1. -/
@[expose] def test (k : ℕ) (δ x f g : ℝ) : Prop :=
  δ * δ^k ≤ |x| → |f| ≤ δ * |δ^k * g|

theorem test_std (k : ℕ) {r : ℝ} (hr : 0 < r) {x f g : Hy ℝ}
    (h : 1 ≲ x → f ≺₀ g) :
    Ev (test k r x f g) := by
  apply ev_imp.mpr
  intro hx
  have hrk : 0 < r^k := by positivity
  have hf := h (by ugrow [hr, hrk, hx])
  ugrow [hr, hrk, hf]

theorem test_soft {k : ℕ} {δ x f g : Hy ℝ} (hδ : Ev (0 < δ)) (ht : δ ≺ 1)
    (h : Ev (test k δ x f g)) (hx : δ^k ≲ x) :
    f ≺₀ δ^k * g := by
  have hδk : Ev (0 < δ^k) := hδ.mono fun hr => pow_pos hr _
  have hf := (ev_imp.mp h) (by ugrow [hδ, hδk, ht, hx])
  ugrow [hδ, ht, hf]

theorem tiny_const (k : ℕ) {f g : Hy ℝ} (h : f ≺₀ g) :
    ∀ᶠ (δ : Hy ℝ) in Slow, f ≺₀ δ^k * g := by
  have H := spill (p := fun δ => test k δ 1 f g)
    (eventually_mem_nhdsWithin.mono fun _ hr => test_std k hr (fun _ => h))
  filter_upwards [H, range, pos, tiny] with δ hd hr hp ht
  apply test_soft hp ht hd
  refine .of_abs_le (Eventually.of_forall ?_)
  intro i
  rw [abs_of_pos (pow_pos (hr i).1 _), abs_one]
  exact pow_le_one₀ (hr i).1.le (hr i).2.le

end Slow

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
