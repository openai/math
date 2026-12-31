module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Shadow
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Acute

/-!
Upgrade pair detection at the limit to detection at finite depth,
given pair propagation in the raw test.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Palace Marquetry Scale CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {T : Zoom A.E} {Y : Yard A p I} {D : ℝ≥0}
    {Δ X : Type} [AddCommGroup X] [Module T.target.R X]
    {m : Mooring T.target (Seam K) X}

variable (T Y)

def reaches (d) (y : (slots T Y d).Line .wood) : Prop :=
  y ∈ T.submodule fun n => (Y.q d).rawTest.goal (height p n)

def release (d) : (slots T Y (2*d)).Line .wood →ₗ[T.target.R] (slots T Y d).Line .wood :=
  T.lin fun n => (Y.q d).release (height p n)

def Beat (d : ℝ≥0) : Prop :=
  ∀ y, reaches T Y (2*d) y →
    ∀ i i', i ≠ i' →
      (slots T Y d).see i (release T Y d y) = 0 →
      (slots T Y d).see i' (release T Y d y) = 0 →
      (slots T Y (2*d)).see i y = 0

variable {T Y}

private lemma dark {g : Link m (slots T Y D) Δ} {β}
    (r : Report g β) (i z) :
    g.Dark i z ↔ ∀ j k, (slots T Y D).see i (β z j k) = 0 :=
  forall_congr' fun j => forall_congr' fun k => by
    rw [Tube.see_eq, LinearMap.comp_apply, r.equation]

variable {g : ∀ d, Link m (slots T Y d) Δ}
  {β : ∀ d, (Δ → X) → Δ → Bool → (slots T Y d).Line .wood}

lemma doubles
    (beat : ∀ᶠ d in atTop, Beat T Y d)
    (reports : ∀ᶠ d in atTop, Report (g d) (β d))
    (raw : ∀ᶠ d in atTop, ∀ z j k, reaches T Y d (β d z j k))
    (compat : ∀ d z j k, release T Y d (β (2*d) z j k) = β d z j k) :
    ∀ᶠ d in atTop, ∀ i i', i ≠ i' → ∀ z,
      (g d).Dark i z → (g d).Dark i' z → (g (2*d)).Dark i z := by
  have tend : Tendsto (fun d : ℝ≥0 => 2*d) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_mul_of_one_le_left bot_le one_le_two) tendsto_id
  filter_upwards [beat, reports, tend.eventually reports, tend.eventually raw]
    with d bd r s lands i i' ne z h h'
  refine (dark s i z).mpr fun j k => bd _ (lands z j k) i i' ne ?_ ?_
  · rw [compat]
    exact (dark r i z).mp h j k
  · rw [compat]
    exact (dark r i' z).mp h' j k

private lemma ghost (d i z) (h : (g d).Dark i z) : (g d).Ghost i z :=
  fun j k => ⟨(g d).via i _ j k, rfl, h j k⟩

lemma pair
    (step : ∀ᶠ d in atTop, ∀ i i', i ≠ i' → ∀ z,
      (g d).Dark i z → (g d).Dark i' z → (g (2*d)).Dark i z)
    (detect : ∀ i i', i ≠ i' → ∀ z,
      (∃ᶠ d in atTop, (g d).Ghost i z ∧ (g d).Ghost i' z) → z = 0) :
    ∀ᶠ d in atTop, ∀ i i', i ≠ i' → ∀ z,
      (g d).Dark i z → (g d).Dark i' z → z = 0 := by
  obtain ⟨l, step⟩ := eventually_atTop.mp step
  filter_upwards [eventually_ge_atTop l, eventually_gt_atTop 0]
    with d ge pos i i' ne z h h'
  have both (n : ℕ) : (g (2^n * d)).Dark i z ∧ (g (2^n * d)).Dark i' z := by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact ⟨h,h'⟩
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have lo : l ≤ 2^n * d := ge.trans (le_mul_of_one_le_left bot_le (one_le_pow₀ one_le_two))
      exact ⟨step _ lo i i' ne z ih.1 ih.2, step _ lo i' i ne.symm z ih.2 ih.1⟩
  have tend : Tendsto (fun n : ℕ => 2^n * d) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const pos
  refine detect i i' ne z fun q => ?_
  obtain ⟨n, hn⟩ := (tend.eventually q).exists
  exact hn ⟨ghost _ i z (both n).1, ghost _ i' z (both n).2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
