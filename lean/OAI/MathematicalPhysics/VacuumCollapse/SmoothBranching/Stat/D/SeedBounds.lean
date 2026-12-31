module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Troupe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice

/-!
# Some estimates on seeds

Includes setting an early small power in the construction by overspill
from estimates for seeds slow at scale 1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Troupe Filter
open scoped ContDiff

local notation "N" => Freq.N

/-! ## Slow regularity -/

section

private def closeup (p : ℝ) (u : Seed) (x : V 4) : Tensor :=
  fun y => u.1 (x + (rad x / p) • y)

private def test (n : ℝ) (u : Seed) (p : ℝ) (r : ℕ → ℝ) (k m : ℕ) : Prop :=
  let w := n ^ ((m:ℝ) + 1)⁻¹ * |n⁻¹|
  u.1 0 = 0 ∧
  (∀ x, x ≠ 0 → ContDiffAt ℝ k (closeup p u x) 0 ∧ |jnorm k (closeup p u x) 0| ≤ w) ∧
  (Gas.phaseGauge 1 k).ball u.2 (r k) ∧ |r k| ≤ w

variable [Freq]

private theorem test_iff (p : Hy ℝ) (u : Hy Seed) :
    CNice subpow p N⁻¹ u.1 ∧ LightCost subpow u.2 N⁻¹ ↔
      ∃ r : Hy (ℕ → ℝ), ∀ k m : ℕ, Ev (test N u p r k m) := by
  constructor
  · rintro ⟨h,g⟩
    choose r hr using g
    refine ⟨fun k => r k, fun k m =>
      ev_and.mpr ⟨h.zero, ev_and.mpr ⟨?_, ev_and.mpr ⟨(hr k).1,
        bound_subpow_iff.mp (hr k).2 m⟩⟩⟩⟩
    exact ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_and.mpr
      ⟨(h.at_pt hx k).cd, bound_subpow_iff.mp (h.at_pt hx k).bound m⟩
  · rintro ⟨r, hr⟩
    refine ⟨⟨(hr 0 0).mono fun h => h.1, ?_⟩, fun k =>
      ⟨r k, (hr k 0).mono fun h => h.2.2.1,
        bound_subpow_iff.mpr fun m => (hr k m).mono fun h => h.2.2.2⟩⟩
    intro x hx k
    constructor
    · filter_upwards [hr k 0, hx] with _ h hx using (h.2.1 x hx).1
    · refine bound_subpow_iff.mpr fun m => ?_
      filter_upwards [hr k m, hx] with _ h hx using (h.2.1 x hx).2

omit [Freq] in
private theorem all_le {n : ℕ} {p : Hy (ℕ → Prop)} (h : ∀ k ≤ n, Ev (p k)) :
    Ev (∀ k ≤ n, p k) := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    filter_upwards [ih fun _ h' => h _ (Nat.le_succ_of_le h'), h (n+1) le_rfl] with _ h h' k hk
    rcases hk.eq_or_lt with rfl|hk
    · exact h'
    · exact h _ (Nat.le_of_lt_succ hk)

/-- Transfer any internal assertion about sufficiently slow seeds to a
small-power frequency threshold. -/
theorem choose_slow (P : Hy (Seed → Prop))
    (h : ∀ u : Hy Seed, CNice subpow 1 N⁻¹ u.1 → LightCost subpow u.2 N⁻¹ → Ev (P u)) :
    ∃ a : ℝ, 0 < a ∧
      ∀ ag : ℝ, ag ≤ a → ∀ u : Hy Seed,
        CNice subpow (N ^ ag) N⁻¹ u.1 → LightCost subpow u.2 N⁻¹ → Ev (P u) := by
  by_contra! hn
  let T : Hy (ℕ → Seed × ℝ × (ℕ → ℝ) → Prop) := fun m y =>
    (¬ P y.1) ∧ 0 < y.2.1 ∧ |y.2.1| ≤ N ^ ((m:ℝ)+1)⁻¹ ∧
    ∀ k ≤ m, ∀ i ≤ m, test N y.1 y.2.1 y.2.2 k i
  have sat_hyp (n : ℕ) : Ev (∃ y, ∀ m ≤ n, T m y) := by
    obtain ⟨ag, ha, u, hu, hl, hf⟩ := hn ((n:ℝ)+1)⁻¹ (by positivity)
    obtain ⟨r, hr⟩ := (test_iff _ _).mp ⟨hu, hl⟩
    refine ev_exists.mpr ⟨(u, N ^ ag, r), all_le fun m hm =>
      ev_and.mpr ⟨ev_not.mpr hf, ev_and.mpr ⟨Freq.huge.rpow_pos _, ev_and.mpr ⟨?_,
        all_le fun _ _ => all_le fun _ _ => hr _ _⟩⟩⟩⟩
    filter_upwards [Freq.huge.one_lt, Freq.huge.rpow_pos ag] with _ h1 h2
    rw [abs_of_pos h2]
    exact Real.rpow_le_rpow_of_exponent_le h1.le
      (ha.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hm 1)))
  obtain ⟨y, hy⟩ := sat T sat_hyp
  have hp : y.2.1 ≲ₛ 1 := bound_subpow_iff.mpr fun m =>
    (hy m).mono fun h => by rw [abs_one, mul_one]; exact h.2.2.1
  obtain ⟨hm, hl⟩ := (test_iff y.2.1 y.1).mpr ⟨y.2.2, fun k i =>
    (hy (max k i)).mono fun h => h.2.2.2 _ (le_max_left ..) _ (le_max_right ..)⟩
  exact ev_not.mp ((hy 0).mono fun h => h.1)
    (h y.1 (hm.mono_freq ((hy 0).mono fun h => h.2.1.ne') hp) hl)

end

section

variable [Freq] {δ ag : ℝ} {u v : Hy Seed}

/-- Small at scale 1 with amplitude `N⁻¹`. -/
structure SoftSeed (u : Hy Seed) : Prop where
  metric : CNice subpow 1 N⁻¹ u.1
  launch : LightCost subpow u.2 N⁻¹

theorem SoftSeed.zero : SoftSeed 0 := ⟨.null, .zero⟩

theorem SoftSeed.metric_base (h : SoftSeed u) :
    CNice sharp 1 1 u.1 :=
  ⟨h.metric.zero, fun _ hx k =>
    ⟨(h.metric.at_pt hx k).cd, by fgrow [(h.metric.at_pt hx k).bound, Freq.large]⟩⟩

private theorem cheap {F : Hy Launch} {A : Hy ℝ}
    (h : LightCost subpow F A) (hA : A ≺ₛ 1) : LightCost sharp F 1 := by
  intro k
  obtain ⟨r, h, hr⟩ := h k
  exact ⟨r, h, by fgrow [hr, hA]⟩

theorem SoftSeed.launch_base (h : SoftSeed u) :
    LightCost sharp u.2 1 :=
  cheap h.launch (by fgrow [Freq.large])

theorem fee_radius (hd : 0 < δ) : radius N δ ≺ₛ N⁻¹ := by
  dgrow [freq_large hd, freq_hints]

namespace Troupe

theorem Small.launch_base (h : Small δ u) (hd : 0 < δ) :
    LightCost sharp u.2 1 :=
  cheap h.launch (by fgrow [fee_radius hd, Freq.large])

theorem Small.zero : Small δ 0 := ⟨.null, .zero⟩

theorem Slow.zero : Slow ag δ 0 := ⟨.zero, .null⟩

theorem Strong.zero : Strong δ 0 := by
  refine ⟨.zero, fun i => ?_⟩
  change CSlice subpow (Cyl.rpd i (0 : Tensor)) _
  simp only [Cyl.rpd_zero]
  exact .zero

theorem Batch.zero {T : Hy Type} : Batch (T := T) δ 0 := by
  refine ⟨fun _ => .zero, 0, .of_forall ?_, fun _ _ _ => ⟨?_, .zero⟩⟩
  · intro _ _
    exact (map_zero (Parts.w N)).symm
  · exact .null

theorem Small.add (h : Small δ u) (h' : Small δ v) : Small δ (u + v) :=
  ⟨h.metric.add h'.metric, h.launch.add h'.launch⟩

theorem Small.smul {r : Hy ℝ} (h : Small δ u) (hr : r ≲ₛ 1) :
    Small δ (r • u) :=
  ⟨(h.metric.const_smul hr).mono (by fgrow []), (h.launch.smul hr).trans (by fgrow [])⟩

end Troupe

theorem choose_seed (P : Hy (Seed → Prop)) (h : ∀ u : Hy Seed, SoftSeed u → Ev (P u)) :
    ∃ a : ℝ, 0 < a ∧
      ∀ ag : ℝ, ag ≤ a → ∀ δ : ℝ, 0 < δ → ∀ u : Hy Seed, Slow ag δ u → Ev (P u) := by
  obtain ⟨a, ha, hp⟩ := choose_slow P fun _ hm hl => h _ ⟨hm, hl⟩
  exact ⟨a, ha, fun _ hg _ hd _ hu =>
    hp _ hg _ (hu.metric_slow.mono (fee_radius hd).bound)
      (hu.launch.trans (fee_radius hd).bound)⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
