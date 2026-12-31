module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Uniformizing asymptotic bounds; standard parts

Interface between ultrapower O-bounds and ordinary uniform bounds. In particular,
for a countably generated filter, big-O is pointwise big-O on the halo. The key
input is countable saturation from `Ultra.Base`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

public section

open Filter Asymptotics
open scoped Topology

variable {α : Type*} {l : Filter α}

/-- A bound on all near hyperpoints implies a uniform bound on a standard set.
Both functions and the side condition may vary internally. -/
theorem uniformizeBound_near [l.IsCountablyGenerated]
    (p : Hy (α → Prop)) (f g : Hy (α → ℝ))
    (h : ∀ x : Hy α, Near l x → Ev (p x) → f x ≲ g x) :
    ∃ C : ℝ, 0 < C ∧ ∃ s ∈ l, Ev (∀ x ∈ s, p x → |f x| ≤ C * |g x|) := by
  let q : Hy (ℕ → α → Prop) := fun n x => p x → |f x| ≤ (n + 1 : ℝ) * |g x|
  have hm : Ev (∀ x, Monotone fun n => q n x) := by
    filter_upwards with _
    intro x m n hmn hpx hp
    exact (hpx hp).trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hmn) 1) (abs_nonneg _))
  have hq (x : Hy α) (hx : Near l x) : ∃ n : ℕ, Ev (q n x) := by
    by_cases hp : Ev (p x)
    · obtain ⟨C, _, hC⟩ := h x hx hp
      obtain ⟨n, hn⟩ := exists_nat_gt C
      refine ⟨n, ?_⟩
      filter_upwards [hC] with _ hi
      exact fun _ => hi.trans (mul_le_mul_of_nonneg_right
        (le_trans hn.le (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _))
    · refine ⟨0, ?_⟩
      filter_upwards [ev_not.mpr hp] with _ hi
      exact fun h => (hi h).elim
  obtain ⟨n, hn⟩ := uniformize_near q hm hq
  exact ⟨n + 1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos, hn⟩

theorem uniformizeBound (p : Hy (α → Prop)) (f g : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (p x) → f x ≲ g x) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x, p x → |f x| ≤ C * |g x|) := by
  obtain ⟨C, hC, s, hs, H⟩ := uniformizeBound_near (l := ⊤) p f g (fun x _ => h x)
  obtain rfl := mem_top.mp hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with _ hi using fun x => hi x trivial

theorem isBigO_iff_bound [l.IsCountablyGenerated] {f g : α → ℝ} :
    f =O[l] g ↔ ∀ x : Hy α, Near l x → f x ≲ g x := by
  rw [isBigO_iff']
  constructor
  · rintro ⟨C, hC, H⟩ x hx
    exact ⟨C, hC, hx.ev H⟩
  · intro h
    obtain ⟨C, hC, s, hs, H⟩ := uniformizeBound_near (l := l) (fun _ => True) f g
      (fun x hx _ => h x hx)
    exact ⟨C, hC, mem_of_superset hs (fun x hx => ev_const.mp H x hx trivial)⟩

theorem isLittleO_iff_little [l.IsCountablyGenerated] {f g : α → ℝ} :
    f =o[l] g ↔ ∀ x : Hy α, Near l x → f x ≺₀ g x := by
  rw [isLittleO_iff]
  exact ⟨fun h _ hx _ hC => hx.ev (h hC),
    fun h _ hC => eventually_iff_near.mpr fun x hx => h x hx hC⟩

theorem near_zero_iff {x : Hy ℝ} : Near (𝓝 0) x ↔ x ≺ 1 := by
  rw [← little_one_iff, little_iff_isLittleO, isLittleO_one_iff]
  rfl

theorem near_nhds_iff [PseudoMetricSpace α] {x : Hy α} {a : α} :
    Near (𝓝 a) x ↔ dist x a ≺ 1 := by
  rw [← near_zero_iff]
  exact tendsto_iff_dist_tendsto_zero

theorem near_of_isCompact [TopologicalSpace α] {x : Hy α} {s : Set α}
    (hs : IsCompact s) (h : Ev (x ∈ s)) :
    ∃ a ∈ s, Near (𝓝 a) x :=
  isCompact_iff_ultrafilter_le_nhds.mp hs (ultra.map @x) (le_principal_iff.mpr h)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
