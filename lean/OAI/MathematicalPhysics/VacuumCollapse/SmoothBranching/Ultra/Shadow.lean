module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Levels
import Mathlib.Topology.Order.Compact

/-!
# The default budget of a level; standard parts

`Budget.level k` allows losses bounded by a level-k standard constant.
`NearAt k` tests standard sets of a filter.
`Budget.shadow k` casts bounded hyperreals down to level k (standard part).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

open Filter
open scoped Topology

variable {k : ℕ}

theorem std_nat_iff {n : Hy ℕ} :
    Std k n ↔ ∃ C : Hy ℝ, Std k C ∧ Ev (|(n : ℝ)| ≤ C) := by
  constructor
  · intro h
    exact ⟨|(n : ℝ)|, by ustd [h], .of_forall le_rfl⟩
  · rintro ⟨C, hC, h⟩
    apply (hC.map Nat.ceil).of_le
    filter_upwards [h] with _ h
    exact Nat.cast_le.mp ((le_abs_self _).trans (h.trans (Nat.le_ceil _)))

namespace Budget

variable {x y : Hy ℝ}

/-- The default budget for level `k`: allow multiplicative losses bounded by a
level-`k` standard constant. -/
def level (k : ℕ) : Budget where
  ok x := ∃ C : Hy ℝ, Std k C ∧ Ev (|x| ≤ C)
  const c := ⟨|c|, .const _, .of_forall le_rfl⟩
  down h := by
    rintro ⟨C, hC, hy⟩
    exact ⟨C, hC, (h.and hy).mono fun h => h.1.trans h.2⟩
  mul := by
    rintro x y ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
    refine ⟨C * D, by ustd [hC, hD], ?_⟩
    filter_upwards [hx, hy] with _ hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  proper := ⟨Nat.cast (fresh k), mt std_nat_iff.mpr not_std_fresh⟩

theorem level_mono : Monotone level :=
  fun _ _ h _ ⟨C, hC, hx⟩ => ⟨C, hC.mono h, hx⟩

theorem ok_level_iff :
    (level k).ok x ↔ ∃ C : Hy ℝ, Std k C ∧ Ev (|x| ≤ C) := .rfl

theorem ok_level (hx : Std k x) : (level k).ok x :=
  ⟨|x|, by ustd [hx], .of_forall le_rfl⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Std.level_bound (hx : Std k x) : x ≲[level k] 1 :=
  (bound_one _).mpr (ok_level hx)

theorem bound_level_iff :
    x ≲[level k] y ↔ ∃ C : Hy ℝ, Std k C ∧ Ev (0 < C) ∧ Ev (|x| ≤ C * |y|) := by
  constructor
  · rintro ⟨c, ⟨C, hC, h⟩, hp, hx⟩
    have hc : Ev (c ≤ C) := h.mono fun h => (le_abs_self _).trans h
    refine ⟨C, hC, (hp.and hc).mono (fun h => h.1.trans_le h.2), ?_⟩
    filter_upwards [hx, hc] with _ hx hc
    exact hx.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  · rintro ⟨C, hC, hp, h⟩
    exact ⟨C, ok_level hC, hp, h⟩

theorem strict_level_iff :
    x ≺[level k] y ↔
      ∀ ε : Hy ℝ, Std k ε → Ev (0 < ε) → Ev (|x| < ε * |y|) := by
  constructor
  · intro h ε he hp
    rw [← not_not (a := Ev _), ← ev_not]
    intro h'
    apply h
    refine ⟨ε⁻¹, ok_level (by ustd [he]), hp.mono inv_pos.mpr, ?_⟩
    filter_upwards [hp, h'] with _ hp h'
    exact (le_inv_mul_iff₀ hp).mpr (le_of_not_gt h')
  · intro h g
    obtain ⟨C, hC, hp, hx⟩ := bound_level_iff.mp g
    refine ev_not.mp ?_ hx
    filter_upwards [hp, h C⁻¹ (by ustd [hC]) (hp.mono inv_pos.mpr)] with _ hp h
    exact not_le.mpr ((lt_inv_mul_iff₀ hp).mp h)

theorem infinitesimal_level_iff :
    x ≺[level k] 1 ↔ ∀ ε : Hy ℝ, Std k ε → Ev (0 < ε) → Ev (|x| < ε) := by
  simp only [strict_level_iff, abs_one, mul_one]

theorem natCast_level_iff {n : Hy ℕ} : Nat.cast n ≲[level k] 1 ↔ Std k n := by
  rw [bound_one, ok_level_iff]
  exact std_nat_iff.symm

theorem level_pow {n : Hy ℕ} (hn : Std k n) :
    ∀ ⦃x : Hy ℝ⦄, x ≲[level k] 1 → x ^ n ≲[level k] 1 := by
  intro x
  rw [bound_one, bound_one]
  rintro ⟨C, hC, h⟩
  refine ⟨C ^ n, by ustd [hC, hn], ?_⟩
  filter_upwards [h] with _ h
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem level_zero : level 0 = base := by
  refine le_antisymm (fun x hx => ?_) (base_le _)
  obtain ⟨C, hC, hp, h⟩ := bound_level_iff.mp ((bound_one _).mpr hx)
  obtain ⟨c, hc⟩ := std_zero_iff.mp hC
  refine ⟨c, ev_const.mp ?_, ?_⟩
  · filter_upwards [hp, hc] with _ hp hc using hc ▸ hp
  · filter_upwards [h, hc] with _ h hc using hc ▸ h

end Budget

variable {α β : Type*} {l : Hy (Filter α)} {l' : Hy (Filter β)}
  {x : Hy α}

/-- Halo at level `k`: membership in every standard set of the filter. -/
def NearAt (k : ℕ) (l : Hy (Filter α)) (x : Hy α) : Prop :=
  ∀ s : Hy (Set α), Std k s → Ev (s ∈ l) → Ev (x ∈ s)

theorem NearAt.ev (hx : NearAt k l x) {p : Hy (α → Prop)}
    (hp : Std k p) (h : Ev (∀ᶠ a in l, p a)) : Ev (p x) :=
  hx _ hp h

theorem NearAt.map (hx : NearAt k l x) {f : Hy (α → β)}
    (hf : Std k f) (h : Ev (Tendsto f l l')) : NearAt k l' (f x) := by
  intro s hs hsl
  apply hx (f ⁻¹' s) (by ustd [hf, hs])
  filter_upwards [h, hsl] with _ h hsl using h hsl

theorem nearAt_iff (hl : Std k l) :
    NearAt k l x ↔ Ev ((distAt k x : Filter α) ≤ l) := by
  change NearAt k l x ↔ Ev (∀ s : Set α, s ∈ l → s ∈ distAt k x)
  rw [Std.ev_forall]
  · exact forall_congr' fun _ => forall_congr' fun hs => by rw [ev_imp, mem_distAt hs]
  · ustd [hl, std_distAt (x := x)]

theorem nearAt_zero_iff {l : Filter α} : NearAt 0 l x ↔ Near l x := by
  constructor
  · exact fun h s hs => h s (.const _) (.of_forall hs)
  · intro h s hs hsl
    obtain ⟨s₀, he⟩ := std_zero_iff.mp hs
    have hs₀ : s₀ ∈ l := ev_const.mp ((he.and hsl).mono fun h => h.1 ▸ h.2)
    have hx : Ev (x ∈ s₀) := h hs₀
    filter_upwards [he, hx] with _ he hx using he.symm ▸ hx

section Topological

variable [TopologicalSpace α] {a b : Hy α}

theorem nearAt_of_isCompact {s : Hy (Set α)} (hs : Std k s)
    (hc : Ev (IsCompact s)) (hx : Ev (x ∈ s)) :
    ∃ a : Hy α, Std k a ∧ Ev (a ∈ s) ∧ NearAt k (𝓝 a) x := by
  have h : Ev (∃ a ∈ s, (distAt k x : Filter α) ≤ 𝓝 a) := by
    filter_upwards [hc, (mem_distAt hs).mpr hx] with _ hc hd
    exact isCompact_iff_ultrafilter_le_nhds.mp hc _ (le_principal_iff.mpr hd)
  rw [Std.ev_exists] at h
  · obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, h.left, (nearAt_iff (ha.map nhds)).mpr h.right⟩
  · ustd [hs, std_distAt (x := x)]

theorem nearAt_unique [T2Space α] (ha : Std k a) (hb : Std k b)
    (h : NearAt k (𝓝 a) x) (h' : NearAt k (𝓝 b) x) : Ev (a = b) := by
  rw [nearAt_iff (ha.map nhds)] at h
  rw [nearAt_iff (hb.map nhds)] at h'
  filter_upwards [h, h'] with _ h h'
  exact tendsto_nhds_unique (tendsto_id'.mpr h) (tendsto_id'.mpr h')

end Topological

open Budget

theorem nearAt_nhds_iff [PseudoMetricSpace α] {a : Hy α} (ha : Std k a) :
    NearAt k (𝓝 a) x ↔ dist x a ≺[level k] 1 := by
  simp only [infinitesimal_level_iff, abs_of_nonneg dist_nonneg]
  constructor
  · intro h ε he hp
    exact h (Metric.ball a ε) (by ustd [ha, he]) (hp.mono fun hp => Metric.ball_mem_nhds _ hp)
  · intro h s hs hn
    simp only [Metric.mem_nhds_iff] at hn
    rw [Std.ev_exists] at hn
    · obtain ⟨ε, he, hn⟩ := hn
      filter_upwards [h ε he hn.left, hn] with _ he hn
      exact hn.2 he
    · ustd [ha, hs]

theorem nearAt_real_iff {x a : Hy ℝ} (ha : Std k a) :
    NearAt k (𝓝 a) x ↔ x - a ≺[level k] 1 := by
  simp only [nearAt_nhds_iff ha, infinitesimal_level_iff, Real.dist_eq, abs_abs]

namespace Budget

variable {x a : Hy ℝ}

theorem exists_shadow (h : x ≲[level k] 1) :
    ∃ a : Hy ℝ, Std k a ∧ x - a ≺[level k] 1 := by
  obtain ⟨C, hC, hx⟩ := (bound_one _).mp h
  obtain ⟨a, ha, _, h⟩ := nearAt_of_isCompact (x := x) (hC.map (fun c => Set.Icc (-c) c))
    (.of_forall fun [_i : UIdx] => isCompact_Icc) (hx.mono abs_le.mp)
  exact ⟨a, ha, (nearAt_real_iff ha).mp h⟩

/-- Standard part at level `k`. Specification in `shadow_near`; for a bounded
hyperreal only. -/
noncomputable def shadow (k : ℕ) (x : Hy ℝ) : Hy ℝ := lim (distAt k x)

theorem std_shadow : Std k (shadow k x) := by
  unfold shadow
  ustd [std_distAt (x := x)]

theorem shadow_eq (ha : Std k a) (h : x - a ≺[level k] 1) :
    Ev (shadow k x = a) := by
  rw [← nearAt_real_iff ha, nearAt_iff (ha.map nhds)] at h
  exact h.mono lim_eq

theorem shadow_near (h : x ≲[level k] 1) : x - shadow k x ≺[level k] 1 := by
  obtain ⟨a, ha, hx⟩ := exists_shadow h
  apply infinitesimal_level_iff.mpr
  intro ε he hp
  filter_upwards [infinitesimal_level_iff.mp hx ε he hp, shadow_eq ha hx] with _ hx h
  rwa [h]

end Budget

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
