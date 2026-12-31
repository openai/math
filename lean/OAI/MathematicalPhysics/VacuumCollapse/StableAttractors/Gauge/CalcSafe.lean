module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Safe points

In smooth estimates one often needs the argument of a (fixed) smooth function
to lie in a compact part of the domain. Here we allow a *very slowly varying*
choice among countably many compact subsets. Such safe arguments have controlled
size even after arbitrary fixed continuous operations, e.g., all derivatives.

Safety in an open set is stable under infinitesimal perturbations (relative
to G), assuming local compactness.

For `ordinary`, safe membership reduces to membership in a fixed compact
part: a slow index is eventually constant (it's bounded and we work along
an ultrafilter). For a subpower gauge `K.g`, the extra flexibility matters:
our special choice of ultrafilter `curU` gives slow unbounded indices when
K is the carrier frequency (see `Ep.slow_bd` in `Epoch.Carrier`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

/-- A natural number which stays limited w.r.t. G even after application of
an arbitrary fixed function. -/
def Slow (G : Gauge) (n : ℋ ℕ) : Prop :=
  ∀ f : ℕ → ℝ, G.Dom (f n) 1

/-- Membership in a slowly varying compact part of s. -/
def Safe {X : Type*} [TopologicalSpace X] (G : Gauge) (s : Set X) (x : ℋ X) : Prop :=
  ∃ n : ℋ ℕ, G.Slow n ∧ ∃ k : ℕ → Set X, (∀ i, IsCompact (k i) ∧ k i ⊆ s) ∧ Ev (x ∈ k n)

variable {G : Gauge} {m n : ℋ ℕ} {X Y : Type*}
open Set

namespace Slow

theorem const (n : ℕ) : G.Slow n := fun _ => Dom.const _

theorem congr (h : G.Slow m) (he : Ev (m = n)) : G.Slow n :=
  fun f => (h f).congr (he.mono fun h => congrArg f h)

theorem map (h : G.Slow n) (f : ℕ → ℕ) : G.Slow (f n) :=
  fun g => h (g ∘ f)

theorem smaller (h : G.Slow n) (he : Ev (m ≤ n)) : G.Slow m := by
  intro f
  have : ∀ i, ∃ C, ∀ j ≤ i, ‖f j‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := ((Set.finite_Iic i).image fun j => ‖f j‖).bddAbove
    exact ⟨C, fun j hj => hC ⟨j, hj, rfl⟩⟩
  choose C hC using this
  exact (h C).mono_left (he.mono fun he => (hC _ _ he).trans (le_abs_self _))

theorem max (hm : G.Slow m) (hn : G.Slow n) : G.Slow (max m n) := by
  rcases Ev.or_iff.mp (Ev.all (le_total m n)) with h | h
  · exact hn.congr (h.mono fun h => (max_eq_right h).symm)
  · exact hm.congr (h.mono fun h => (max_eq_left h).symm)

theorem pair (hm : G.Slow m) (hn : G.Slow n) : G.Slow (Nat.pair m n) := by
  apply ((hm.max hn).map fun i => Nat.pair i i).smaller
  evt []
  have h1 : StrictMono (fun i => Nat.pair i n) := fun _ _ => Nat.pair_lt_pair_left _
  have h2 : StrictMono (Nat.pair (m ⊔ n)) := fun _ _ => Nat.pair_lt_pair_right _
  exact (h1.monotone (le_max_left ..)).trans (h2.monotone (le_max_right ..))

theorem safe [TopologicalSpace X] (h : G.Slow n) {s : Set X}
    {f : ℕ → X} (hf : ∀ i, f i ∈ s) : G.Safe s (f n) :=
  ⟨_, h, fun i => {f i}, fun i => ⟨isCompact_singleton, singleton_subset_iff.mpr (hf i)⟩,
    Ev.all (mem_singleton _)⟩

end Slow

namespace Safe
variable {s s' : Set X} {x x' : ℋ X} {t : Set Y} {y : ℋ Y}

section topo
variable [TopologicalSpace X] [TopologicalSpace Y]

theorem mem (h : G.Safe s x) : Ev (x ∈ s) :=
  let ⟨_, _, _, hk, h⟩ := h
  h.mono fun h => (hk _).2 h

theorem congr (h : G.Safe s x) (he : Ev (x = x')) : G.Safe s x' :=
  let ⟨_, hn, _, hk, h⟩ := h
  ⟨_, hn, _, hk, by evt [h, he]; exact he ▸ h⟩

theorem mono (h : G.Safe s x) (hs : s ⊆ s') : G.Safe s' x :=
  let ⟨_, hn, k, hk, h⟩ := h
  ⟨_, hn, k, fun i => ⟨(hk i).1, (hk i).2.trans hs⟩, h⟩

theorem univ (h : G.Safe s x) : G.Safe Set.univ x :=
  h.mono (subset_univ _)

theorem closed (h : G.Safe s x) (hs : IsClosed s') (he : Ev (x ∈ s')) : G.Safe (s ∩ s') x :=
  let ⟨_, hn, k, hk, h⟩ := h
  ⟨_, hn, fun i => k i ∩ s', fun i => ⟨(hk i).1.inter_right hs,
    inter_subset_inter (hk i).2 .rfl⟩, h.and he⟩

theorem of_compact (hs : IsCompact s) (he : Ev (x ∈ s)) : G.Safe s x :=
  ⟨_, Slow.const 0, fun _ => s, fun _ => ⟨hs, .rfl⟩, he⟩

theorem const {x : X} (hx : x ∈ s) : G.Safe s x :=
  (of_compact isCompact_singleton (Ev.all (mem_singleton x))).mono (singleton_subset_iff.mpr hx)

theorem map {f : X → Y} (h : G.Safe s x) (hf : ContinuousOn f s) (hm : MapsTo f s t) :
    G.Safe t (f x) :=
  let ⟨_, hn, k, hk, h⟩ := h
  ⟨_, hn, fun i => f '' k i, fun i => ⟨(hk i).1.image_of_continuousOn (hf.mono (hk i).2),
    image_subset_iff.mpr (fun _ hx => hm ((hk i).2 hx))⟩,
    h.mono fun hx => mem_image_of_mem _ hx⟩

theorem prod (hx : G.Safe s x) (hy : G.Safe t y) : G.Safe (s ×ˢ t) (x, y) := by
  obtain ⟨_, hm, k, hk, hx⟩ := hx
  obtain ⟨_, hn, l, hl, hy⟩ := hy
  refine ⟨_, hm.pair hn, fun i => k i.unpair.1 ×ˢ l i.unpair.2,
    fun i => ⟨(hk _).1.prod (hl _).1, prod_mono (hk _).2 (hl _).2⟩, ?_⟩
  evt [hx, hy]
  rw [Nat.unpair_pair]
  exact ⟨hx, hy⟩

end topo

theorem dom [SeminormedAddCommGroup X] (hx : G.Safe s x) : G.Dom x 1 := by
  obtain ⟨n, hn, k, hk, hx⟩ := hx
  choose C hC using fun i => (hk i).1.exists_bound_of_continuousOn continuousOn_id
  exact (hn C).mono_left (hx.mono fun hx => (hC n _ hx).trans (le_abs_self _))

theorem dom_of_continuousOn [TopologicalSpace X] [SeminormedAddCommGroup Y]
    (hx : G.Safe s x) {f : X → Y} (hf : ContinuousOn f s) : G.Dom (f x) 1 :=
  (hx.map hf (mapsTo_univ _ _)).dom

section metric
variable [PseudoMetricSpace X] [LocallyCompactSpace X]
open Metric

private theorem thicken (hs : IsOpen s) {k : Set X} (hk : IsCompact k) (hks : k ⊆ s) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (cthickening δ k) ∧ cthickening δ k ⊆ s := by
  obtain ⟨a, ha, ha'⟩ := hk.exists_cthickening_subset_open hs hks
  obtain ⟨b, hb, hb'⟩ := hk.exists_isCompact_cthickening
  exact ⟨min a b, lt_min ha hb,
    hb'.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right ..) k),
    (cthickening_mono (min_le_left ..) k).trans ha'⟩

theorem buffer (hx : G.Safe s x) (hs : IsOpen s) :
    ∃ r : ℋ ℝ, G.Safe (Ioi 0) r ∧ ∀ y : ℋ X, Ev (dist y x ≤ r) → G.Safe s y := by
  obtain ⟨n, hn, k, hk, hx⟩ := hx
  choose δ hp hc hsub using fun i => thicken hs (hk i).1 (hk i).2
  refine ⟨δ n, hn.safe hp, fun y hy => ⟨_, hn, _, fun i => ⟨hc i, hsub i⟩, ?_⟩⟩
  evt [hx, hy]
  exact closedBall_subset_cthickening hx _ hy

theorem dom_one_left {r : ℋ ℝ} (hr : G.Safe (Ioi 0) r) : G.Dom (1 : ℋ ℝ) r := by
  have h : G.Dom r⁻¹ 1 := hr.dom_of_continuousOn
    (continuousOn_id.inv₀ (fun _ h => (mem_Ioi.mp h).ne'))
  refine h.apply ?_
  evt [hr.mem] with hr
  rw [norm_one, abs_of_pos hr, inv_mul_cancel₀ (mem_Ioi.mp hr).ne']

theorem perturb (hx : G.Safe s x) (hs : IsOpen s) (he : ¬ G.Dom (1 : ℋ ℝ) (dist x' x)) :
    G.Safe s x' := by
  obtain ⟨r, hr, h⟩ := hx.buffer hs
  apply h
  by_contra hn
  apply he
  refine hr.dom_one_left.mono ?_
  evt [Ev.not_iff.mpr hn, hr.mem] with hn hr
  rw [abs_of_pos hr]
  exact (lt_of_not_ge hn).le.trans (le_abs_self _)

end metric

/-- A point whose norm is bounded by a safe real is safe in the whole
(proper) normed space. -/
theorem of_norm_le [SeminormedAddCommGroup X] [ProperSpace X] {r : ℋ ℝ} {s : Set ℝ}
    (hr : G.Safe s r) (hx : Ev (‖x‖ ≤ r)) : G.Safe Set.univ x := by
  obtain ⟨n, hn, k, hk, hr⟩ := hr
  choose C hC using fun i => (hk i).1.bddAbove
  refine ⟨_, hn, fun i => Metric.closedBall 0 (C i),
    fun _ => ⟨isCompact_closedBall .., subset_univ _⟩, ?_⟩
  evt [hx, hr]
  exact mem_closedBall_zero_iff.mpr (hx.trans (hC n hr))

end Safe

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
