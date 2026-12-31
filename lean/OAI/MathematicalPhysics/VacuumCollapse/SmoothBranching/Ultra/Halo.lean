module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Halo of a standard set

Bookkeeping for families of parameters in open charts. `Halo k s x` says that
`x` has level-`k` standard part in `s`. Smooth maps on `s` have bounded jets there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Filter Budget Topology
open scoped ContDiff

variable {k : ℕ}

/-- The standard part of `x` at level `k` exists and lies in `s`. -/
def Halo (k : ℕ) {E : Type*} [TopologicalSpace E] (s : Set E) (x : Hy E) : Prop :=
  ∃ a : Hy E, Std k a ∧ Ev (a ∈ s) ∧ NearAt k (𝓝 a) x

namespace Halo

variable {E F : Type*}

section Topological

variable [TopologicalSpace E] [TopologicalSpace F] {s s' : Set E} {x : Hy E}

theorem of_std (hx : Std k x) (hs : Ev (x ∈ s)) : Halo k s x :=
  ⟨x, hx, hs, fun _ _ h => h.mono mem_of_mem_nhds⟩

theorem const {a : E} (ha : a ∈ s) : Halo k s a :=
  of_std (.const _) (.of_forall ha)

theorem mono (hx : Halo k s x) (hs : s ⊆ s') : Halo k s' x := by
  obtain ⟨a, ha, hm, h⟩ := hx
  exact ⟨a, ha, hm.mono fun h => hs h, h⟩

theorem univ (hx : Halo k s x) : Halo k Set.univ x :=
  hx.mono (Set.subset_univ _)

theorem congr {y : Hy E} (hx : Halo k s x) (he : Ev (x = y)) : Halo k s y := by
  obtain ⟨a, ha, hm, h⟩ := hx
  refine ⟨a, ha, hm, fun t ht hn => ?_⟩
  filter_upwards [h t ht hn, he] with _ hx he using he ▸ hx

theorem lift_mem [T2Space E] (hx : Halo k s x) {a : Hy E}
    (ha : Std k a) (h : NearAt k (𝓝 a) x) : Ev (a ∈ s) := by
  obtain ⟨b, hb, hm, h'⟩ := hx
  filter_upwards [hm, nearAt_unique hb ha h' h] with _ hb he using he ▸ hb

theorem inter [T2Space E] (hx : Halo k s x) (hx' : Halo k s' x) : Halo k (s ∩ s') x := by
  obtain ⟨a, ha, hm, h⟩ := hx
  exact ⟨a, ha, hm.and (hx'.lift_mem ha h), h⟩

theorem ev (hx : Halo k s x) {p : E → Prop}
    (hp : ∀ y ∈ s, ∀ᶠ z in 𝓝 y, p z) : Ev (p x) := by
  obtain ⟨_, _, hm, h⟩ := hx
  exact h.ev (.const p) (hm.mono fun ha => hp _ ha)

theorem mem (hx : Halo k s x) (hs : IsOpen s) : Ev (x ∈ s) :=
  hx.ev fun _ h => hs.mem_nhds h

theorem of_compact_subset {t : Hy (Set E)}
    (ht : Std k t) (hc : Ev (IsCompact t)) (hs : Ev (t ⊆ s)) (hx : Ev (x ∈ t)) : Halo k s x := by
  obtain ⟨a, ha, hm, h⟩ := nearAt_of_isCompact ht hc hx
  exact ⟨a, ha, (hs.and hm).mono fun ha => ha.1 ha.2, h⟩

theorem of_isCompact (hs : IsCompact s) (hx : Ev (x ∈ s)) : Halo k s x :=
  nearAt_of_isCompact (.const _) (.of_forall fun [_i : UIdx] => hs) hx

theorem of_closed (hx : Halo k s x) (hs : IsClosed s') (hxs : Ev (x ∈ s')) :
    Halo k s' x := by
  obtain ⟨a, ha, -, h⟩ := hx
  refine ⟨a, ha, ?_, h⟩
  by_contra hn
  exact ev_not.mp (h (s'ᶜ) (.const _) ((ev_not.mpr hn).mono hs.isOpen_compl.mem_nhds)) hxs

theorem map {t : Set F} {f : E → F}
    (hx : Halo k s x) (hf : ∀ a ∈ s, ContinuousAt f a) (ht : Set.MapsTo f s t) :
    Halo k t (f x) := by
  obtain ⟨a, ha, hm, h⟩ := hx
  exact ⟨f a, ha.map _, hm.mono fun ha => ht ha, h.map (.const _) (hm.mono fun ha => hf _ ha)⟩

theorem preimage [T2Space F] {t : Set F} {f : E → F}
    (hx : Halo k s x) (hf : ∀ a ∈ s, ContinuousAt f a) (ht : Halo k t (f x)) :
    Halo k (f ⁻¹' t) x := by
  obtain ⟨a, ha, hm, h⟩ := hx
  exact ⟨a, ha, ht.lift_mem (ha.map f) (h.map (.const _) (hm.mono fun ha => hf _ ha)), h⟩

end Topological

section Metric

variable [PseudoMetricSpace E] [PseudoMetricSpace F] {s : Set E} {x : Hy E}

theorem prod {y : Hy F} {t : Set F} (hx : Halo k s x) (hy : Halo k t y) :
    Halo k (s ×ˢ t) (x, y) := by
  obtain ⟨a, ha, hma, hx⟩ := hx
  obtain ⟨b, hb, hmb, hy⟩ := hy
  have hab : Std k (a, b) := by ustd [ha, hb]
  refine ⟨(a, b), hab, hma.and hmb, (nearAt_nhds_iff hab).mpr ?_⟩
  rw [nearAt_nhds_iff ha] at hx
  rw [nearAt_nhds_iff hb] at hy
  simp only [infinitesimal_level_iff, abs_of_nonneg dist_nonneg] at hx hy ⊢
  intro ε he hp
  filter_upwards [hx ε he hp, hy ε he hp] with _ hx hy using max_lt hx hy

theorem perturb {y : Hy E} (hx : Halo k s x) (hd : dist y x ≺[level k] 1) : Halo k s y := by
  obtain ⟨a, ha, hm, hx⟩ := hx
  refine ⟨a, ha, hm, (nearAt_nhds_iff ha).mpr ?_⟩
  rw [nearAt_nhds_iff ha] at hx
  simp only [infinitesimal_level_iff, abs_of_nonneg dist_nonneg] at hx hd ⊢
  intro ε he hp
  have hs : Std k (ε / 2) := by ustd [he]
  have h : Ev (0 < ε / 2) := hp.mono (fun h => half_pos h)
  filter_upwards [hd _ hs h, hx _ hs h] with _ hd hx
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd hx).trans_eq (add_halves _))

end Metric

section Norm
open SmoothBranching.Extensions

variable [NormedAddCommGroup E] {s : Set E} {x : Hy E}

theorem perturb_norm {y : Hy E} (hx : Halo k s x) (hd : ‖y - x‖ ≺[level k] 1) : Halo k s y :=
  hx.perturb (by simpa only [dist_eq_norm] using hd)

theorem bound (hx : Halo k s x) : ‖x‖ ≲[level k] 1 := by
  obtain ⟨a, ha, -, hx⟩ := hx
  rw [nearAt_nhds_iff ha] at hx
  simp only [dist_eq_norm] at hx
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_add_norm_sub' ..))) ((ha.map norm).level_bound.add hx.bound)

theorem univ_of_norm [ProperSpace E] (hx : ‖x‖ ≲[level k] 1) : Halo k Set.univ x := by
  obtain ⟨c, hc, hx⟩ := (bound_one _).mp hx
  refine of_compact_subset (hc.map (Metric.closedBall (0 : E)))
    (.of_forall fun [_i : UIdx] => isCompact_closedBall ..)
    (.of_forall fun [_i : UIdx] => Set.subset_univ _) ?_
  simpa only [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg (norm_nonneg _)] using hx

theorem punctured (hx : Halo k s x) (hl : 1 ≲[level k] ‖x‖) : Halo k {a | a ≠ 0} x := by
  obtain ⟨a, ha, -, hx⟩ := hx
  refine ⟨a, ha, ev_not.mpr fun h => ?_, hx⟩
  apply (nearAt_nhds_iff ha).mp hx
  refine hl.trans (.of_ev_eq ?_)
  filter_upwards [h] with _ h
  rw [h, dist_zero_right]

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jetAt {f : E → F} {n : ℕ} (hx : Halo k s x)
    (hf : ∀ a ∈ s, ContDiffAt ℝ n f a) : JetAt (level k) n 1 f x := by
  refine ⟨hx.ev (fun a ha => (hf a ha).eventually (by simp)), ?_⟩
  have h : Halo k Set.univ (jnorm n f x) :=
    hx.map (fun a ha => (hf a ha).continuousAt_jnorm) (Set.mapsTo_univ ..)
  simpa only [Real.norm_of_nonneg (jnorm_nonneg ..)] using h.bound

theorem allJetAt {f : E → F} (hx : Halo k s x)
    (hf : ∀ a ∈ s, ContDiffAt ℝ ∞ f a) : AllJetAt (level k) 1 f x :=
  fun _ => hx.jetAt fun a ha => (hf a ha).of_le (WithTop.coe_le_coe.mpr le_top)

end Norm

end Halo

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
