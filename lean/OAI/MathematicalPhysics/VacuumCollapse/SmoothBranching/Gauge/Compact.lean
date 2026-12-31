module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge

/-!
# Compactness for gauges

`p.Compact K`: a set consists of finite-gauge elements and is compact in that gauge,
stated as a convergence property. No new topology or instances needed on raw fields.
See `Gauge.Valid.compact_iff` for translation to ordinary `IsCompact` in `Space`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped Topology

variable {E F : Type*}

/-- Compact subset of a gauge's domain. -/
structure Compact [Sub E] (p : Gauge E) (K : Set E) : Prop where
  mem : ∀ ⦃x⦄, x ∈ K → p.mem x
  limit_id : ∀ u : Ultrafilter E, K ∈ u → ∃ x ∈ K, p.Tendsto id ↑u x

section Sub

variable [Sub E] {p : Gauge E} {K : Set E}
variable {ι : Type*}

/-- Along any ultrafilter, a map a.e. in a compact set converges to a point in the set. -/
theorem Compact.lim (hk : p.Compact K) {u : Ultrafilter ι} {f : ι → E}
    (h : ∀ᶠ i in (u : Filter ι), f i ∈ K) :
    ∃ x ∈ K, p.Tendsto f ↑u x :=
  hk.limit_id (u.map f) h

theorem compact_image_of_limits {s : Set ι} {f : ι → E}
    (hm : ∀ i ∈ s, p.mem (f i))
    (hl : ∀ u : Ultrafilter ι, s ∈ u → ∃ i ∈ s, p.Tendsto f ↑u (f i)) :
    p.Compact (f '' s) where
  mem := by rintro _ ⟨i, hi, rfl⟩; exact hm i hi
  limit_id _u h := by
    obtain ⟨i, hi, hx⟩ := hl _ (Ultrafilter.ofComapInfPrincipal_mem h)
    refine ⟨f i, mem_image_of_mem _ hi, ?_⟩
    rw [← Ultrafilter.ofComapInfPrincipal_eq_of_map h]
    exact hx

/-- Compactly parametrized sets. -/
theorem compact_image [TopologicalSpace ι] {s : Set ι} (hs : IsCompact s) {f : ι → E}
    (hm : ∀ i ∈ s, p.mem (f i))
    (hc : ∀ i ∈ s, p.Tendsto f (𝓝[s] i) (f i)) :
    p.Compact (f '' s) := by
  apply compact_image_of_limits hm
  intro u hu
  obtain ⟨i, hi, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hs u hu
  have hu' : ↑u ≤ 𝓝[s] i := le_inf hx (le_principal_iff.mpr hu)
  exact ⟨i, hi, fun ε hε => (hc i hi ε hε).filter_mono hu'⟩

/-- Continuous images (between gauges). -/
theorem Compact.image [Sub F] {q : Gauge F} (hk : p.Compact K) {f : E → F}
    (hm : ∀ x ∈ K, q.mem (f x))
    (hc : ∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ K, p (y - x) δ → q (f y - f x) ε) :
    q.Compact (f '' K) := by
  apply compact_image_of_limits hm
  intro u hu
  obtain ⟨x, hx, hl⟩ := hk.limit_id u hu
  refine ⟨x, hx, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, he⟩ := hc x hx ε hε
  exact ((show ∀ᶠ y in (u : Filter E), y ∈ K from hu).and (hl δ hδ)).mono
    (fun y hy => he y hy.1 hy.2)

end Sub

variable [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {K : Set E} {x : E}

namespace Valid

theorem compact_iff (hp : p.Valid) :
    p.Compact K ↔ (∀ x ∈ K, p.mem x) ∧ IsCompact {x : hp.Space | x.val ∈ K} := by
  constructor
  · intro h
    refine ⟨fun _ hx => h.mem hx, isCompact_iff_ultrafilter_le_nhds'.mpr ?_⟩
    intro u hu
    obtain ⟨x, hx, hl⟩ := h.lim (u := u) (f := Space.val) hu
    exact ⟨⟨x, h.mem hx⟩, hx, tendsto_id'.mp (hp.tendsto_iff.mpr hl)⟩
  · rintro ⟨hm, hc⟩
    have image : Space.val '' {x : hp.Space | x.val ∈ K} = K :=
      Subset.antisymm (image_subset_iff.mpr subset_rfl) (fun x hx => ⟨⟨x, hm x hx⟩, hx, rfl⟩)
    rw [← image]
    exact compact_image hc (fun x _ => x.mem) fun x _ =>
      hp.tendsto_iff.mp ((show Filter.Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).mono_left
        nhdsWithin_le_nhds)

theorem compact_singleton (hp : p.Valid) (hx : p.mem x) :
    p.Compact {x} where
  mem := by rintro _ rfl; exact hx
  limit_id u hu := by
    refine ⟨x, rfl, fun ε hε => ?_⟩
    apply mem_of_superset hu
    rintro y rfl
    change p (y - y) ε
    rw [sub_self]
    exact hp.zero_of_nonneg hε.le

end Valid

theorem Compact.bound (hk : p.Compact K) (hp : p.Valid) :
    ∃ C : ℝ, ∀ x ∈ K, p x C := by
  obtain ⟨C, hC⟩ :=
    (hp.compact_iff.mp hk).2.exists_bound_of_continuousOn continuousOn_id
  refine ⟨C, fun x hx => ?_⟩
  exact Valid.Space.ball_iff.mpr (hC ⟨x, hk.mem hx⟩ hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge
