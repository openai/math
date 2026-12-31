module

public import OAI.CategoryTheory.Langlands.Fishing.Equation
public import OAI.CategoryTheory.Langlands.Fishing.Sigma
public import OAI.CategoryTheory.Langlands.Fishing.Root

/-!
# Splitting for any metrizable target
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set Basin TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G]

namespace Basin

omit [IsTopologicalGroup G]

variable {K : Set G} (b : Basin K)

abbrev send (u : S.Label X b.group) : S.Label X G :=
  u.map b.group.subtype b.include_meas.measurable

theorem receive (u : S.Label X G) (hu : ∀ᵐ x ∂u.measure, x ∈ K) :
    ∃ v, b.send v = u :=
  exists_map b.include_meas (hu.mono fun x hx => ⟨⟨x, b.sub hx⟩, rfl⟩)

theorem inside (u : S.Label X b.group) (hc : IsCompact K) :
    (∀ᵐ x ∂(b.send u).measure, x ∈ K) ↔ ∀ᵐ x ∂u.measure, x ∈ b.group.subtype ⁻¹' K :=
  (u.read_map b.group.subtype b.include_meas.measurable).ae_iff hc.isClosed.measurableSet

omit [MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem compact_inside (hc : IsCompact K) : IsCompact (b.group.subtype ⁻¹' K) := by
  change IsCompact (Subtype.val ⁻¹' K : Set (b.group : Set G))
  rw [Topology.IsInducing.isCompact_iff (f := Subtype.val)]
  · rwa [image_preimage_eq_of_subset (by simpa using b.sub)]
  · exact IsInducing.subtypeVal

end Basin


variable {K : Set G} {e : S.Label (X ⊗ₒ X) G}

theorem exists_fill [S.Attained] [S.Independent] (hs : CompactDone S X) (hx : 0 < S.mass X)
    (ht : Fishing.Triangle e) (hc : IsCompact K) (he : ∀ᵐ x ∂e.measure, x ∈ K) :
    ∃ u, Resolved e u ∧ ∀ᵐ x ∂u.measure, x ∈ K := by
  obtain ⟨b⟩ := basin hc
  obtain ⟨e, rfl⟩ := b.receive e he
  have h : S.IsCocycle X e :=
    (triangle_iff hx).mp ((triangle_map _ b.include_meas).mp ht)
  obtain ⟨u, hu, he'⟩ := fill h hs (b.compact_inside hc) ((b.inside _ hc).mp he)
  exact ⟨b.send u, (resolved_map _ b.include_meas).mpr (resolved_iff.mpr hu),
    (b.inside _ hc).mpr he'⟩

theorem unique_fill [S.Complete] [S.Independent] (hx : 0 < S.mass X)
    {u v : S.Label X G} (hu : Resolved e u) (hv : Resolved e v)
    (hc : IsCompact K) (he : ∀ᵐ x ∂e.measure, x ∈ K)
    (he' : ∀ᵐ x ∂u.measure, x ∈ K) (he'' : ∀ᵐ x ∂v.measure, x ∈ K) :
    ∃ a : G, u.Read v (· * a) := by
  obtain ⟨b⟩ := basin hc
  obtain ⟨e, rfl⟩ := b.receive e he
  obtain ⟨u, rfl⟩ := b.receive u he'
  obtain ⟨v, rfl⟩ := b.receive v he''
  have hu' : S.Splits X e u := resolved_iff.mp ((resolved_map _ b.include_meas).mp hu)
  have hv' : S.Splits X e v := resolved_iff.mp ((resolved_map _ b.include_meas).mp hv)
  obtain ⟨a, rfl⟩ := hu'.exists_shift hv' hx
  refine ⟨a.val, (show Continuous (fun g : G => g * a.val) by fun_prop).measurable, ?_⟩
  unfold send Meter.shift
  rw [Meter.map_map, Meter.map_map]
  rfl

theorem solved [S.Attained] [S.Independent] (hs : CompactDone S X) : Solved S X := by
  intro hx G _ _ _ _ _ _ e ht K hc he
  refine ⟨exists_fill hs hx ht hc he, ?_⟩
  intro u v hu hv L M hL hM hu' hv'
  exact unique_fill hx hu hv (hc.union (hL.union hM)) (he.mono fun _ => Or.inl)
    (hu'.mono fun _ hx => Or.inr (Or.inl hx)) (hv'.mono fun _ hx => Or.inr (Or.inr hx))

end OAI.CategoryTheory.Langlands.Fishing
