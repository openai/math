module

public import OAI.AlgebraicGeometry.Langlands.Berk.ChartBasic
public import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! # Curve germs: invariance under chart changes -/

@[expose] public section

noncomputable section
open Topology Filter Set

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable {x : Berk A} {u v : (A →ₐ[K] K) → ℝ}
  {z : A →ₐ[K] K} {S T : Set (Berk A)}

variable (K) in
/-- A point is covered by at least one line chart. -/
def Covered (x : Berk A) : Prop := ∃ c : Chart K A, x ∈ c.e.target

theorem WPSHAt.covered (hu : WPSHAt x u) : Covered K x := ⟨_, hu.choose_spec.1⟩

theorem WPSHOn.mono (hu : WPSHOn S u) (h : T ⊆ S) : WPSHOn T u := fun _ hx => hu _ (h hx)

variable [IsAlgClosed K]

theorem HarmAt.wpshAt (hu : HarmAt x u) (h : Covered K x) : WPSHAt x u := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc, ((c.harm_iff' hc).mp hu).wpshAt⟩

theorem HarmOn.wpshOn (hu : HarmOn S u) (h : ∀ x ∈ S, Covered K x) : WPSHOn S u :=
  fun x hx => (hu x hx).wpshAt (h x hx)

namespace WPSHAt

theorem congr (hu : WPSHAt x u) (h : u =ᶠ[x.cn K] v) : WPSHAt x v := by
  obtain ⟨c, hx, hu⟩ := hu
  rw [← c.map_point' hx] at h
  exact ⟨c, hx, hu.congr h⟩

omit [IsAlgClosed K] in
theorem eventually (hu : WPSHAt x u) : ∀ᶠ y in 𝓝 x, WPSHAt y u := by
  obtain ⟨c, hx, hu⟩ := hu
  filter_upwards [c.e.open_target.mem_nhds hx,
    (c.e.symm.continuousAt hx).tendsto.eventually hu.eventually]
    with _ h h' using ⟨c, h, h'⟩

omit [IsAlgClosed K] in
theorem bounded (hu : WPSHAt x u) : ∃ b, ∀ᶠ z in x.cn K, |u z| ≤ b := by
  obtain ⟨c, hx, hu⟩ := hu
  rw [← c.map_point' hx]
  exact hu.boundedAt

theorem add_harm (hu : WPSHAt x u) (hv : HarmAt x v) :
    WPSHAt x (fun z => u z + v z) := by
  obtain ⟨c, hx, hu⟩ := hu
  exact ⟨c, hx, hu.add ((c.harm_iff' hx).mp hv).wpshAt⟩

theorem extend_pt (hu : WPSHAt (pt z) u) : extend u (pt z) = u z := by
  obtain ⟨c, hz, hu⟩ := hu
  rw [c.symm_pt hz] at hu
  rw [c.extend_eq' hz, c.symm_pt hz, hu.extend_pt, Function.comp_apply, c.point_coord hz]

theorem upper (hu : WPSHAt x u) : UpperSemicontinuousAt (extend u) x := by
  obtain ⟨c, hx, hu⟩ := hu
  intro r hr
  rw [c.extend_eq' hx] at hr
  filter_upwards [c.e.open_target.mem_nhds hx,
    (c.e.symm.continuousAt hx).tendsto (hu.upper r hr)] with _ h h'
  rwa [c.extend_eq' h]

theorem upper_pt (hu : WPSHAt (pt z) u) : UpperSemicontinuousAt u z := by
  intro r hr
  rw [← hu.extend_pt] at hr
  have ht := continuous_pt.tendsto z
  filter_upwards [ht.eventually hu.eventually, ht.eventually (hu.upper r hr)]
    with _ h h'
  rwa [← h.extend_pt]

theorem extend_le (hu : WPSHAt x u) {r : ℝ} (h : ∀ᶠ z in x.cn K, u z ≤ r) :
    extend u x ≤ r := by
  obtain ⟨c, hx, hu⟩ := hu
  rw [c.extend_eq' hx]
  rw [← c.map_point' hx] at h
  exact hu.boundedAt.extend_le h

theorem strong_max (hu : WPSHAt x u) (hm : IsLocalMax (extend u) x) :
    ∀ᶠ y in 𝓝 x, extend u y = extend u x := by
  obtain ⟨c, hx, hu⟩ := hu
  let p := c.e.symm x
  have ht : Filter.map c.e (𝓝 p) = 𝓝 x := by
    rw [c.e.map_nhds_eq (c.e.map_target hx), c.e.right_inv hx]
  change ∀ᶠ y in 𝓝 x, extend u y ≤ extend u x at hm
  rw [← ht] at hm
  have hm' : IsLocalMax (BLine.extend (u ∘ c.point)) p := by
    filter_upwards [show ∀ᶠ y in 𝓝 p, extend u (c.e y) ≤ extend u x from
      eventually_map.mp hm,
      c.e.open_source.mem_nhds (c.e.map_target hx)] with y hy h
    rwa [c.extend_eq h, c.extend_eq' hx] at hy
  rw [← ht, eventually_map]
  filter_upwards [hu.strong_max hm', c.e.open_source.mem_nhds (c.e.map_target hx)]
    with y hy h
  rwa [c.extend_eq h, c.extend_eq' hx]

end WPSHAt

theorem Chart.wpsh_iff (c : Chart K A) {y : BLine K} (hy : y ∈ c.e.source) :
    WPSHAt (c.e y) u ↔ BLine.WPSHAt y (u ∘ c.point) := by
  refine ⟨fun hu => ?_, fun h =>
    ⟨c, c.e.map_source hy, by rwa [c.e.left_inv hy]⟩⟩
  refine ⟨{z | z ∈ c.e.source ∧ WPSHAt (c.e z) u},
    inter_mem (c.e.open_source.mem_nhds hy) ((c.e.continuousAt hy).tendsto hu.eventually),
    ?_, ?_, ?_⟩
  · intro z hz
    have h := hz.2.bounded
    rw [← c.map_point hz.1] at h
    exact h
  · intro a ha r hr
    have h := ha.2
    rw [c.map_pt ha.1] at h
    exact (c.continuousAt_point ha.1).tendsto (h.upper_pt r hr)
  intro b hb f hf hbd a ha
  let v : (A →ₐ[K] K) → ℝ := fun z => u z + -(f (c.coord z))
  have hv (p : BLine K) (hp : p ∈ b.set) : WPSHAt (c.e p) v := by
    refine (hb hp).2.add_harm ((c.harm_iff (hb hp).1).mpr ((hf p hp).neg.congr ?_))
    filter_upwards [c.source_cn (hb hp).1] with z hz
    simp [c.coord_point hz]
  have h : extend v (c.e (BLine.pt a)) ≤ 0 := by
    apply b.max_principle (u := extend v ∘ c.e) _ _ _ _ ha
    · exact fun p hp r hr =>
        (c.e.continuousAt (hb hp).1).tendsto ((hv p hp).upper r hr)
    · intro p hp hm
      have hs := interior_subset hp
      have hm' : IsLocalMax (extend v) (c.e p) := by
        change ∀ᶠ z in 𝓝 (c.e p), _
        rw [← c.e.map_nhds_eq (hb hs).1]
        exact hm
      exact (c.e.continuousAt (hb hs).1).tendsto ((hv p hs).strong_max hm')
    · intro p hp
      have hs := b.bd_subset hp
      apply (hv p hs).extend_le
      rw [← c.map_point (hb hs).1, eventually_map]
      filter_upwards [c.source_cn (hb hs).1, hbd p hp] with z hz h
      simpa [v, c.coord_point hz] using sub_nonpos.mpr h
  have hva := hv _ ha
  rw [c.map_pt (hb ha).1] at hva h
  rw [hva.extend_pt] at h
  apply sub_nonpos.mp
  simpa [v, sub_eq_add_neg, c.coord_point (hb ha).1] using h

theorem Chart.wpsh_iff' (c : Chart K A) (hx : x ∈ c.e.target) :
    WPSHAt x u ↔ BLine.WPSHAt (c.e.symm x) (u ∘ c.point) := by
  rw [← c.wpsh_iff (c.e.map_target hx), c.e.right_inv hx]

variable {r : ℝ}

theorem WPSHOn.congr (hu : WPSHOn S u) (h : ∀ x ∈ S, u =ᶠ[x.cn K] v) : WPSHOn S v :=
  fun x hx => (hu x hx).congr (h x hx)

theorem WPSHAt.add (hu : WPSHAt x u) (hv : WPSHAt x v) :
    WPSHAt x (fun z => u z + v z) := by
  obtain ⟨c, hx, hu⟩ := hu
  exact ⟨c, hx, hu.add ((c.wpsh_iff' hx).mp hv)⟩

theorem WPSHOn.add (hu : WPSHOn S u) (hv : WPSHOn S v) :
    WPSHOn S (fun z => u z + v z) :=
  fun x hx => (hu x hx).add (hv x hx)

theorem WPSHAt.extend_add (hu : WPSHAt x u) (hv : WPSHAt x v) :
    extend (fun z => u z + v z) x = extend u x + extend v x := by
  obtain ⟨c, hx, hu⟩ := hu
  simp only [c.extend_eq' hx]
  exact hu.extend_add ((c.wpsh_iff' hx).mp hv)

theorem WPSHAt.max (hu : WPSHAt x u) (hv : WPSHAt x v) :
    WPSHAt x (fun z => max (u z) (v z)) := by
  obtain ⟨c, hx, hu⟩ := hu
  exact ⟨c, hx, hu.max ((c.wpsh_iff' hx).mp hv)⟩

theorem WPSHOn.max (hu : WPSHOn S u) (hv : WPSHOn S v) :
    WPSHOn S (fun z => max (u z) (v z)) :=
  fun x hx => (hu x hx).max (hv x hx)

theorem WPSHAt.extend_max (hu : WPSHAt x u) (hv : WPSHAt x v) :
    extend (fun z => Max.max (u z) (v z)) x = Max.max (extend u x) (extend v x) := by
  obtain ⟨c, hx, hu⟩ := hu
  simp only [c.extend_eq' hx]
  exact hu.extend_max ((c.wpsh_iff' hx).mp hv)

theorem WPSHAt.const_mul (hu : WPSHAt x u) (hr : 0 ≤ r) :
    WPSHAt x (fun z => r * u z) := by
  obtain ⟨c, hx, hu⟩ := hu
  exact ⟨c, hx, hu.const_mul hr⟩

theorem WPSHOn.const_mul (hu : WPSHOn S u) (hr : 0 ≤ r) :
    WPSHOn S (fun z => r * u z) :=
  fun x hx => (hu x hx).const_mul hr

theorem WPSHAt.extend_const_mul (hu : WPSHAt x u) (hr : 0 ≤ r) :
    extend (fun z => r * u z) x = r * extend u x := by
  obtain ⟨c, hx, hu⟩ := hu
  simp only [c.extend_eq' hx]
  exact hu.extend_const_mul hr

variable {ι : Type*} {s : Finset ι} {w : ι → (A →ₐ[K] K) → ℝ}

theorem WPSHAt.sum (hx : Covered K x) (h : ∀ i ∈ s, WPSHAt x (w i)) :
    WPSHAt x (fun z => ∑ i ∈ s, w i z) := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, hc, BLine.WPSHAt.sum (w := fun i => w i ∘ c.point)
    (fun i hi => (c.wpsh_iff' hc).mp (h i hi))⟩

theorem WPSHOn.sum (hs : ∀ x ∈ S, Covered K x) (h : ∀ i ∈ s, WPSHOn S (w i)) :
    WPSHOn S (fun z => ∑ i ∈ s, w i z) :=
  fun x hx => WPSHAt.sum (hs x hx) (fun i hi => h i hi x hx)

theorem WPSHAt.extend_sum (hx : Covered K x) (h : ∀ i ∈ s, WPSHAt x (w i)) :
    extend (fun z => ∑ i ∈ s, w i z) x = ∑ i ∈ s, extend (w i) x := by
  obtain ⟨c, hc⟩ := hx
  simp only [c.extend_eq' hc]
  exact BLine.WPSHAt.extend_sum fun i hi => (c.wpsh_iff' hc).mp (h i hi)

end OAI.AlgebraicGeometry.Langlands.Berk
