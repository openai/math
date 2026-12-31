module

public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Basic properties of curve charts -/

@[expose] public section

noncomputable section
open Topology Filter Set

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable {x : Berk A} {y : BLine K} {u v : (A →ₐ[K] K) → ℝ} {z : A →ₐ[K] K}

variable (K) in
theorem tendsto_pt_cn (x : Berk A) : Tendsto pt (x.cn K) (𝓝 x) := tendsto_comap

@[simp] theorem cn_pt (z : A →ₐ[K] K) : (pt z).cn K = 𝓝 z :=
  (isEmbedding_pt.nhds_eq_comap z).symm

theorem eventually_cn {p : (A →ₐ[K] K) → Prop} (h : ∀ᶠ z in x.cn K, p z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in y.cn K, p z := by
  obtain ⟨s, hs, hs'⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hs] with _ hy using ⟨s, hy, hs'⟩

theorem extend_congr (h : u =ᶠ[x.cn K] v) : extend u x = extend v x :=
  limsup_congr h

theorem tendsto_eval_cn (a : A) :
    Tendsto (fun z : A →ₐ[K] K => ‖z a‖) (x.cn K) (𝓝 (x a)) :=
  ((continuous_eval a).tendsto x).comp (tendsto_pt_cn K x)

namespace Chart

variable (c : Chart K A)

variable {a : K}

theorem source_cn (hy : y ∈ c.e.source) : ∀ᶠ a in y.cn, BLine.pt a ∈ c.e.source :=
  BLine.tendsto_pt_cn y (c.e.open_source.mem_nhds hy)

theorem target_cn (hx : x ∈ c.e.target) : ∀ᶠ z in x.cn K, pt z ∈ c.e.target :=
  tendsto_pt_cn K x (c.e.open_target.mem_nhds hx)

theorem point_mem (ha : BLine.pt a ∈ c.e.source) : pt (c.point a) ∈ c.e.target :=
  c.map_pt ha ▸ c.e.map_source ha

theorem coord_mem (hz : pt z ∈ c.e.target) : BLine.pt (c.coord z) ∈ c.e.source :=
  c.symm_pt hz ▸ c.e.map_target hz

theorem coord_point (ha : BLine.pt a ∈ c.e.source) : c.coord (c.point a) = a := by
  apply BLine.pt_injective
  rw [← c.symm_pt (c.point_mem ha), ← c.map_pt ha, c.e.left_inv ha]

theorem point_coord (hz : pt z ∈ c.e.target) : c.point (c.coord z) = z := by
  apply pt_injective
  rw [← c.map_pt (c.coord_mem hz), ← c.symm_pt hz, c.e.right_inv hz]

theorem tendsto_point (hy : y ∈ c.e.source) : Tendsto c.point y.cn ((c.e y).cn K) :=
  tendsto_comap_iff.mpr (((c.e.continuousAt hy).tendsto.comp (BLine.tendsto_pt_cn y)).congr'
    ((c.source_cn hy).mono fun _ ha => c.map_pt ha))

theorem tendsto_coord (hx : x ∈ c.e.target) : Tendsto c.coord (x.cn K) (c.e.symm x).cn :=
  tendsto_comap_iff.mpr (((c.e.symm.continuousAt hx).tendsto.comp (tendsto_pt_cn K x)).congr'
    ((c.target_cn hx).mono fun _ hz => c.symm_pt hz))

theorem continuousAt_point (ha : BLine.pt a ∈ c.e.source) : ContinuousAt c.point a := by
  simpa [ContinuousAt, BLine.cn_pt, c.map_pt ha] using c.tendsto_point ha

theorem continuousAt_coord (hz : pt z ∈ c.e.target) : ContinuousAt c.coord z := by
  simpa [ContinuousAt, BLine.cn_pt, c.symm_pt hz] using c.tendsto_coord hz

theorem map_point (hy : y ∈ c.e.source) :
    Filter.map c.point y.cn = (c.e y).cn K := by
  apply le_antisymm (c.tendsto_point hy)
  have ht := c.tendsto_coord (c.e.map_source hy)
  rw [c.e.left_inv hy] at ht
  intro s hs
  filter_upwards [ht (show _ ∈ y.cn from hs), c.target_cn (c.e.map_source hy)]
    with z hz hz'
  simpa [c.point_coord hz'] using hz

theorem map_coord (hx : x ∈ c.e.target) :
    Filter.map c.coord (x.cn K) = (c.e.symm x).cn := by
  have e := c.map_point (c.e.map_target hx)
  rw [c.e.right_inv hx] at e
  rw [← e, map_map, map_congr (m₂ := id), Filter.map_id]
  exact (c.source_cn (c.e.map_target hx)).mono fun _ ha => c.coord_point ha

theorem map_point' (hx : x ∈ c.e.target) :
    Filter.map c.point (c.e.symm x).cn = x.cn K := by
  rw [c.map_point (c.e.map_target hx), c.e.right_inv hx]

theorem extend_eq (hy : y ∈ c.e.source) :
    extend u (c.e y) = BLine.extend (u ∘ c.point) y := by
  rw [extend, ← c.map_point hy, limsup, map_map]
  rfl

theorem extend_eq' (hx : x ∈ c.e.target) :
    extend u x = BLine.extend (u ∘ c.point) (c.e.symm x) := by
  rw [← c.extend_eq (c.e.map_target hx), c.e.right_inv hx]

theorem harm_iff' (hx : x ∈ c.e.target) :
    HarmAt x u ↔ BLine.HarmAt (c.e.symm x) (u ∘ c.point) := by
  rw [← c.harm_iff (c.e.map_target hx), c.e.right_inv hx]

end Chart

variable {ι : Type*} {s : Finset ι} {w : ι → (A →ₐ[K] K) → ℝ}

theorem HarmAt.eventually (hu : HarmAt x u) : ∀ᶠ y in 𝓝 x, HarmAt y u := by
  induction hu with
  | const => exact .of_forall fun _ => .const _
  | log a ha =>
    filter_upwards [((continuous_eval a).tendsto x) (lt_mem_nhds ha)] with _ h using .log a h
  | add _ _ ih ih' => exact (ih.and ih').mono fun _ h => h.1.add h.2
  | const_mul _ _ ih => exact ih.mono fun _ h => h.const_mul _
  | congr _ e ih => exact (ih.and (eventually_cn e)).mono fun _ h => h.1.congr h.2

theorem HarmAt.neg (hu : HarmAt x u) : HarmAt x (fun z => -u z) := by
  simpa using hu.const_mul (-1)

theorem HarmAt.sub (hu : HarmAt x u) (hv : HarmAt x v) :
    HarmAt x (fun z => u z - v z) := by
  simp only [sub_eq_add_neg]; exact hu.add hv.neg

theorem HarmAt.sum (h : ∀ i ∈ s, HarmAt x (w i)) : HarmAt x (fun z => ∑ i ∈ s, w i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {S T : Set (Berk A)}

theorem HarmOn.mono (hu : HarmOn S u) (h : T ⊆ S) : HarmOn T u :=
  fun x hx => hu x (h hx)

theorem HarmOn.congr (hu : HarmOn S u) (h : ∀ x ∈ S, u =ᶠ[x.cn K] v) : HarmOn S v :=
  fun x hx => (hu x hx).congr (h x hx)

theorem HarmOn.add (hu : HarmOn S u) (hv : HarmOn S v) :
    HarmOn S (fun z => u z + v z) := fun x hx => (hu x hx).add (hv x hx)

theorem HarmOn.sub (hu : HarmOn S u) (hv : HarmOn S v) :
    HarmOn S (fun z => u z - v z) := fun x hx => (hu x hx).sub (hv x hx)

theorem HarmOn.neg (hu : HarmOn S u) : HarmOn S (fun z => -u z) :=
  fun x hx => (hu x hx).neg

theorem HarmOn.const_mul (hu : HarmOn S u) (c : ℝ) : HarmOn S (fun z => c * u z) :=
  fun x hx => (hu x hx).const_mul c

theorem HarmOn.sum (h : ∀ i ∈ s, HarmOn S (w i)) : HarmOn S (fun z => ∑ i ∈ s, w i z) :=
  fun x hx => HarmAt.sum fun i hi => h i hi x hx

variable (K) in
theorem harmOn_const (r : ℝ) : HarmOn S (fun _ : A →ₐ[K] K => r) :=
  fun _ _ => .const r

variable (K) in
theorem harmOn_log {a : A} (h : ∀ x ∈ S, 0 < x a) :
    HarmOn S (fun z : A →ₐ[K] K => Real.log ‖z a‖) :=
  fun x hx => .log a (h x hx)

variable {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid K B] (f : A →ₐ[K] B)

theorem tendsto_comp_cn (x : Berk B) :
    Tendsto (fun z => z.comp f) (x.cn K) ((map f x).cn K) :=
  tendsto_comap_iff.mpr (((continuous_map f).tendsto x).comp (tendsto_pt_cn K x))

theorem HarmAt.comp {x : Berk B} (hu : HarmAt (map f x) u) :
    HarmAt x (fun z => u (z.comp f)) := by
  induction hu with
  | const => exact .const _
  | log a ha => exact HarmAt.log (f a) ha
  | add _ _ ih ih' => exact ih.add ih'
  | const_mul _ c ih => exact ih.const_mul c
  | congr _ h ih => exact ih.congr ((tendsto_comp_cn f x).eventually h)

theorem HarmOn.comp {T : Set (Berk B)} (hu : HarmOn S u) (h : MapsTo (map f) T S) :
    HarmOn T (fun z => u (z.comp f)) :=
  fun _ hx => (hu _ (h hx)).comp f

end OAI.AlgebraicGeometry.Langlands.Berk
