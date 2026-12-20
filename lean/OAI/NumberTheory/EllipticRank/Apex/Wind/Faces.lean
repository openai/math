module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Sector
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

namespace Sector

/-- Finite list of nonzero functionals cutting out the cone (`cone_faces`).
Includes `-coord none` for vertical constraint; redundancy allowed. -/
def faces (K : Sector ι) : Finset (Face ι) :=
  insert (-coord none) (K.poly.choose.erase 0)

@[simp] theorem back_mem_faces (K : Sector ι) : -coord none ∈ K.faces :=
  Finset.mem_insert_self ..

theorem faces_nonempty (K : Sector ι) : K.faces.Nonempty :=
  ⟨_, K.back_mem_faces⟩

@[simp] theorem zero_notMem_faces (K : Sector ι) : 0 ∉ K.faces := by
  simp [faces, eq_comm]
  intro e
  simpa using DFunLike.congr_fun e (dir 0)

variable {K : Sector ι} {p : Mom ι}

theorem mem_iff_faces {x : Slope ι} : x ∈ K ↔ ∀ f ∈ K.faces, f (dir x) ≤ 0 := by
  change x ∈ K.carrier ↔ _
  rw [K.poly.choose_spec x]
  simp [faces]
  constructor
  · exact fun h f _ => h f
  · intro h f
    by_cases e : f = 0
    · simp [e]
    · exact h f e

theorem facets_le (hp : p ∈ K.cone) : ∀ f ∈ K.faces, f p ≤ 0 := by
  obtain ⟨r,hr,x,hx,rfl⟩ := hp
  intro f hf
  rw [map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hr (mem_iff_faces.mp hx _ hf)

theorem cone_slice_compact (K : Sector ι) (r : ℝ) :
    IsCompact {p ∈ K.cone | p none ≤ r} := by
  have : {p ∈ K.cone | p none ≤ r} =
      (fun t : ℝ × Slope ι => t.1 • dir t.2) '' (Icc 0 r ×ˢ (K : Set (Slope ι))) := by
    ext p
    constructor
    · rintro ⟨⟨t,ht,x,hx,rfl⟩,tr⟩
      exact ⟨(t,x), ⟨⟨ht,by simpa using tr⟩,hx⟩, rfl⟩
    · rintro ⟨⟨t,x⟩,⟨⟨ht,tr⟩,hx⟩,rfl⟩
      exact ⟨⟨_,ht,_,hx,rfl⟩, by simpa using tr⟩
  rw [this]
  exact (isCompact_Icc.prod K.compact).image (by fun_prop)

theorem cone_faces : p ∈ K.cone ↔ ∀ f ∈ K.faces, f p ≤ 0 := by
  refine ⟨facets_le, fun h => ?_⟩
  have p0 : 0 ≤ p none := by simpa using h _ K.back_mem_faces
  obtain ⟨x,hx⟩ := K.nonempty
  have lim : Tendsto (fun t : ℝ => p + t • dir x) (𝓝[>] 0) (𝓝 p) :=
    by simpa [ContinuousWithinAt] using! (continuous_const.add (continuous_id'.smul continuous_const) :
      Continuous (fun t : ℝ => p + t • dir x)).continuousWithinAt (x := 0) (s := Ioi 0)
  refine ((K.cone_slice_compact (p none + 1)).isClosed.mem_of_tendsto lim ?_).1

  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have tp : 0 < (p + t • dir x) none := by simpa using add_pos_of_nonneg_of_pos p0 ht.1
  refine ⟨(cone_iff tp).mpr (mem_iff_faces.mpr ?_), by simpa using ht.2⟩
  intro f hf
  apply nonpos_of_mul_nonpos_right _ tp
  rw [← smul_eq_mul, ← map_smul, smul_dir_slope tp.ne', map_add, map_smul]
  exact add_nonpos (h _ hf) (mul_nonpos_of_nonneg_of_nonpos ht.1.le (mem_iff_faces.mp hx _ hf))

theorem cone_closed (K : Sector ι) : IsClosed K.cone := by
  rw [show K.cone = ⋂ f ∈ K.faces, {p | f p ≤ 0} by ext; simp [cone_faces]]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le f.continuous continuous_const

theorem add {q : Mom ι} (hp : p ∈ K.cone) (hq : q ∈ K.cone) : p + q ∈ K.cone :=
  cone_faces.mpr fun f hf => by
    rw [map_add]
    exact add_nonpos (facets_le hp _ hf) (facets_le hq _ hf)

theorem cone_convex (K : Sector ι) : Convex ℝ K.cone :=
  fun _ hp _ hq _ _ ha hb _ => add (smul ha hp) (smul hb hq)

end Sector

theorem interior_half {f : Face ι} (hf : f ≠ 0) (r : ℝ) :
    interior (f ⁻¹' Iic r) = f ⁻¹' Iio r := by
  have e : f.toLinearMap ≠ 0 := fun e => hf (DFunLike.ext _ _ (fun x => by
    have := DFunLike.congr_fun e x; exact this))
  have o := f.isOpenMap (LinearMap.surjective_of_ne_zero e)
  rw [← o.preimage_interior_eq_interior_preimage f.continuous, interior_Iic]

namespace Sector
variable {K : Sector ι} {p : Mom ι}

theorem interior_cone_faces : p ∈ interior K.cone ↔ ∀ f ∈ K.faces, f p < 0 := by
  constructor
  · intro h f hf
    have ne : f ≠ 0 := by rintro rfl; simp at hf
    have sub : K.cone ⊆ f ⁻¹' Iic 0 := fun _ h => facets_le h _ hf
    simpa [interior_half ne] using interior_mono sub h
  · intro h
    rw [mem_interior_iff_mem_nhds]
    have : ∀ᶠ q in 𝓝 p, ∀ f ∈ K.faces, f q ≤ 0 :=
      (eventually_all_finset K.faces).mpr fun f hf =>
        (f.continuous.tendsto p).eventually (ge_mem_nhds (h _ hf))
    exact this.mono fun _ => cone_faces.mpr

theorem pos (hp : p ∈ interior K.cone) : 0 < p none := by
  simpa using interior_cone_faces.mp hp _ K.back_mem_faces

theorem smul_interior {r : ℝ} (hr : 0 < r) (hp : p ∈ interior K.cone) :
    r • p ∈ interior K.cone :=
  interior_cone_faces.mpr fun f hf => by
    rw [map_smul]
    exact mul_neg_of_pos_of_neg hr (interior_cone_faces.mp hp _ hf)

theorem interior_add {q : Mom ι} (hp : p ∈ interior K.cone) (hq : q ∈ K.cone) :
    p + q ∈ interior K.cone :=
  interior_cone_faces.mpr fun f hf => by
    rw [map_add]
    exact add_neg_of_neg_of_nonpos (interior_cone_faces.mp hp _ hf) (facets_le hq _ hf)

theorem interior_cone_iff :
    p ∈ interior K.cone ↔ 0 < p none ∧ slope p ∈ interior (K : Set (Slope ι)) := by
  constructor
  · intro hp
    refine ⟨pos hp, ?_⟩
    have h := smul_interior (inv_pos.mpr (pos hp)) hp
    rw [← show dir (slope p) = (p none)⁻¹ • p by
      conv_rhs => rhs; rw [← smul_dir_slope (pos hp).ne']
      rw [inv_smul_smul₀ (pos hp).ne']] at h
    exact interior_mono (show dir ⁻¹' K.cone ⊆ (K : Set (Slope ι)) from fun _ =>
      (dir_mem_cone _).mp) (preimage_interior_subset_interior_preimage continuous_dir h)
  · rintro ⟨hp,hq⟩
    rw [mem_interior_iff_mem_nhds] at hq ⊢
    filter_upwards [(continuousAt_slope hp.ne') hq,
      (continuous_apply none).continuousAt (lt_mem_nhds hp)] with q hq' hq0
    exact (cone_iff hq0).mpr hq'

@[simp] theorem dir_mem_interior_cone (x : Slope ι) :
    dir x ∈ interior K.cone ↔ x ∈ interior (K : Set (Slope ι)) := by
  simp [interior_cone_iff]

theorem interior_faces {x : Slope ι} :
    x ∈ interior (K : Set (Slope ι)) ↔ ∀ f ∈ K.faces, f (dir x) < 0 := by
  rw [← dir_mem_interior_cone, interior_cone_faces]

end Sector
end OAI.NumberTheory.EllipticRank.Wind
