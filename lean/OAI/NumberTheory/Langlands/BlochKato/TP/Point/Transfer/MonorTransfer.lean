module

import Mathlib.LinearAlgebra.Isomorphisms

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Monor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd

/-!
# Equal-length saturation of comparisons

If there are comparisons, losses tending to zero, between objects
of the same finite length in the limit, then in a `Transfer`
there is a literal isomorphism. We obtain it from the spans
witnessing those comparisons.
-/

public section

open Filter Function
open scoped Topology ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
    {κ : I → Cardinal.{0}} (T : Transfer src u s κ)
    {X Y W : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module (src i).R (Y i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]

private theorem submodule_eq {A B : ∀ i, Submodule (src i).R (X i)}
    (h : T.submodule A ≤ T.submodule B)
    (r : T.target.length (T.submodule B) ≤ T.target.length (T.submodule A))
    (f : T.target.length (T.submodule A) ≠ ⊤) : T.submodule A = T.submodule B := by
  have e : T.target.h (T.submodule B : Set (T.Obj X)) (T.submodule A) ≤ 0 := by
    rwa [← ENNReal.add_le_add_iff_right f, T.target.h_add_length h, zero_add]
  exact le_antisymm h
    ((T.set_subset_iff (submoduleStable B) (submoduleStable A)).mpr (le_antisymm e zero_le))

private theorem recover
    (f : ∀ i, W i →ₗ[(src i).R] X i) (g : ∀ i, W i →ₗ[(src i).R] Y i)
    (hf : Surjective (T.lin f)) (hk : (T.lin g).ker ≤ (T.lin f).ker)
    (he : T.target.length (T.Obj Y) ≤ T.target.length (T.Obj X))
    (hfin : T.target.length (T.Obj X) ≠ ⊤) :
    ∃ e : T.Obj X ≃ₗ[T.target.R] T.Obj Y, ∀ w, e (T.lin f w) = T.lin g w := by
  have hr : T.target.length (T.Obj X) ≤ T.target.length (T.lin g).range := by
    have e : T.target.length (T.lin f).range = T.target.length (T.Obj X) := by
      rw [LinearMap.range_eq_top.mpr hf]
      exact T.target.length_top
    rw [← e,
      T.target.length_range, T.target.length_range]
    exact T.target.h_mono Set.Subset.rfl hk
  have hg : Surjective (T.lin g) := by
    rw [← LinearMap.range_eq_top, ← T.submodule_top, ← T.submodule_range]
    apply T.submodule_eq
    · rw [T.submodule_top]
      exact le_top
    · rw [T.submodule_top, T.submodule_range, T.target.length_top]
      exact he.trans hr
    · rw [T.submodule_range]
      exact ne_top_of_le_ne_top hfin ((T.target.length_submodule_le _).trans he)
  let t : T.Obj Y →ₗ[T.target.R] T.Obj X :=
    ((T.lin g).ker.liftQ (T.lin f) hk).comp
      ((T.lin g).quotKerEquivOfSurjective hg).symm.toLinearMap
  have ht w : t (T.lin g w) = T.lin f w := by
    simp only [t, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  have onto : Surjective t := by
    intro x
    obtain ⟨w,rfl⟩ := hf x
    exact ⟨_, ht w⟩
  have hz : T.target.length t.ker ≤ 0 := by
    rwa [← ENNReal.add_le_add_iff_left hfin, T.target.length_surjective t onto, add_zero]
  have ek : (T.lin f).ker.map (T.lin g) = t.ker := by
    ext y
    constructor
    · rintro ⟨w,h,rfl⟩
      exact (ht w).trans h
    · intro h
      obtain ⟨w,rfl⟩ := hg y
      exact ⟨w,(ht w).symm.trans h,rfl⟩
  have inj : Injective t := by
    rw [← LinearMap.ker_eq_bot, eq_comm, ← ek,
      ← T.submodule_bot, ← T.submodule_ker, ← T.submodule_map]
    apply T.submodule_eq
    · rw [T.submodule_bot]
      exact bot_le
    · rw [T.submodule_map, T.submodule_bot, T.submodule_ker, ek, T.target.length_bot]
      exact hz
    · rw [T.submodule_bot, T.target.length_bot]
      exact ENNReal.zero_ne_top
  let e := LinearEquiv.ofBijective t ⟨inj, onto⟩
  exact ⟨e.symm, fun w => e.injective ((e.apply_symm_apply _).trans (ht w).symm)⟩

/-- Transfer spans of asymptotically cost-free comparisons. If the limiting
lengths are the same finite value, the resulting span traces a genuine
isomorphism. -/
theorem comparison_iso
    (f : ∀ i, W i →ₗ[(src i).R] X i) (g : ∀ i, W i →ₗ[(src i).R] Y i)
    {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hx : Tendsto (fun i => s i * (src i).length (X i)) u (𝓝 r))
    (hy : Tendsto (fun i => s i * (src i).length (Y i)) u (𝓝 r))
    (hf : ∀ᶠ i in u, Surjective (f i))
    (hk : Tendsto (fun i => s i * (src i).length ((g i).ker.map (f i))) u (𝓝 0)) :
    Surjective (T.lin f) ∧
    ∃ e : T.Obj X ≃ₗ[T.target.R] T.Obj Y, ∀ w, e (T.lin f w) = T.lin g w := by
  have hs : Surjective (T.lin f) := T.surjective_map (linearStable f) hf
  have ex := tendsto_nhds_unique (T.tendsto_length X) hx
  have ey := tendsto_nhds_unique (T.tendsto_length Y) hy
  refine ⟨hs,T.recover f g hs ?_ (ey.trans ex.symm).le (ex.symm ▸ hr)⟩
  rw [← T.submodule_ker, ← T.submodule_ker, T.submodule_le_iff]
  simpa only [Point.length_map] using hk

theorem monor_iso {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hx : Tendsto (fun i => s i * (src i).length (X i)) u (𝓝 r))
    (hy : Tendsto (fun i => s i * (src i).length (Y i)) u (𝓝 r))
    {loss : I → ℝ≥0∞} (hl : Tendsto (fun i => s i * loss i) u (𝓝 0))
    (hm : ∀ᶠ i in u, (src i).Monor (X i) (Y i) (loss i)) :
    Nonempty (T.Obj X ≃ₗ[T.target.R] T.Obj Y) := by
  classical
  let p i := (src i).Monor (X i) (Y i) (loss i)
  have h i : (src i).Monor (X i) (Y i) (if p i then loss i else ⊤) := by
    split
    · assumption
    · apply monor_top
  unfold Monor at h
  choose A a b f g hf hg using h
  refine (T.comparison_iso f g hr hx hy (Eventually.of_forall hf) ?_).2.nonempty
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hm] with i hi
  exact mul_le_mul' le_rfl ((hg i).trans (ite_eq_left (show p i from hi)).le)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
