module

public import OAI.AlgebraicGeometry.Langlands.CFF.Weight

/-! # Leading term for algebraic functions via reduction at Gauss -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NormedField K] [Algebra k K]
  {B : Type} [CommRing B] [Algebra K B]
  {U : Type} [CommRing U] [Algebra k U]

theorem leading (hr : Stability.Represents k K)
    (e : U →+* B) (he : ∀ x, e (algebraMap k U x) = algebraMap K B (algebraMap k K x))
    {a : B} (ha : a ∈ Algebra.adjoin K (range e)) (hn : a ≠ 0) :
    ∃ (d : K) (f : U) (ι : Type) (s : Finset ι) (c : ι → K) (g : ι → U),
      d ≠ 0 ∧ f ≠ 0 ∧ (∀ i ∈ s, ‖c i‖ < 1) ∧
        d • a = e f + ∑ i ∈ s, c i • e (g i) := by
  have es x y : e (x • y) = (algebraMap k K x) • e y := by
    simp [Algebra.smul_def, he]
  let ι := Module.Free.ChooseBasisIndex k U
  let g : Module.Basis ι k U := Module.Free.chooseBasis _ _
  have hs : a ∈ Submodule.span K (range (fun i => e (g i))) := by
    change a ∈ (Algebra.adjoin K _).toSubmodule at ha
    rw [Algebra.adjoin_eq_span] at ha
    refine Submodule.span_le.mpr ?_ ha
    have : Submonoid.closure (range e) ≤ e.range.toSubmonoid :=
      Submonoid.closure_le.mpr (by exact subset_rfl)
    intro x hx
    obtain ⟨y, rfl⟩ := this hx

    have : y ∈ Submodule.span k (range g) := by rw [g.span_eq]; trivial
    obtain ⟨u, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp this
    rw [Finsupp.sum, map_sum]
    change _ ∈ Submodule.span _ _
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [es]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨u, hu⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let s := u.support
  change ∑ i ∈ s, u i • e (g i) = a at hu
  have : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
    hn (by rw [← hu, h, Finset.sum_empty])
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i => ‖u i‖) this
  have hj' : u j ≠ 0 := Finsupp.mem_support_iff.mp hj
  let d := (u j)⁻¹
  have hm : ∀ i ∈ s, ‖d * u i‖ ≤ 1 := by
    intro i hi
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hj'), mul_one]
    exact hmax i hi
  choose! r hr' using fun i hi => hr.2 _ (hm i hi)
  let c i := d * u i - algebraMap k K (r i)
  refine ⟨d, ∑ i ∈ s, r i • g i, ι, s, c, g, inv_ne_zero hj', ?_, hr', ?_⟩
  · intro h
    have hjr : r j = 0 := linearIndependent_iff'.mp g.linearIndependent _ _ h j hj
    simpa [d, hj', hjr] using hr' j hj
  · rw [← hu, Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [es, ← add_smul, show algebraMap k K (r i) + c i = _ from add_sub_cancel ..,
      mul_smul]

end OAI.AlgebraicGeometry.Langlands.CFF
