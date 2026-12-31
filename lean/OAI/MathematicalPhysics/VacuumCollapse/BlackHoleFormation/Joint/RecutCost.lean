module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutAPI
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Comparison and coordinate change for cost

The projection certificate is convenient when a recut metric can change
slightly on a growing compactum and data outside the recut vary in AF.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open MeasureTheory
open scoped Pointwise

variable {d d' : Data} {N L c : ℝ} {S K R : Set (V 3)}

lemma Projects.pullback (h : Projects d N S) (hc : 0 < c)
    (e : V 3 ≃L[ℝ] V 3)
    (he : ∀ x, e x ∈ S → ∀ v,
      c ^ 2 * bil (d.h (e x)) (e v) (e v) ≤ bil (d'.h x) v v) :
    Projects d' (c ^ 2 * N) (e ⁻¹' S) := by
  obtain ⟨D, hD, f, hv, hf⟩ := h
  refine ⟨e ⁻¹' D, preimage_mono hD, c • (f ∘ e), ?_, ?_⟩
  · have hi : (c • (f ∘ e)) '' (e ⁻¹' D) = c • (f '' D) := by
      change ((c • ·) ∘ (f ∘ e)) '' _ = _
      rw [image_comp, image_comp, image_preimage_eq _ e.surjective]; rfl
    have hr : Module.finrank ℝ (V 2) = 2 := (Module.finrank_pi ℝ).trans (Fintype.card_fin _)
    rw [ENNReal.ofReal_mul (sq_nonneg _), hi, volume.addHaar_smul_of_nonneg hc.le, hr]
    exact mul_le_mul_right hv _
  · intro x hx
    obtain ⟨hd, hx'⟩ := hf _ hx
    refine ⟨(hd.comp x e.contDiff.contDiffAt).const_smul c, fun v hv => ?_⟩
    refine lt_of_lt_of_le ?_ (he x (hD hx) v)
    rw [(((hd.differentiableAt one_ne_zero).hasFDerivAt.comp x e.hasFDerivAt).const_smul c).fderiv]
    rw [smul_apply, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact mul_lt_mul_of_pos_left (hx' _ ((map_ne_zero_iff _ e.injective).mpr hv)) (sq_pos_of_pos hc)

lemma Projects.compare (h : Projects d N S) (hc : 0 < c)
    (he : ∀ x ∈ S, ∀ v, c ^ 2 * bil (d.h x) v v ≤ bil (d'.h x) v v) :
    Projects d' (c ^ 2 * N) S :=
  h.pullback hc (.refl _ _) he

lemma Cost.pullback (h : Cost d K R L) (hc : 0 < c)
    (e : V 3 ≃L[ℝ] V 3)
    (he : ∀ x, e x ∉ R → ∀ v,
      c ^ 2 * bil (d.h (e x)) (e v) (e v) ≤ bil (d'.h x) v v) :
    Cost d' (e ⁻¹' K) (e ⁻¹' R) (c ^ 2 * L) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨_, mul_lt_mul_of_pos_left hN (sq_pos_of_pos hc), fun Q hK hQ => ?_⟩
  have hK' : K ⊆ e '' Q := (image_preimage_eq K e.surjective).symm.subset.trans (image_mono hK)
  have h' := (h _ hK' (hQ.image e.continuous)).pullback hc e fun x hx => he x hx.2
  have hf : e ⁻¹' frontier (e '' Q) = frontier Q :=
    (e.toHomeomorph.preimage_frontier _).trans
      (congrArg frontier (preimage_image_eq _ e.injective))
  rwa [preimage_sdiff, hf] at h'

/-- Openness in any family with nearby metrics uniformly bounded below
(outside the region one ignores). -/
lemma Cost.stable (h : Cost d K R L)
    {ι : Type*} {l : Filter ι} {q : ι → Data} {f : ι → ℝ}
    (hq : ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ i in l, ∀ x, x ∉ R → ∀ v,
      c * bil (d.h x) v v ≤ bil ((q i).h x) v v)
    (hf : Tendsto f l (𝓝 L)) :
    ∀ᶠ i in l, Cost (q i) K R (f i) := by
  obtain ⟨N, hN, h⟩ := h
  have he : ∀ᶠ c : ℝ in 𝓝[<] 1, L < c ^ 2 * N :=
    ((tendsto_nhdsWithin_of_tendsto_nhds
      ((tendsto_id.pow 2).mul_const N)).eventually (lt_mem_nhds (by simpa using hN)))
  obtain ⟨c, hc, hc0, hc1⟩ :=
    (he.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))).exists
  filter_upwards [hq (c ^ 2) (sq_pos_of_pos hc0) (pow_lt_one₀ hc0.le hc1 (by decide)),
    hf.eventually (gt_mem_nhds hc)] with i hi hi'
  exact ⟨_, hi', fun Q hK hQ => (h Q hK hQ).compare hc0 fun x hx => hi x hx.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
