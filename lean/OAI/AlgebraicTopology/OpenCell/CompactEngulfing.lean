module

public import OAI.AlgebraicTopology.OpenCell.RadialCompression
public import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

@[expose] public section
/-!
Local-to-ambient compression and Brown engulfing.
-/
noncomputable section
namespace AlgebraicTopology.OpenCell
open Filter Set Function Topology Metric Bornology
section Extend
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
variable {e : E → X}
open Classical in
def push (e : E → X) (F : E ≃ₜ E) (x : X) : X :=
  if h : x ∈ range e then e (F h.choose) else x

omit [TopologicalSpace X] [T2Space X] in
theorem push_in (hi : Injective e) (F : E ≃ₜ E) (x : E) : push e F (e x) = e (F x) := by
  have h : e x ∈ range e := mem_range_self _
  rw [push, dite_eq_left h, hi h.choose_spec]
omit [TopologicalSpace X] [T2Space X] in
theorem push_out {x : X} (hx : x ∉ range e) (F : E ≃ₜ E) : push e F x = x := dite_eq_right hx
omit [TopologicalSpace X] [T2Space X] in
theorem push_left (hi : Injective e) (F : E ≃ₜ E) :
    LeftInverse (push e F.symm) (push e F) := by
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨x, rfl⟩ := hx; rw [push_in hi, push_in hi]; simp
  · rw [push_out hx, push_out hx]
omit [TopologicalSpace X] [T2Space X] in
theorem push_off {K : Set E} {F : E ≃ₜ E} (hi : Injective e)
    (h : ∀ x, x ∉ K → F x = x) {x : X} (hx : x ∉ e '' K) : push e F x = x := by
  by_cases hy : x ∈ range e
  · obtain ⟨x, rfl⟩ := hy; rw [push_in hi, h x fun hk => hx (mem_image_of_mem e hk)]
  · exact push_out hy _
theorem push_cont {K : Set E} {F : E ≃ₜ E} (he : IsOpenEmbedding e)
    (hK : IsCompact K) (h : ∀ x, x ∉ K → F x = x) : Continuous (push e F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨x, rfl⟩ := hx
    unfold ContinuousAt Tendsto
    rw [← he.map_nhds_eq, map_map, push_in he.injective]
    have eq : push e F ∘ e = e ∘ F := funext (push_in he.injective F)
    rw [eq]
    exact (he.continuous.comp F.continuous).continuousAt
  · apply continuousAt_id.congr_of_eventuallyEq
    have nx : x ∉ e '' K := fun h => hx (image_subset_range _ _ h)
    filter_upwards [(hK.image he.continuous).isClosed.isOpen_compl.mem_nhds nx] with y hy
    exact push_off he.injective h hy

theorem extends_of_compact_support {K : Set E} {F : E ≃ₜ E} (he : IsOpenEmbedding e)
    (hK : IsCompact K) (h : ∀ x, x ∉ K → F x = x) :
    ∃ H : X ≃ₜ X, H ∘ e = e ∘ F ∧ ∀ x : X, x ∉ e '' K → H x = x := by
  exact ⟨ {
    toFun := push e F
    invFun := push e F.symm
    left_inv := push_left he.injective _
    right_inv := push_left he.injective _
    continuous_toFun := push_cont he hK h
    continuous_invFun := push_cont he hK (fun x hx => F.symm_apply_eq.mpr (h x hx).symm) },
    funext (push_in he.injective F), fun _ hx => push_off he.injective h hx⟩
end Extend
section Engulf
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X] {e f : E → X}
omit [T2Space X] in
lemma symm_off {H : X ≃ₜ X} {s : Set X} (h : EqOn H _root_.id sᶜ) :
    EqOn H.symm _root_.id sᶜ := fun _y hy => H.symm_apply_eq.mpr (h hy).symm
omit [T2Space X] in
lemma preserves_of_supported {H : X ≃ₜ X} {s : Set X} (h : EqOn H _root_.id sᶜ) :
    MapsTo H s s := by
  intro x hx
  by_contra hy
  exact hy ((H.injective (show H (H x) = H x from h hy)).symm ▸ hx)
/-- Compress a compact set in a chart while fixing a small ball and everything off the chart. -/
theorem chart_compress (he : IsOpenEmbedding e) {K : Set X}
    (hk : IsCompact K) (hke : K ⊆ range e) {a r : ℝ} (ha : 0 < a) (har : a < r) :
    ∃ H : X ≃ₜ X, MapsTo H K (e '' closedBall 0 r) ∧ EqOn H id (e '' closedBall 0 a)
       ∧ EqOn H id (range e)ᶜ := by
  have hpre : IsCompact (e ⁻¹' K) := he.toIsEmbedding.isCompact_iff.mpr (by
    rwa [image_preimage_eq_of_subset hke])
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hpre.isBounded
  obtain ⟨F, Fa, Fd, Fcomp⟩ := exists_radial_compress E ha har (le_max_left r R)
    (lt_add_one (max r R))
  obtain ⟨H, heq, hoff⟩ := extends_of_compact_support (K := closedBall 0 (max r R + 1)) he
    (isCompact_closedBall ..) (fun x hx => Fd x (by simp at hx; exact hx.le))
  refine ⟨H, ?_, ?_, fun x hx => hoff x fun h => hx (image_subset_range _ _ h)⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := hke hx
    exact ⟨F x, Fcomp (closedBall_subset_closedBall (le_max_right r R) (hR hx)), (congr_fun heq x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    change H (e x) = e x
    simpa [Fa x (by simpa using hx)] using (show H (e x) = e (F x) from congrFun heq x)

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space X] in
theorem recenter (x : X) (h : x ∈ range f) (hf : IsOpenEmbedding f) :
    ∃ g : E → X, g 0 = x ∧ IsOpenEmbedding g ∧ range g = range f := by
  obtain ⟨x, rfl⟩ := h
  let H := Homeomorph.addRight x
  refine ⟨f ∘ H, by simp [H], hf.comp H.isOpenEmbedding, ?_⟩
  rw [range_comp, H.surjective.range_eq, image_univ]

/-- Relative Brown engulfing: push the compact `L` into the chart `e` while freezing
an arbitrary compact `K` there, if `L` and `e` are both in a larger chart. -/
theorem engulf (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f) (hef : range e ⊆ range f)
    {K L : Set X} (hk : IsCompact K) (hK : K ⊆ range e) (hl : IsCompact L)
    (hL : L ⊆ range f) :
    ∃ H : X ≃ₜ X, MapsTo H L (range e) ∧ EqOn H id K ∧ EqOn H id (range f)ᶜ := by
  obtain ⟨g, hg0, hg, hgf⟩ := recenter _ (hef (mem_range_self 0)) hf
  rw [← hgf] at hef hL ⊢
  have mem : g ⁻¹' range e ∈ 𝓝 0 := hg.continuous.continuousAt.preimage_mem_nhds
    (he.isOpen_range.mem_nhds (hg0.symm ▸ mem_range_self 0))
  obtain ⟨r,hr, hr'⟩ := Metric.mem_nhds_iff.mp mem -- choose 2r?
  obtain ⟨b, hb, hbr⟩ := exists_between hr
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have mem : e ⁻¹' (g '' closedBall 0 a) ∈ 𝓝 0 := he.continuous.continuousAt.preimage_mem_nhds
    (hg0 ▸ (hg.image_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 ha)))
  obtain ⟨w, hw, hwb⟩ := Metric.mem_nhds_iff.mp mem
  obtain ⟨z, hz, hzw⟩ := exists_between hw
  obtain ⟨y, hy, hyz⟩ := exists_between hz
  obtain ⟨D, hDK, _, hDi⟩ := chart_compress he hk hK hy hyz
  have hDg : EqOn D id (range g)ᶜ := hDi.mono (compl_subset_compl.mpr hef)
  obtain ⟨G, hGL, hGK, hGi⟩ := chart_compress hg (hl.image D.continuous)
    (image_subset_iff.mpr ((preserves_of_supported hDg).mono_left hL)) ha hab
  refine ⟨(D.trans G).trans D.symm, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, h⟩ := hGL (mem_image_of_mem D hx)
    change D.symm (G (D x)) ∈ _
    rw [← h]
    exact preserves_of_supported (symm_off hDi)
      (hr' (closedBall_subset_ball hbr hy))
  · intro x hx
    change D.symm (G (D x)) = x
    have : D x ∈ g '' closedBall 0 a := by
      obtain ⟨z, hz, rfl'⟩ := hDK hx
      rw [← rfl']
      exact hwb (closedBall_subset_ball hzw hz)
    rw [hGK this]; simp
  · intro x hx
    change D.symm (G (D x)) = _
    rw [hDg hx]
    change D.symm (G x) = _
    rw [hGi hx]
    exact symm_off hDg hx
end Engulf
end AlgebraicTopology.OpenCell

end

end

end OAI
