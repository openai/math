module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Local boundedness and joint continuity
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands

lemma tendsto_apply_clm_bounded {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter α} {x : α → E} {y : E} {z : F} {T : α → E →L[𝕜] F} {C : ℝ}
    (hb : ∀ᶠ a in l, ‖T a‖ ≤ C) (h : Tendsto (fun a => T a y) l (𝓝 z))
    (hx : Tendsto x l (𝓝 y)) : Tendsto (fun a => T a (x a)) l (𝓝 z) := by
  have h0 : Tendsto (fun a => T a (x a - y)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun a => C * ‖x a - y‖) ?_ ?_
    · filter_upwards [hb] with a ha
      exact ((T a).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    · simpa using (hx.sub_const y).norm.const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using h0.add h

namespace HilbRep

variable {G α : Type*} [Group G] [TopologicalSpace G] (π : HilbRep G)

lemma bound_of_isCompact {s : Set G} (hs : IsCompact s) :
    ∃ C, ∀ g ∈ s, ‖π.ρ g‖ ≤ C := by
  have h (x : π) : ∃ C, ∀ g : s, ‖π.ρ g x‖ ≤ C := by
    obtain ⟨C, h⟩ := hs.exists_bound_of_continuousOn (π.continuous_ρ x).continuousOn
    exact ⟨C, fun g => h _ g.property⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun g : s => π.ρ g) h
  exact ⟨C, fun g hg => hC ⟨g, hg⟩⟩

variable {π} in
lemma Unitary.continuous_uncurry_ρ (h : π.Unitary) :
    Continuous (fun p : G × π => π.ρ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p =>
    tendsto_apply_clm_bounded (Eventually.of_forall fun q => h.opNorm_le q.1)
      ?_ continuous_snd.continuousAt
  exact ((π.continuous_ρ p.2).comp continuous_fst).tendsto p

variable [WeaklyLocallyCompactSpace G]

lemma eventually_bounded (g : G) : ∃ C, ∀ᶠ h in 𝓝 g, ‖π.ρ h‖ ≤ C := by
  obtain ⟨s, hs, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨C, h⟩ := π.bound_of_isCompact hs
  exact ⟨C, (eventually_mem_set.mpr hg).mono h⟩

lemma tendsto_ρ_apply {l : Filter α} {g : α → G} {g₀ : G} {x : α → π} {x₀ : π}
    (hg : Tendsto g l (𝓝 g₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun a => π.ρ (g a) (x a)) l (𝓝 (π.ρ g₀ x₀)) := by
  obtain ⟨C, hC⟩ := π.eventually_bounded g₀
  exact tendsto_apply_clm_bounded (T := fun a => π.ρ (g a)) (hg.eventually hC)
    (((π.continuous_ρ x₀).tendsto g₀).comp hg) hx

variable [TopologicalSpace α] {g : α → G} {x : α → π}

lemma continuousAt_ρ_apply {a : α} (hg : ContinuousAt g a) (hx : ContinuousAt x a) :
    ContinuousAt (fun t => π.ρ (g t) (x t)) a :=
  π.tendsto_ρ_apply hg hx

lemma continuous_ρ_apply (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun t => π.ρ (g t) (x t)) :=
  continuous_iff_continuousAt.mpr fun _ => π.continuousAt_ρ_apply hg.continuousAt hx.continuousAt

lemma continuous_uncurry_ρ : Continuous (fun p : G × π => π.ρ p.1 p.2) :=
  π.continuous_ρ_apply continuous_fst continuous_snd

end HilbRep

end OAI.NumberTheory.Langlands
