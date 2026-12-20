module

public import OAI.NumberTheory.ShaFiniteness.Flags.Convex
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
# Reflection along a positive-scale embedding

An embedding up to scaling by a positive factor identifies flags
with flags having all cuts in its range.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology MeasureTheory

variable {L M : Type*} [RankLat L] [RankLat M]
  {c : ℝ} {f : L → M}

namespace Embed
variable (p : Embed c f) (hc : 0 < c)
include p hc

lemma le_iff {x y : L} : f x ≤ f y ↔ x ≤ y := by
  rw [← inf_eq_left, ← inf_eq_left (a := x), ← p.inf]
  exact (p.injective hc).eq_iff

lemma antilipschitz : AntilipschitzWith (c⁻¹.toNNReal) f := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), p.dist_eq,
    inv_mul_cancel_left₀ hc.ne']

lemma isClosedEmbedding : Topology.IsClosedEmbedding f :=
  (p.antilipschitz hc).isClosedEmbedding p.toPush.lipschitz.uniformContinuous

lemma isFil_iff (u : ℝ → L) : IsFil (f ∘ u) ↔ IsFil u := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, p.toPush.isFil⟩
  · exact fun _ _ hab => (p.le_iff hc).mp (h.anti hab)
  · exact fun t => (p.isClosedEmbedding hc).isInducing.tendsto_nhds_iff.mpr (h.left t)
  · refine (h.tail.const_mul c⁻¹).congr (.of_forall fun t => ?_)
    have : tailLen (f ∘ u) t = c * tailLen u t := by
      simp only [tailLen, Function.comp_apply, p.len_eq, p.total_eq, mul_sub, mul_ite, mul_zero]
    dsimp
    rw [this, mul_left_comm _ c, inv_mul_cancel_left₀ hc.ne']

lemma pushF_injective : Function.Injective (pushF f) := by
  intro x y h
  refine cut_ext fun t => p.injective hc ?_
  rw [← p.toPush.cut_pushF, ← p.toPush.cut_pushF, h]

lemma mem_range_pushF {y : F M} : y ∈ range (pushF f) ↔ ∀ t, cut y t ∈ range f := by
  constructor
  · rintro ⟨x,rfl⟩ t
    rw [p.toPush.cut_pushF]
    exact mem_range_self _
  · intro h
    choose u hu using h
    have hf : IsFil u := (p.isFil_iff hc u).mp (by
      rw [show f ∘ u = cut y from funext hu]
      exact isFil_cut y)
    refine ⟨assemble (F L) u, cut_ext fun t => ?_⟩
    rw [p.toPush.cut_pushF, cut_assemble hf]
    exact hu t

lemma mem_range_pushF_of_ae {y : F M} (hy : ∀ᵐ t, cut y t ∈ range f) :
    y ∈ range (pushF f) := by
  refine (p.mem_range_pushF hc).mpr fun t =>
    (p.isClosedEmbedding hc).isClosed_range.mem_of_frequently_of_tendsto ?_ ((isFil_cut y).left t)
  intro h
  obtain ⟨a,ha,h'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp h
  obtain ⟨b,hb,ab,bt⟩ := (Measure.dense_of_ae hy).exists_between ha
  exact h' ⟨ab,bt.le⟩ hb

lemma simple_pushF_iff {x : F L} : Simple (pushF f x) ↔ Simple x := by
  refine ⟨fun hx => ?_, fun h => h.pushF p.toPush⟩
  refine Set.Finite.of_finite_image ?_ (p.injective hc).injOn
  rw [← range_comp,
    show f ∘ cut x = cut (pushF f x) from (funext (p.toPush.cut_pushF x)).symm]
  exact hx.finite

lemma simpleOn_pushF_iff {D : Set M} {x : F L} :
    SimpleOn D (pushF f x) ↔ SimpleOn (f ⁻¹' D) x := by
  constructor
  · exact fun h => ⟨(p.simple_pushF_iff hc).mp h.simple, fun t =>
      show f (cut x t) ∈ D from p.toPush.cut_pushF x t ▸ h.mem t⟩
  · exact fun h => ⟨(p.simple_pushF_iff hc).mpr h.simple, fun t => by
      rw [p.toPush.cut_pushF]; exact h.mem t⟩

end Embed
end OAI.NumberTheory.ShaFiniteness
