module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BoundaryFrames
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Sector
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DepthRemoval

/-!
# Extension from moderate growth
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

section
variable {E : Type} [TopologicalSpace E]

/-- Putative value at the boundary. -/
def extendValue (C : SNCModel V) [Nonempty E] (v : s.D → E) (x : C.T) :=
  limUnder (C.above x) v

variable [Plots E] {v : s.D → E}

def Covered (C : SNCModel V) (v : s.D → E) (x : C.T) : Prop :=
  ∃ g : C.T → E, HolAt g x ∧ v =ᶠ[C.above x] (fun d => g (C.p d))

namespace Covered

lemma eventually (h : C.Covered v x) : ∀ᶠ y in 𝓝 x, C.Covered v y := by
  obtain ⟨g,hg,e⟩ := h
  exact (hg.eventually.and (C.eventually_eventually e)).mono fun _ hy => ⟨g,hy⟩

variable [T2Space E] [Nonempty E]

lemma tendsto (h : C.Covered v x) : Tendsto v (C.above x) (𝓝 (C.extendValue v x)) := by
  obtain ⟨g,hg,e⟩ := h
  have t := (hg.continuousAt.tendsto.comp (C.tendsto_above x)).congr' e.symm
  rwa [extendValue,t.limUnder_eq]

lemma value {d} (h : C.Covered v (C.p d)) : C.extendValue v (C.p d) = v d :=
  tendsto_nhds_unique (h.tendsto.mono_left (pure_le_nhds _ |>.trans (C.nhds_le d)))
    (tendsto_pure_nhds _ _)

omit [Nonempty E] in
lemma hol (h : C.Covered v x) {f : C.T → E}
    (hv : ∀ᶠ y in 𝓝 x, Tendsto v (C.above y) (𝓝 (f y))) : HolAt f x := by
  obtain ⟨g,hg,e⟩ := h
  apply hg.congr
  filter_upwards [hg.eventually,C.eventually_eventually e,hv] with y hy eq ht
  exact tendsto_nhds_unique ((hy.continuousAt.tendsto.comp (C.tendsto_above y)).congr'
    (EventuallyEq.symm eq)) ht

end Covered
end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [Plots E] [IsHolModel E] [CompleteSpace E]

private lemma SNCChart.extension {I : Type} [Fintype I] {z : C.T → I → ℂ} {b}
    (h : C.SNCChart z b x) (v : s.D → E) (hv : ∀ᶠ d in C.above x, HolAt v d)
    (hs : Soft (C.above x) s.radius v)
    (he : ∀ᶠ d in C.above x, ∀ g ∈ V.Γ, v (g • d) = v d) :
    C.Covered v x := by
  obtain ⟨f,hf,ef⟩ := h.sector (fun _ => false)
  have pt : Tendsto C.p (C.above x) (𝓝[range C.u] x) := by rw [← map_above]; exact le_rfl
  have ft := C.tendsto_iff.mpr
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (ef.mono fun _ hy => hy.1.symm))
  have eq : v =ᶠ[C.above x] (fun d => v (f (C.p d))) := by
    filter_upwards [he,pt.eventually ef] with d hd e
    obtain ⟨g,hg,eg⟩ := (C.fiber _ _).mp e.1.symm
    exact (hd g hg).symm.trans (congrArg v eg)
  have hol : ∀ᶠ y in 𝓝[range C.u] x, HolAt (v ∘ f) y := by
    rw [← map_above,eventually_map]
    filter_upwards [hv,above_eventually eq] with d hd ed
    exact (C.holIsoAt d).regAt_comp_iff.mp (hd.congr ed)
  let i := localInv z x
  let q := 𝓝[away b] (z x)
  have zi : z ∘ i =ᶠ[q] id := (localInv_right h.iso).filter_mono nhdsWithin_le_nhds
  have it : Tendsto i q (𝓝[range C.u] x) := by
    have t := (tendsto_localInv h.iso).mono_left (show q ≤ _ from nhdsWithin_le_nhds)
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ t
    filter_upwards [t.eventually h.base, zi, eventually_mem_nhdsWithin] with y hy e a
    exact hy.mpr (show (z ∘ i) y ∈ away b by simpa only [e])
  have hi := (holIsoAt_localInv h.iso).holAt.eventually.filter_mono
    (show q ≤ _ from nhdsWithin_le_nhds)
  have soft : Soft q (depth b) (fun w => v (f (i w))) :=
    (hs.pull ft hf).pull it (Soft.self.congr (zi.symm.fun_comp (depth b)))
  obtain ⟨u,hu,eu⟩ := remove_depth
    (((it.eventually hol).and hi).mono fun _ hy => holAt_iff.mp (hy.1.comp hy.2)) soft
  have zt : Tendsto (fun d => z (C.p d)) (C.above x) q :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h.iso.holAt.continuousAt.tendsto.comp (C.tendsto_above x)) h.away_above
  refine ⟨_, (holAt_iff.mpr hu).comp h.iso.holAt, eq.trans ?_⟩
  exact (((localInv_left h.iso).symm.comp_tendsto (C.tendsto_above x)).fun_comp (v ∘ f)).trans
    (eu.symm.comp_tendsto zt)

lemma covered_of_soft {v : s.D → E} (hv : ∀ᶠ d in C.above x, HolAt v d)
    (hs : Soft (C.above x) s.radius v)
    (he : ∀ᶠ d in C.above x, ∀ g ∈ V.Γ, v (g • d) = v d) :
    C.Covered v x := by
  obtain ⟨_,_,_,_,h⟩ := C.exists_sncChart x
  exact h.extension v hv hs he

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
