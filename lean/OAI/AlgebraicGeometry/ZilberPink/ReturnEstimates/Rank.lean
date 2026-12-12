module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Components
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Fiber
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper

/-!
# Dimension of a hull

The number of parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Topology Filter Set AG

theorem subset_zcl_of_germ {X : Type} [Var X] {s t : Set X} {x : X}
    (hi : ZI s) (hk : ZK s) (hx : x ∈ s) (ht : t ∈ 𝓝[s] x) :
    s ⊆ zcl t := by
  by_contra hn
  have h := hi.subset_zcl_inter zc_zcl.compl (not_subset.mp hn) hx
  rw [← (hk.inter zc_zcl.zk.compl).closure_eq, mem_closure_iff_frequently] at h
  obtain ⟨y,⟨hy,hyn⟩,hyt⟩ := (h.and_eventually (eventually_nhdsWithin_iff.mp ht)).exists
  exact hyn (subset_zcl (hyt hy))

variable {ι : Type}

theorem zcl_pi_of_germ [Finite ι] {x : ι → ℂ} {s} (h : s ∈ 𝓝 x) :
    zcl s = univ :=
  eq_univ_of_univ_subset
    (subset_zcl_of_germ (zi_univ_pi_complex _) zk_univ (mem_univ x) (mem_nhdsWithin_of_mem_nhds h))

namespace Root

variable [Fintype ι] (r : Root ι)
variable {x : ι → ℂ} {s : Set (ι → ℂ)}

theorem qmorph_param : QMorph r.param :=
  QMorph.pi fun _ => QMorph.id.apply _

theorem param_open (hx : x ∈ r.base) (hs : s ∈ 𝓝[r.base] x) :
    r.param '' s ∈ 𝓝 (r.param x) := by
  obtain ⟨g,h⟩ := r.exists_stem hx
  filter_upwards [h.right, h.tendsto.eventually hs] with t he ht using ⟨_,ht,he⟩

theorem zcl_param (hx : x ∈ r.base) : zcl (r.param '' r.hull x) = univ :=
  zcl_pi_of_germ (r.param_open hx (r.hull_germ hx))

theorem dimZ_hull (hx : x ∈ r.base) : dimZ (r.hull x) = Fintype.card r.σ := by
  rw [r.hull_eq_zcl_component hx, dimZ_zcl,
    ← r.qmorph_param.morph.dimZ_image_countable r.zlc_base.zk
      (connectedComponentIn_subset ..) (fun t _ => (r.fiber_finite t).countable),
    ← dimZ_zcl,
    zcl_pi_of_germ (r.param_open hx (r.component_germ hx)),
    dimZ_univ_pi_complex, Nat.card_eq_fintype_card]

theorem params_empty (hx : x ∈ r.base) (h : (r.hull x).Finite) : IsEmpty r.σ := by
  rwa [← dimZ_eq_zero, r.dimZ_hull hx, Fintype.card_eq_zero_iff] at h

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
