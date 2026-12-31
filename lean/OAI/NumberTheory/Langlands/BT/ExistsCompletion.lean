module

public import OAI.NumberTheory.Langlands.BT.LimitDefs
import OAI.NumberTheory.Langlands.BT.LimitExists
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.BTSubspaces

/-!
# Completion of a BT lattice

Existence of a BT lattice realizing the completion, via a closed subspace of
a tight ultrapower.
-/

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.BT

universe u

variable {X : Type u} [Zero X] [Lattice X] [Ranked X] [BT X]
variable {Y : Type*} [Zero Y] [Lattice Y] [Ranked Y] [BT Y]

/-- Pointed embedding. -/
public structure Embeds (f : X → Y) : Prop where
  mass : mass Y = mass X
  zero : f 0 = 0
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  rk (x) : rk (f x) = rk x
  shift (x t) : f (shift x t) = shift (f x) t

variable {f : X → Y}

public theorem Embeds.gap (h : Embeds f) (x y) : gap (f x) (f y) = gap x y := by
  simp [Langlands.gap, ← h.inf, h.rk]

public theorem Embeds.isometry [MetricSpace X] [MetricSpace Y] [BTMetric X] [BTMetric Y]
    (h : Embeds f) : Isometry f :=
  Isometry.of_dist_eq fun x y => by simp [dist_eq_d₂, d₂, ← h.shift, h.gap]

variable (X) in
private theorem exists_complete : ∃ Y : Space.{u}, CompleteSpace Y ∧ ∃ f : X → Y, Embeds f := by
  let := metricSpace X
  let v := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨Y, ⟨L⟩⟩ := exists_limit (u := v) (X := fun _ => X) tendsto_const_nhds tendsto_const_nhds
  have : CompleteSpace (Full v (fun _ => X)) :=
    UltraLimit.completeSpace_of_ci ⟨id, tendsto_id'.mpr (Ultrafilter.of_le _)⟩
  choose f hf using fun x : X => (L.rep_iff (fun _ => x)).mpr ⟨_,Eventually.of_forall (fun _ => le_rfl)⟩
  exact ⟨Y,L.completeSpace,f,{
    mass := tendsto_nhds_unique L.tendsto_mass tendsto_const_nhds
    zero := (hf 0).unique L.rep_zero
    inf x y := (hf _).unique (L.rep_inf (hf x) (hf y))
    sup x y := (hf _).unique (L.rep_sup (hf x) (hf y))
    rk x := tendsto_nhds_unique (L.tendsto_rk (hf x)) tendsto_const_nhds
    shift x t := (hf _).unique (L.rep_shift (hf x) t)
  }⟩

variable (X) in
/-- Existence of a completion. -/
public theorem exists_completion :
    ∃ Y : Space.{u}, CompleteSpace Y ∧ ∃ f : X → Y, Embeds f ∧ DenseRange f := by
  obtain ⟨Y,hc,f,h⟩ := exists_complete X
  have := BTMetric.topologicalLattice Y
  let S : Subspace Y := {
    has := (· ∈ closure (range f))
    sup hx hy := map_mem_closure₂ continuous_sup hx hy (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact ⟨_, h.sup x y⟩)
    inf hx hy := map_mem_closure₂ continuous_inf hx hy (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact ⟨_, h.inf x y⟩)
    shifted hx t := map_mem_closure (f := fun x => shift x t)
      (BTMetric.continuous_shift.comp (continuous_id.prodMk (continuous_const (y := t))))
      hx (by rintro _ ⟨x,rfl⟩; exact ⟨_, h.shift x t⟩)
  }
  have hs y : S.has y ↔ y ∈ closure (range f) := Iff.rfl
  clear_value S
  let g (x : X) : S.Pt := ⟨f x,(hs _).mpr (subset_closure (mem_range_self _))⟩
  let : Zero S.Pt := ⟨g 0⟩
  have ed : Embeds g := {
    mass := h.mass
    zero := rfl
    inf x y := Subtype.ext (h.inf x y)
    sup x y := Subtype.ext (h.sup x y)
    rk := h.rk
    shift x t := Subtype.ext (h.shift x t)
  }
  have cs : CompleteSpace S.Pt := by
    have cl : IsClosed {y | S.has y} := by simp [hs]
    exact cl.completeSpace_coe
  have dr : DenseRange g := by
    intro y
    rw [closure_subtype, ← range_comp]
    exact (hs _).mp y.property
  exact ⟨{ Pt := S.Pt },cs,g,ed,dr⟩

end OAI.NumberTheory.Langlands.BT
