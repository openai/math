module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Subtype
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Homotopy.Lifting
import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts.FiniteMaps

/-!
# Paths into Zariski-opens

Follows from `OAI.NumberTheory.Transcendence.IteratedPeriods.Cartography.Crossing` (`Tiles.move_paths`).
LegendreExistence homeo argument adapted from PeriodRelations.Hyperlog.AbyssBent path_surj.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open Set Function _root_.AlgebraicGeometry

section
variable {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

private def Full (f : C(A,B)) :=
  ∀ x y, Surjective (fun p : Path.Homotopic.Quotient x y => p.map f)

private lemma Full.comp {g : C(B,D)} {f : C(A,B)} (hg : Full g) (hf : Full f) :
    Full (g.comp f) := by
  intro x y p
  obtain ⟨q,rfl⟩ := hg _ _ p
  obtain ⟨r,rfl⟩ := hf _ _ q
  exact ⟨r,by obtain ⟨_⟩ := r; rfl⟩

private lemma Full.homeo (e : A ≃ₜ B) : Full ⟨e,e.continuous⟩ := by
  rintro x y ⟨g⟩
  let h : Path x y := (g.map e.symm.continuous).cast (e.left_inv x).symm (e.left_inv y).symm
  refine ⟨.mk h, ?_⟩
  have : h.map e.continuous = g := by ext t; exact e.right_inv _
  exact congrArg Path.Homotopic.Quotient.mk this
end

variable {X Y : Type} [Var X] [Var Y] [Smooth (model Y).π]

lemma OpenImm.paths_surjective {f : X → Y} (hf : OpenImm f) (x y : X) :
    Surjective (fun p : Path.Homotopic.Quotient x y => p.map ⟨f,hf.morph.continuous⟩) := by
  have := hf.prop
  suffices Full ⟨f,hf.morph.continuous⟩ from this x y
  have m : Full (hf.morph.arrow.an (Sp.pt (.id ℂ))) :=
    OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts.move_paths _
  have c := (Full.homeo (pointsHomeo Y).symm).comp (m.comp (Full.homeo (pointsHomeo X)))
  convert c using 1
  ext t
  change f t = onPts hf.morph.arrow t
  rw [hf.morph.onPts_arrow]

lemma ZO.path_cover {U : Set Y} (h : ZO U) {D : Type} [TopologicalSpace D] {f : D → Y}
    (hf : IsCoveringMap f) [PathConnectedSpace D] (hne : (f ⁻¹' U).Nonempty) :
    IsPathConnected (f ⁻¹' U) := by
  refine isPathConnected_iff.mpr ⟨hne, fun x hx y hy => ?_⟩
  have : Fact (ZLC U) := ⟨h.zlc⟩
  let p : Path.Homotopic.Quotient x y := .mk (PathConnectedSpace.somePath ..)
  obtain ⟨⟨q⟩,e⟩ := h.openImm_val.paths_surjective ⟨f x,hx⟩ ⟨f y,hy⟩
    (p.map ⟨f,hf.continuous⟩)
  let r : Path (f x) (f y) := q.map continuous_subtype_val
  have t : hf.monodromy (.mk r) ⟨x,rfl⟩ = ⟨y,rfl⟩ := by
    change Path.Homotopic.Quotient.mk r = _ at e
    rw [e]
    exact hf.monodromy_map p
  exact ⟨⟨hf.liftPath r x r.source, hf.liftPath_zero .., congrArg Subtype.val t⟩,
    fun u => show f (hf.liftPath r x r.source u) ∈ U from
       Set.mem_of_eq_of_mem (congrFun (hf.liftPath_lifts r x r.source) u) (q u).property⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
