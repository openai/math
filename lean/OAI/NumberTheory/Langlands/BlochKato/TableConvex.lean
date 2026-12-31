module

public import OAI.NumberTheory.Langlands.BlochKato.DualTable
public import OAI.NumberTheory.Langlands.BlochKato.SimGraph
public import OAI.NumberTheory.Langlands.BTSubspaces
public import OAI.NumberTheory.Langlands.BT.AptAPI

/-!
# Convexity on domains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands

variable {X Y : Type}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
variable {R : X → Y → Prop} {c : ℝ} {x x' : X} {y y' : Y}
variable [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y]

theorem DualTable.graph (h : DualTable c R) : SimGraph c (relClose R) where
  pos := h.pos
  dist_scale p q := h.close.similarity p q
  closed := isClosed_closure

variable [BT.AptAPI.{0}] [CompleteSpace X] [CAT0 X]

theorem convex_bt_sub (S : BT.Subspace X) (hc : IsClosed {x | S.has x}) :
    GeoConvex {x | S.has x} := by
  have : CompleteSpace S.Pt := hc.completeSpace_coe
  have := BTMetric.rankCC S.Pt
  have := BT.cat S.Pt
  intro x hx y hy t _ _
  let p : S.Pt := ⟨x,hx⟩
  let q : S.Pt := ⟨y,hy⟩
  have e : interp x y t = (interp p q t).val := by
    exact (isometry_subtype_coe.interp p q t).symm
  rw [e]
  exact (interp p q t).property

theorem DualTable.dom_convex [CompleteSpace Y] (h : DualTable c R) :
    GeoConvex (relDom (relClose R)) := by
  let S : BT.Subspace X := {
    has x := ∃ y, relClose R x y
    sup := by rintro _ _ ⟨_,p⟩ ⟨_,q⟩; exact ⟨_,h.close.sup p q⟩
    inf := by rintro _ _ ⟨_,p⟩ ⟨_,q⟩; exact ⟨_,h.close.inf p q⟩
    shifted := by rintro _ ⟨_,p⟩ t; exact ⟨_,h.close.slide p t⟩ }
  exact convex_bt_sub S h.graph.dom_closed

end OAI.NumberTheory.Langlands.BlochKato
