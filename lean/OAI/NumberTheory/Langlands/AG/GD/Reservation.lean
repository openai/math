module

public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.GD.Stable
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-! # Transport of invariant closed subsets along roofs -/

public section
namespace OAI.NumberTheory.Langlands.AG.GD

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma restrict_arr_fpqc (G : GD X) {f : Y ⟶ X} (h : FpqcSurj f) :
    FpqcSurj (G.restrictMap f).arr := by
  intro A a
  refine ((h (G.src.app a)).and (h (G.tgt.app a))).mono ?_
  rintro _ φ ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  exact ⟨⟨x,y,G.arr.map φ a,(G.src.naturality φ a).trans hx.symm,
    (G.tgt.naturality φ a).trans hy.symm⟩,rfl⟩

namespace Roof

open Langlands

variable (r : Roof G H) {s : Set Y.Pt}

lemma trace_src (h : H.Stable s) :
    ptMap r.src ⁻¹' r.preimage s = ptMap r.tgt ⁻¹' s := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro p ⟨q,b,e⟩
  obtain ⟨t,rfl,rfl⟩ := (pb.isPullback ..).exists_pt q p e
  cases t with
  | point A x a =>
    let y : r.gd.arr A :=
      ⟨x.1.1,x.1.2,_,⟨(G.edge_id _).src,(G.edge_id _).tgt.trans x.2⟩⟩
    exact (h.preimage r.map (point y a)).mp b


lemma trace_stable (h : H.Stable s) : G.Stable (r.preimage s) := by
  intro a
  obtain ⟨b,rfl⟩ := (restrict_arr_fpqc G r.cover).pt a
  rw [Map.pt_src,Map.pt_tgt]
  change ptMap r.gd.src b ∈ ptMap r.src ⁻¹' r.preimage s ↔
    ptMap r.gd.tgt b ∈ ptMap r.src ⁻¹' r.preimage s
  rw [r.trace_src h]
  exact h.preimage r.map b

lemma trace_closed (h : H.Stable s) (c : IsClosed s) :
    IsClosed (r.preimage s) :=
  r.cover.joint.isClosed _ (by
    rintro _
    rw [r.trace_src h]
    exact c.preimage (continuous_ptMap _))

end Roof

end OAI.NumberTheory.Langlands.AG.GD
