import OAI.Geometry.ExoticSphere.CableGluing

/-!
The western boundary is connected. A continuous Boolean function is constant on each piece, and the
torus identifications make these constants agree.
-/

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Manifold ContDiff Function _root_.Topology
open Function Set ExoticSphere Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Lattice.CircleProduct Lattice.CableFilling Lattice.CollarWidth
  Bars Bars.Pairing
namespace Lattice.West.Boundary
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6144
local notation "up"=> Lattice.AttachingRegions.BoundaryGluing.projection West.attachment
local notation "Horizon"=> Lattice.AttachingRegions.BoundaryGluing.quotient West.attachment

lemma seam_eq (i : Slot) (x : Manifold.TorusModel.Torus) :
    up (AttachingRegions.body.collar.boundary (AttachingRegions.charts.chart (source.index i) x)) =
      up (AttachingRegions.body.collar.boundary (AttachingRegions.charts.chart (target.index i)
          ((target.matrix i).act x))) := by
  have k :
      AttachingRegions.charts.chart (source.index i) x = AttachingRegions.gluing.left
        (slotCharts.chart i x) :=
    ((AttachingRegions.realizes_gluing.src.map_chart i x).trans
        (congrArg (AttachingRegions.charts.chart (source.index i)) (TorusMatrix.one_act x))).symm
  have l :
      AttachingRegions.gluing.right (slotCharts.chart i x) = AttachingRegions.charts.chart
        (target.index i) ((target.matrix i).act x) :=
    AttachingRegions.realizes_gluing.dest.map_chart i x
  rw [k, ←l]; exact ((Horizon).model.identifies _)

private def valueAtSeam (g : West.Boundary→Bool) (i : AttachingRegions.Port) :=
  g (up (AttachingRegions.body.collar.boundary (AttachingRegions.charts.chart i 1)))

private lemma bool_const_on_image {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    [PreconnectedSpace α] (f : α→β) (c : Continuous f) (g : β→Bool) (t : Continuous g) (x y : α) :
    g (f x) = g (f y) := by
 apply IsLocallyConstant.apply_eq_of_preconnectedSpace (f := g ∘ f) ?_
 exact (IsLocallyConstant.iff_continuous _).2 (t.comp c)

private lemma valueAtSeam_eq (i : Slot) (g : West.Boundary→Bool) :
    valueAtSeam g (source.index i) = valueAtSeam g (target.index i) := by
 unfold valueAtSeam; congr 1; rw [seam_eq, show (target.matrix i).act (1 : Manifold.TorusModel.Torus) = (1 : Manifold.TorusModel.Torus) from (by simp [TorusMatrix.act])]

lemma connectedSpace : ConnectedSpace West.Boundary := by
 let p := (Horizon).model.quotientMap
 have hc := preconnectedSpace_of_forall_constant (α := West.Boundary)
 have pr : PreconnectedSpace West.Boundary := by
   apply hc; intro g cg
   let f0(u : ExteriorFundamentalGroup.Piece0) : Unfilled.FilledSpace := Sum.inl (Sum.inl (u))
   have w0 (x : ExteriorFundamentalGroup.Piece0)(i : Fin 3) :
       g (up (f0 x)) = valueAtSeam g (port0 i) :=
     bool_const_on_image f0 (continuous_inl.comp (continuous_inl.comp (continuous_id))) (g ∘ up)
       (cg.comp p.continuous) _ (FourthHoleFilling.filledBody.collar.boundary
         ((shearCharts height0).chart i 1))
   let f3(u : ExteriorFundamentalGroup.Piece3) : Unfilled.FilledSpace := Sum.inl (Sum.inr (u))
   have w3 (x : ExteriorFundamentalGroup.Piece3)(i : Fin 3) :
       g (up (f3 x)) = valueAtSeam g (port3 i) :=
     bool_const_on_image f3 (continuous_inl.comp (continuous_inr.comp (continuous_id))) (g ∘ up)
       (cg.comp p.continuous) _ (region3.collar.boundary ((shearCharts height3).chart i 1))
   let f1(u : ExteriorFundamentalGroup.Piece1) : Unfilled.FilledSpace :=
     Sum.inr (Sum.inl (Sum.inl (u)))
   have w1 (x : ExteriorFundamentalGroup.Piece1)(i : Fin 3) :
       g (up (f1 x)) = valueAtSeam g (port1 i) :=
     bool_const_on_image f1 (continuous_inr.comp (continuous_inl.comp
           (continuous_inl.comp (continuous_id)))) (g ∘ up) (cg.comp p.continuous) _
       (FaceDecomposition.baseProduct.collar.boundary ((shearCharts height1).chart i 1))
   let f2(u : ExteriorFundamentalGroup.Piece1) : Unfilled.FilledSpace :=
     Sum.inr (Sum.inl (Sum.inr (u)))
   have w2 (x : ExteriorFundamentalGroup.Piece1)(i : Fin 3) :
       g (up (f2 x)) = valueAtSeam g (port2 i) :=
     bool_const_on_image f2 (continuous_inr.comp (continuous_inl.comp
           (continuous_inr.comp (continuous_id)))) (g ∘ up) (cg.comp p.continuous) _
       (FaceDecomposition.baseProduct.collar.boundary ((shearCharts height2).chart i 1))
   let f4(u : ExteriorFundamentalGroup.Piece4) : Unfilled.FilledSpace :=
     Sum.inr (Sum.inr (Sum.inl (Sum.inl (u))))
   have w4 (x : ExteriorFundamentalGroup.Piece4)(i : Fin 3) :
       g (up (f4 x)) = valueAtSeam g (port4 i) :=
     bool_const_on_image f4 (continuous_inr.comp (continuous_inr.comp
           (continuous_inl.comp (continuous_inl.comp (continuous_id))))) (g ∘ up)
       (cg.comp p.continuous) _ (region4.collar.boundary ((shearCharts height4).chart i 1))
   let f5(u : ExteriorFundamentalGroup.Piece5) : Unfilled.FilledSpace :=
     Sum.inr (Sum.inr (Sum.inl (Sum.inr (u))))
   have w5 (x : ExteriorFundamentalGroup.Piece5)(i : Fin 3) :
       g (up (f5 x)) = valueAtSeam g (port5 i) :=
     bool_const_on_image f5 (continuous_inr.comp (continuous_inr.comp
           (continuous_inl.comp (continuous_inr.comp (continuous_id))))) (g ∘ up)
       (cg.comp p.continuous) _ (region5.collar.boundary ((shearCharts height5).chart i 1))
   let f6(u : CableFilling.Cable6) : Unfilled.FilledSpace :=
     Sum.inr (Sum.inr (Sum.inr (Sum.inl (u))))
   have w6 (x : CableFilling.Cable6)(i : Fin 2) : g (up (f6 x)) = valueAtSeam g (port6 i) :=
     bool_const_on_image f6 (continuous_inr.comp (continuous_inr.comp
           (continuous_inr.comp (continuous_inl.comp (continuous_id))))) (g ∘ up)
       (cg.comp p.continuous) _ (region6.collar.boundary ((freeCharts).chart i 1))
   let f7(u : CableFilling.Cable7) : Unfilled.FilledSpace :=
     Sum.inr (Sum.inr (Sum.inr (Sum.inr (u))))
   have w7 (x : CableFilling.Cable7)(i : Fin 2) : g (up (f7 x)) = valueAtSeam g (port7 i) :=
     bool_const_on_image f7 (continuous_inr.comp (continuous_inr.comp
           (continuous_inr.comp (continuous_inr.comp (continuous_id))))) (g ∘ up)
       (cg.comp p.continuous) _ (region7.collar.boundary ((freeCharts).chart i 1))
   have t0 (i j : Fin 3) : valueAtSeam g (port0 i) = valueAtSeam g (port0 j) :=
     (w0 (FourthHoleFilling.filledBody.collar.boundary ((shearCharts height0).chart 0 1))
         i).symm.trans (w0 _ j)
   have t3 (i j : Fin 3) : valueAtSeam g (port3 i) = valueAtSeam g (port3 j) :=
     (w3 (region3.collar.boundary ((shearCharts height3).chart 0 1)) i).symm.trans (w3 _ j)
   have t1 (i j : Fin 3) : valueAtSeam g (port1 i) = valueAtSeam g (port1 j) :=
     (w1 (FaceDecomposition.baseProduct.collar.boundary ((shearCharts height1).chart 0 1))
         i).symm.trans (w1 _ j)
   have t2 (i j : Fin 3) : valueAtSeam g (port2 i) = valueAtSeam g (port2 j) :=
     (w2 (FaceDecomposition.baseProduct.collar.boundary ((shearCharts height2).chart 0 1))
         i).symm.trans (w2 _ j)
   have t4 (i j : Fin 3) : valueAtSeam g (port4 i) = valueAtSeam g (port4 j) :=
     (w4 (region4.collar.boundary ((shearCharts height4).chart 0 1)) i).symm.trans (w4 _ j)
   have t5 (i j : Fin 3) : valueAtSeam g (port5 i) = valueAtSeam g (port5 j) :=
     (w5 (region5.collar.boundary ((shearCharts height5).chart 0 1)) i).symm.trans (w5 _ j)
   have t6 (i j : Fin 2) : valueAtSeam g (port6 i) = valueAtSeam g (port6 j) :=
     (w6 (region6.collar.boundary ((freeCharts).chart 0 1)) i).symm.trans (w6 _ j)
   have t7 (i j : Fin 2) : valueAtSeam g (port7 i) = valueAtSeam g (port7 j) :=
     (w7 (region7.collar.boundary ((freeCharts).chart 0 1)) i).symm.trans (w7 _ j)
   have e0 (i : Fin 3) := t0 i 0
   have e3 (k : Fin 3) : valueAtSeam g (port3 k) = valueAtSeam g (port0 0) :=
    let b : valueAtSeam g (port3 0) = valueAtSeam g (port0 0) := (valueAtSeam_eq 0 g).symm
    (t3 k _).trans (b.trans (e0 _))
   have e5 (k : Fin 3) : valueAtSeam g (port5 k) = valueAtSeam g (port0 0) :=
    let b : valueAtSeam g (port5 0) = valueAtSeam g (port0 2) := (valueAtSeam_eq 6 g).symm
    (t5 k _).trans (b.trans (e0 _))
   have e6 (k : Fin 2) : valueAtSeam g (port6 k) = valueAtSeam g (port0 0) :=
    let b : valueAtSeam g (port6 0) = valueAtSeam g (port0 1) := (valueAtSeam_eq 3 g).symm
    (t6 k _).trans (b.trans (e0 _))
   have e4 (k : Fin 3) : valueAtSeam g (port4 k) = valueAtSeam g (port0 0) :=
    let b : valueAtSeam g (port4 2) = valueAtSeam g (port6 1) := (valueAtSeam_eq 9 g).symm
    (t4 k _).trans (b.trans (e6 _))
   have e1 (k : Fin 3) : valueAtSeam g (port1 k) = valueAtSeam g (port0 0) :=
    let b : valueAtSeam g (port1 0) = valueAtSeam g (port4 0) := (valueAtSeam_eq 4 g)
    (t1 k _).trans (b.trans (e4 _))
   have e2 (k : Fin 3) : valueAtSeam g (port2 k) = valueAtSeam g (port0 0) :=
    let b : valueAtSeam g (port2 0) = valueAtSeam g (port4 1) := (valueAtSeam_eq 5 g)
    (t2 k _).trans (b.trans (e4 _))
   have e7 (k : Fin 2) : valueAtSeam g (port7 k) = valueAtSeam g (port0 0) :=
    let b : valueAtSeam g (port7 0) = valueAtSeam g (port1 1) := (valueAtSeam_eq 7 g).symm
    (t7 k _).trans (b.trans (e1 _))
   have ll : ∀ x : Unfilled.FilledSpace, g (up x) = valueAtSeam g (port0 0) := by
    intro x; rcases x with (u|u)|((u|u)|((u|u)|(u|u)))
    exacts [(w0 u 0).trans (e0 0), (w3 u 0).trans (e3 0), (w1 u 0).trans (e1 0), (w2 u 0).trans (e2 0), (w4 u 0).trans (e4 0), (w5 u 0).trans (e5 0), (w6 u 0).trans (e6 0), (w7 u 0).trans (e7 0)]
   intro x y; obtain ⟨a, rfl⟩ := (Horizon).model.quotientMap.surjective x; obtain ⟨b, rfl⟩ := (Horizon).model.quotientMap.surjective y; exact (ll a).trans (ll b).symm
 refine {toPreconnectedSpace := pr, toNonempty := ?_}
 exact ⟨up (AttachingRegions.body.collar.boundary (AttachingRegions.charts.chart
         (source.index 0) 1))⟩

end
end Lattice.West.Boundary

end OAI.Geometry.ExoticSphere
