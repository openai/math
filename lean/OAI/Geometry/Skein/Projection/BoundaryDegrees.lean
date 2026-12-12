import OAI.Geometry.Skein.Lee.HomogeneousProjection
import OAI.Geometry.Skein.Projection.Subdivision

/-!
Compatible boundary states satisfy the degree bounds for the induced map.
-/

namespace OAI.Geometry.Skein.Projection

open scoped Matrix
open Function Set Classical Filter _root_.Topology
noncomputable section

open Lee Lee.BasedTangle Lee.Diagram
open Lee.ModFour Lee.ModFour.GradedSum
open Lee.BasedTangle.MinimumDegree
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}
  {u v : Word A B}

lemma BoundaryReadings.degree_bound (e : BoundaryReadings W a b l r u v)
    (p : AdmitsProjection W a b l r) :
 VanishesBelow u.basedComplex v.basedComplex (boundaryCard A B) := by
 obtain ⟨d, w⟩ := p
 have j := left_mem_Icc.mpr e.wide.le
 have k := right_mem_Icc.mpr e.wide.le
 obtain ⟨i, h⟩ :=
   exists_depth_order (e.west.all _ e.start_mem) (distinctDepth_of_embed w e.start_mem j)
 obtain ⟨u, g⟩ :=
   exists_depth_order (e.east.all _ e.start_mem) (distinctDepth_of_embed w e.start_mem k)
 exact MinimumDegree.vanishesBelow_word _ _ (e.south.order
     (fun _ h => distinctDepth_of_embed w e.start_mem h) h g)
       (e.north.order (fun _ h => distinctDepth_of_embed w e.end_mem h) (e.west.order_invariant (fun _ h => distinctDepth_of_embed w h j) e.time_lt.le h)
          (e.east.order_invariant (fun _ h => distinctDepth_of_embed w h k) e.time_lt.le g))

variable {p : MovieMap A B}

lemma RealizesMap.fits (h : RealizesMap W a b l r p) (m : RectangleEulerCount (W.rectangle a b l r)
      (W.border a b l r))
    (d : AdmitsProjection W a b l r) : p.HomotopicToProjection := by
 have : SupportDegree p.source.basedComplex p.target.basedComplex (boundaryCard A B) p.q
       (colorRelation W a b l r p.source p.target) := by rw [h.q_eq]; exact h.boundaryReadings.colorRelation_degree m
 exact homotopic_projectBlocks (filmFlip _) (filmFlip _) this (homogeneous_word _)
   (homogeneous_word _) (h.boundaryReadings.degree_bound d) _ p.isChainMap fun ⟨⟨i, j⟩,
     v⟩ ij => h.support ij

end

end OAI.Geometry.Skein.Projection
