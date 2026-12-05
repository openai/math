module

public import OAI.GeometricTopology.TorusEmbedding.LocalReplacement

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusEmbedding
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding InvarianceOfDomain TorusSubdivision Point _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point
set_option autoImplicit false
noncomputable section
variable {K U V : Set ComplexPlanePair} {p : TorusParametrization} {H : InvariantCondition} {I T : HeightInterval}
  {a : RadiusProfile I} {b : RadiusProfile T}

/-- Scalar coding just increasing continuous on that plot. -/
def bond (a : RadiusProfile I) :=
    CompactGraph.ofInjection isCompact_Icc a.r a.continuousOn (image_radius a) a.strictMonoOn.injOn

structure IntervalMap (I T : HeightInterval) where
 τ : ℝ → ℝ
 strictMonoOn : StrictMonoOn τ I.closedInterval
 continuousOn : ContinuousOn τ I.closedInterval
 image_eq : τ '' I.closedInterval = T.closedInterval

namespace IntervalMap
variable (r : IntervalMap I T)
include r
lemma mapsTo_interval {x} (d : x ∈ I.closedInterval) : r.τ x ∈ T.closedInterval :=
    r.image_eq ▸ mem_image_of_mem _ d
lemma surjOn_interval (x) (d : x ∈ T.closedInterval) : ∃ y ∈ I.closedInterval, r.τ y = x :=
    (r.image_eq.symm ▸ d : x ∈ r.τ '' I.closedInterval)
omit r in
lemma extend (h : radiusInterval a = radiusInterval b) : ∃ r : IntervalMap I T, EqOn
    (b.r ∘ r.τ) a.r I.closedInterval := by
 let q := (bond a).trans ((bond b).symm.cast h.symm rfl)
 let u (x : ℝ) : ℝ := if d : x ∈ I.closedInterval then (q.map ⟨x, d⟩).val else 0
 have w (x : ℝ) (d : x ∈ I.closedInterval) : u x = (q.map ⟨x, d⟩).val := dite_eq_left d
 have l (x : ℝ) (d : x ∈ I.closedInterval) : u x ∈ T.closedInterval := (w x d).symm ▸ (q.map ⟨x, d⟩).prop
 have k (x : ℝ) (d : x ∈ I.closedInterval) : b.r (u x) = a.r x := by
   obtain ⟨y, v, p⟩ := (show q.rel x (u x) from (w x d).symm ▸ (q.graph_map ⟨x, d⟩))
   exact (CompactGraph.ofInjection_iff.mp (show (bond b).rel (u x) y from p)).2.trans (CompactGraph.ofInjection_iff.mp v).2.symm
 refine ⟨⟨u, fun x v y w h => b.strictMonoOn.lt_iff_lt (l x v) (l y w) |>.1 ?_, ?_, Subset.antisymm (image_subset_iff.mpr (fun x v => l x v)) ?_⟩, fun x => k x⟩
 · rw [k x v, k y w]; exact a.strictMonoOn v w h
 · apply continuousOn_iff_continuous_domRestrict.mpr; erw [show I.closedInterval.domRestrict u = (fun x => (q.map x).val) by funext x; exact w _ x.prop]
   exact continuous_subtype_val.comp q.map.continuous
 rintro x v; let y := q.map.symm ⟨x, v⟩
 exact ⟨y, y.prop, (w y y.prop).trans (congrArg Subtype.val (q.map.apply_symm_apply ⟨x, v⟩))⟩

def pull (a : RadiusProfile T) : RadiusProfile I where
 r := a.r ∘ r.τ
 continuousOn := a.continuousOn.comp r.continuousOn (fun _ v => r.mapsTo_interval v)
 strictMonoOn := a.strictMonoOn.comp r.strictMonoOn (fun _ v => r.mapsTo_interval v)
 pos := (radius_mem a _ (r.mapsTo_interval I.low)).1; bound := (radius_mem a _ (r.mapsTo_interval I.high)).2
end IntervalMap

def BoundaryIdentification.reparametrize {ι : Type} [Finite ι] {C : DisjointTori ι} {d u}
    (e : BoundaryIdentification p C b K U d u)
    (r : IntervalMap I T) (l : EqOn (b.r ∘ r.τ) a.r I.closedInterval) : BoundaryIdentification p C a K U d (fun i => r.pull (u i)) where
 identification := ((CompactGraph.refl C.floor_compact).prod (CompactGraph.ofInjection isCompact_Icc r.τ r.continuousOn r.image_eq r.strictMonoOn.injOn)).trans e.identification
 outer_boundary x y s h := by
   have E := e.outer_boundary x y _ (r.mapsTo_interval h)
   exact ⟨((circlePoint x, y), r.τ s), ⟨CompactGraph.refl_iff.mpr ⟨(e.identification.mem_source E).1, rfl⟩, CompactGraph.ofInjection_iff.mpr ⟨h, rfl⟩⟩, (show b.r (r.τ s) = a.r s from l h) ▸ E⟩
 child_boundary i x y s h := by
   have F := e.child_boundary i x y _ (r.mapsTo_interval h); exact ⟨((C.charts i).e (circlePoint x, y), r.τ s), ⟨CompactGraph.refl_iff.mpr ⟨(e.identification.mem_source F).1, rfl⟩, CompactGraph.ofInjection_iff.mpr ⟨h, rfl⟩⟩, F⟩
 outside_subset x t := by
   obtain ⟨z, y, s, v, e'⟩ := e.outside_subset t
   obtain ⟨r, u, rfl⟩ := r.surjOn_interval s v
   exact ⟨z, y, r, u, e'.trans (congrArg (radialPoint p z y) (l u))⟩

variable {δ : ℝ}
namespace BandReplacement
variable (e : BandReplacement p U H b δ)
def reparametrize (r : IntervalMap I T) (l : EqOn (b.r ∘ r.τ) a.r I.closedInterval) :
    BandReplacement p U H a δ where
 Index := e.Index; tori := e.tori; K := e.K; supports := e.supports; child := e.child; profiles i := r.pull (e.profiles i); patch := e.patch.reparametrize r l
 diameter_bound := e.diameter_bound; has_plug := e.has_plug; supported := e.supported; disjoint_supports := e.disjoint_supports
end BandReplacement

def transformProfile (b : RadiusProfile I) (g : RadiusChange p U) : RadiusProfile I where
 r := g.θ ∘ b.r; continuousOn := g.θ.continuous.comp_continuousOn b.continuousOn; strictMonoOn := g.θ.strictMono.comp_strictMonoOn b.strictMonoOn
 pos := (g.preserves_openInterval _ |>.2 (radius_mem b _ I.low)).1; bound := (g.preserves_openInterval _ |>.2 (radius_mem b _ I.high)).2

def BandReplacement.changeRadius (e : BandReplacement p U H b δ) (g : RadiusChange p U) :
    BandReplacement p U H (transformProfile b g) δ := e.move g.motion
 (fun x v=> (g.preserves_set x).2 v) (fun _x _y _r v=>g.maps_radius _ _ _ (Ioo_subset_Icc_self (radius_mem b _ v))) -- syntax

def rescaleProfile (b : RadiusProfile I) (r : ℝ) (h : 0<r) (t : r ≤ 1) : RadiusProfile I where
 r s := r*b.r s; continuousOn := continuousOn_const.mul b.continuousOn; strictMonoOn _ _ _ _ i := mul_lt_mul_of_pos_left (b.strictMonoOn (by assumption) (by assumption) i) h
 pos := mul_pos h b.pos; bound := lt_of_lt_of_le (mul_lt_mul_of_pos_left b.bound h) (by simpa)

def BandReplacement.extend {u a' b'} (g : BandReplacement (p.scale u a' b') U H b δ)
    (w : U ⊆ V) : BandReplacement p V H (rescaleProfile b u a' b') δ where
 Index := g.Index; tori := g.tori; K := g.K; supports := g.supports; child := g.child; profiles := g.profiles
 diameter_bound := g.diameter_bound; has_plug := g.has_plug; supported i := (g.supported i).mono w; disjoint_supports := g.disjoint_supports; patch := {
   identification := g.patch.identification
   child_boundary := g.patch.child_boundary
   outer_boundary := by
     intro x y s v; dsimp only [radialPoint, polarPoint, torusPoint, rescaleProfile]; rw [mul_smul]; exact g.patch.outer_boundary x y s v
   outside_subset := by
     rintro z ⟨e, n⟩; obtain ⟨x, y, s, v, e⟩ := g.patch.outside_subset ⟨e, fun t => n (w t)⟩
     refine ⟨x, y, s, v, e.trans ?_⟩; dsimp only [radialPoint, polarPoint, torusPoint, rescaleProfile]; rw [mul_smul]; rfl }
end
end GeometricTopology.TorusEmbedding

end

end OAI
