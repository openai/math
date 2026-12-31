module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Inheriting CAT(0) via isometry -/

public section
namespace OAI.NumberTheory.Langlands

open Langlands

variable {X Y : Type*} [PseudoMetricSpace X]

theorem _root_.OAI.NumberTheory.Langlands.Isometry.cat_of_convex_range [PseudoMetricSpace Y] [CAT0 Y]
    {f : X → Y} (hf : Isometry f) (hc : GeoConvex (Set.range f)) : CAT0 X where
  comparison x y t ht ht' := by
    obtain ⟨w,hw⟩ := hc (Set.mem_range_self x) (Set.mem_range_self y) ht ht'
    exact ⟨w,fun z => by
      simpa only [← hw, hf.dist_eq] using comparison_interp (f x) (f y) ht ht' (f z)⟩

theorem GeoConvex.cat [CAT0 X] {s : Set X} (hs : GeoConvex s) : CAT0 s :=
  isometry_subtype_coe.cat_of_convex_range (by simpa)

theorem _root_.OAI.NumberTheory.Langlands.Isometry.catCone_of_dilate [Zero X] [CAT0 X]
    [MetricSpace Y] [Zero Y] [CAT0Cone Y] {f : X → Y}
    (hf : Isometry f) (h0 : f 0 = 0)
    (hd : ∀ x r, 0 ≤ r → dilate r (f x) ∈ Set.range f) : CAT0Cone X where
  similar x y t ht ht' := by
    rw [← hf.dist_eq, hf.interp, hf.interp, h0, CAT0Cone.similar _ _ _ ht ht', hf.dist_eq]
  radial x r hr := by
    obtain ⟨w,hw⟩ := hd x r hr
    refine ⟨w,?_⟩
    have h := isRadialPoint_dilate (f x) hr
    rw [← hw] at h
    unfold IsRadialPoint at h
    rw [← h0] at h
    simpa only [IsRadialPoint, hf.dist_eq] using h

end OAI.NumberTheory.Langlands
