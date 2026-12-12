import OAI.Geometry.Skein.CouponArray.DiagramCompression
import OAI.Geometry.Skein.CouponArray.LittleDiskIsotopies
import OAI.Geometry.Skein.FramedDisk.Shrinking

/-!
Explicit radial families realize the shrinking homotopies for the standard disk.
-/

namespace OAI.Geometry.Skein.FramedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle EnhancedSewing LittleDisks Set Function
  Filter _root_.Topology

universe v u

open OAI.Topology.Prism (interval fst snd liftProd const piecewiseLinear)
open CouponArray.Diagram

private lemma fixed (t : interval) : (CompressionPath.path t).place.f center = center := by
  apply embedded.injective
  rw [center_zero]
  have e := BoxPlacement.lines (CompressionPath.path t) center
  change (coords _).1 = (CompressionPath.interpolatedDisk _ _).toHomothety.f (coords center).1 ∧
    (coords _).2 = (CompressionPath.interpolatedDisk _ _).toHomothety.f (coords center).2 at e
  rw [center_zero, Prod.fst_zero, Prod.snd_zero, Homothety.zero_f, Homothety.zero_f,
    CompressionPath.interpolatedDisk_center, CompressionPath.interpolatedDisk_center] at e
  exact Prod.ext e.1 e.2

private lemma finish (x : Interior) :
    coords ((CompressionPath.path 1).place.f x) = (1/2 : ℝ) • coords x := by
  have e := BoxPlacement.lines (CompressionPath.path 1) x
  rw [CompressionPath.path_one] at e ⊢
  exact Prod.ext (e.1.trans (zero_add _)) (e.2.trans (zero_add _))

theorem hasShrinkFamilies : HasShrinkFamilies := by
  intro P c hc ac
  let b : CouponArray.EdgeColor P := ⟨(), c, ac, hc⟩
  let f := fst P interval
  let t := snd P interval
  let g (p : P) := liftProd (const interval p) (𝟙 interval)
  obtain ⟨o, s, m, h⟩ := hasConfigTransport.half hasTangleFamilies (b.pull f) t
  let tips (p : P) : ShrinkHomotopy (c p) := {
    op := fun x => o (g p x)
    plotSmooth := s.reindex (piecewiseLinear (g p))
    start := h _ rfl
    fixed := fun x => by rw [m]; exact fixed x
    finish := fun _ => by rw [m]; apply finish }
  refine ⟨tips, s, ?_⟩
  change CouponArray.Rectangular (fun q => (o q).placements ())
  simp_rw [m]
  exact (BoxPlacement.rectangular CompressionPath.isPlot).pull t

theorem hasShrinkHomotopies : HasShrinkHomotopies := by
  rintro (_|_) c ⟨a⟩
  · exact hasShrinkFamilies.gives c ⟨a⟩
  obtain ⟨t⟩ := hasShrinkFamilies.gives c.forget ⟨a.forget⟩
  have k := t.plotSmooth.insert_plot (fun _ _ => a.forget) (fun _ => DecoratedTanglePlot.const _)
  obtain ⟨l, hl, el, bl⟩ := k.lift interval.cell (BackgroundPlot.const c) 0 a (by
    rw [t.start]; rfl)
  obtain ⟨g, ⟨hg, eg⟩, _⟩ := t.plotSmooth.lift (b := fun _ _ => c)
    (fun _ _ => a) (fun _ => DecoratedTanglePlot.const _) hl (fun x => (el x).symm)
  have ee (x) : (g x).placements = (t.op x).placements := congrArg Insertion.placements (eg x).1
  exact ⟨{
    op := g
    plotSmooth := hg
    start := Insertion.insertionSample_ext (by rw [ee, t.start]; rfl) (fun _ => a)
      ((eg 0).2.trans bl)
    fixed := fun x => by rw [ee]; exact t.fixed x
    finish := fun y => by rw [ee]; exact t.finish y }⟩

end

end OAI.Geometry.Skein.FramedDisk
