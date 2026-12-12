import OAI.Geometry.ExoticSphere.SweepOperators
import OAI.Geometry.Skein.PhasedTangle.Placements

/-!
A product framing and phase along a torus collar determine its marked slice.
-/

/-! ## `Slice` detection by pullback -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein.PhasedTangle Skein.EnhancedSewing Skein.FramedFamily Skein Skein.TangleCategory

open AnnularWords

namespace Slice

lemma unit_straight {Y : Manifold.Collars.OrientedManifold 2} {h} (b : CylinderOps)
    (p : SurfacePoints h Y) :
    b.unit p = b.straight p := by
  by_cases he : p = 0
  · subst p
    change (EnhancedSewing.emptyTangle : _) = _
    apply PhasedTangle.ext
    · refine Eq.trans ?_ (b.through _).1.symm
      have hz : (0 : SurfacePoints h Y).points.w = 0 := by
        change (FramedPoints.empty _).w = _
        ext; simp [FramedPoints.w, FramedPoints.empty]
      rw [hz]
      rfl
    · exact (b.through (0 : SurfacePoints h Y)).2.symm
  · simp [CylinderOps.unit, he]

variable {s : PhasedSite .lifted} {M : Models}

structure ProductSlice (e : TorusCollar M s) (x : EnhancedSewing.PhasedTangle s)
    (p : MarkedTorus M) :
    Prop where
  frame : pullFrame (Inner M.torus.cylinder) e.f x.tangle.w =
    pullFrame (Inner M.torus.cylinder) (B := M.torus.toOpenManifold) Prod.fst p.points.w
  phase : x.phase ∘ e.f = p.phase ∘ Prod.fst

variable {b : CylinderOps} {e : TorusCollar M s} {x : EnhancedSewing.PhasedTangle s}
variable {p q : MarkedTorus M}

lemma ProductSlice.unique (P : ProductSlice e x p) (Q : ProductSlice e x q) : p = q := by
  apply PhasedPoints.ext
  · apply spot_ext
    funext z
    have eq : pullFrame (M.torus.toOpenManifold.prod openBand) Prod.fst p.points.w (z, 0) =
        pullFrame (M.torus.toOpenManifold.prod openBand) Prod.fst q.points.w (z, 0) :=
      congrFun (P.frame.symm.trans Q.frame) _
    rw [pullFrame_fst, pullFrame_fst] at eq
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun eq (v, 0)
  · exact funext fun z => congrFun (P.phase.symm.trans Q.phase) (z, 0)

lemma reads (a : Slice b e x) : ProductSlice e x a.p where
  frame := by
    refine Eq.trans ?_ (b.through a.p).1
    have hx := a.image_unit
    rw [unit_straight] at hx
    exact (show pullFrame _ e.f x.tangle.w = _ by

      calc
        _ = pullFrame _ a.placement.embedding.f (a.placement.obj (b.straight a.p)).tangle.w := by rw [a.site,hx]
        _ = _ := a.placement.underlying.inner _)
  phase := by
    refine Eq.trans ?_ (b.through a.p).2
    have hx := a.image_unit
    rw [unit_straight] at hx
    calc
      _ = (a.placement.obj (b.straight a.p)).phase ∘ a.placement.embedding.f := by rw [a.site,hx]
      _ = _ := a.placement.over _

def ProductSlice.slice (P : ProductSlice e x p) (b : CylinderOps) : Slice b e x :=
  let op := fromOne e (b.unit p) x
    (by rw [unit_straight]; exact P.frame.trans (b.through _).1.symm)
    (by rw [unit_straight]; exact P.phase.trans (b.through _).2.symm)
  ⟨p, op.val, rfl, op.property⟩

lemma unique (a c : Slice b e x) : a = c := by
  have eq := a.reads.unique c.reads
  rcases a with ⟨p, f, hf, kf⟩
  rcases c with ⟨q, g, hg, kg⟩
  cases eq
  cases phasedUnary_span (congrArg Manifold.Collars.OrientedEmbedding.f (hf.trans hg.symm)) _ (kf.trans kg.symm)
  rfl

lemma ProductSlice.zeroWidth_void (P : ProductSlice e x p) (hp : width p = 0) :
    Disjoint (range e.f) (TangleCategory.support x.tangle.w) := by
  have hs : p.points.sites = ∅ := Finset.card_eq_zero.mp hp
  have hw : p.points.w = 0 := by
    ext; simp [FramedPoints.w, hs]
  have he := P.frame
  rw [hw, pullFrame_zero] at he
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ h
  exact ((place_here e z).supp_iff.mpr h) (congrFun he z)

end Slice

variable {I : Type} {s : PhasedSite .lifted} {M : Models} {b : CylinderOps}
  {e : I → TorusCollar M s}

lemma SlicedWire.by_wire (a c : SlicedWire b e) (h : a.x = c.x) : a = c := by
  rcases a with ⟨x, wx⟩
  rcases c with ⟨y, wy⟩
  cases h
  cases funext fun i => Slice.unique (wx i) (wy i)
  rfl

lemma underlyingWire_inj : Injective (underlyingWire b e) :=
  fun _ _ h => Subtype.ext (SlicedWire.by_wire _ _ h)

lemma ZeroWidth.collar_disjoint (a : ZeroWidth b e) (i) :
    Disjoint (range (e i).f) (TangleCategory.support a.val.x.tangle.w) :=
  (a.val.slice i).reads.zeroWidth_void (a.property i)

end Sweep

end

end OAI.Geometry.ExoticSphere
