import OAI.Geometry.ExoticSphere.Disk.BarrelBoundary
import OAI.Geometry.Skein.Cylinder.DisjointUnion

/-!
We extend prescribed slot frames to the barrel and construct its oriented chamber charts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

open Skein.EnhancedSewing Skein.PhasedTangle

abbrev Ends.sig (p : Ends) : Background .bare Manifold.Collars.planeCylinder := unphased p.site

abbrev cut (w : BarrelFrame) :=
  pullFrame (Inner Manifold.Collars.planeCylinder) chamberCoords w (B := ambientSpace)

namespace Ends
variable (p : Ends)

abbrev boundaryFrame := cut p.piecewiseFrame

lemma boundaryFrame_eventually_zero : p.boundaryFrame =ᶠ[atInfinity Manifold.Collars.planeCylinder] 0 := by
  rw [EventuallyEq, Cylinder.atInfinity_cylinder]
  filter_upwards [(spot_compact p.l.config).compl_mem_cocompact,
    (spot_compact p.r.config).compl_mem_cocompact] with y l r t
  have s (m : Barrel.Boundary) (h : y ∉ TangleCategory.support m.config.w) : cut m.line (y, t) = 0 := by
    have e : m.config.w y = 0 := not_ne_iff.mp h
    rw [cut, m.line_back]
    exact pullFrame_mono (b' := 0) e
  by_cases h : axisCoord (chamberCoords (y, t)) < 0
  · exact Eq.trans (pullFrame_mono (ite_eq_left h)) (s _ l)
  exact Eq.trans (pullFrame_mono (ite_eq_right h)) (s _ r)

lemma boundaryFrame_matchesBoundary (x) :
    MatchesBoundary Manifold.Collars.planeCylinder p.sig.boundary.field
      (makeField p.boundaryFrame 1) x := by
  change MatchesBoundary Manifold.Collars.planeCylinder (Cylinder.disjointUnion
      (unphasedBoundary p.l.config) (unphasedBoundary p.r.config)).field _ x
  obtain ⟨y|y,t⟩ := x
  · rw [Cylinder.fromBoundary_inl]
    apply Fiber.ext
    · have h : axisCoord (chamberCoords (y, ClosedBand.innerLeft t)) < 0 := by
        rw [axisCoord_chamberCoords]; change t.val - 1 < 0; linarith [t.property.2]
      change p.boundaryFrame (y, ClosedBand.innerLeft t) = _
      exact Eq.trans (pullFrame_mono (ite_eq_left h)) (congrFun p.l.line_back _)
    · change (1 : Circle) = 1 / 1; simp

  · rw [Cylinder.fromBoundary_inr]
    apply Fiber.ext
    · have h : 0 < axisCoord (chamberCoords (y, ClosedBand.innerRight t)) := by
        rw [axisCoord_chamberCoords]; change 0 < -(t.val - 1); linarith [t.property.2]
      change p.boundaryFrame (y, ClosedBand.innerRight t) = _
      exact Eq.trans (pullFrame_mono (ite_eq_right h.not_gt)) (congrFun p.r.line_back _)
    · change (1 : Circle) = 1 / 1; simp

lemma tail (v : p.DiskTangle) :
    v.w =ᶠ[cocompact Manifold.Collars.planeCylinder.inside.X] p.boundaryFrame := by
  let a : DecoratedTangle p.sig := unphasedDecoratedTangle p.sig v
  apply off_compact
  · filter_upwards [a.trivialAtInfinity, p.boundaryFrame_eventually_zero] with x e f
    exact (congrArg Fiber.frame e).trans f.symm
  filter_upwards [a.collar] with x e
  exact ((strip_here Manifold.Collars.planeCylinder x).cancel).mp
    (((MatchesBoundary.sep.mp e).1).trans ((MatchesBoundary.sep.mp (p.boundaryFrame_matchesBoundary x)).1.symm))

end Ends

lemma emb_chamberCoords : IsOpenEmbedding chamberCoords :=
  .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr (fun x => (here_chamberCoords x).smoothAt.continuous))
    injective_chamberCoords
    (fun _ h => LocalDiffeoAt.isOpen_image _ h (fun _ _ => here_chamberCoords _))

lemma tail_chamberCoords :
    Tendsto chamberCoords (cocompact Manifold.Collars.planeCylinder.inside.X) (𝓝ˢ rim) := by
  intro s hs
  obtain ⟨u, o, h, k⟩ := mem_nhdsSet_iff_exists.mp hs
  have c : IsCompact (chamberCoords ⁻¹' (barrel \ u)) := by
    rw [emb_chamberCoords.isEmbedding.isCompact_iff, image_preimage_eq_of_subset ?_]
    · exact compact_barrel.diff o
    · rw [range_chamberCoords]
      rintro x ⟨m, n⟩
      by_contra t; exact n (h ⟨m, t⟩)
  change chamberCoords ⁻¹' s ∈ cocompact _
  exact mem_of_superset c.compl_mem_cocompact
    (fun _ v => k (by_contra fun n => v ⟨chamberCoords_barrel _, n⟩))

variable {p : Ends} {w : BarrelFrame}

lemma BoundaryGerm.tail (h : BoundaryGerm p w) :
    cut w =ᶠ[cocompact Manifold.Collars.planeCylinder.inside.X] p.boundaryFrame := by
  filter_upwards [tail_chamberCoords.eventually h] with x e
  exact pullFrame_mono e

def Tangle.actual (j : Barrel.Tangle p w) : DecoratedTangle p.sig :=
  realize (a := makeField (cut w) 1) (by
    intro x
    refine ⟨?_, fun _ => rfl, by simp⟩
    exact (j.regular _ (chamberCoords_barrel x)).pull_submersion (here_chamberCoords x).smoothAt (here_chamberCoords x).bij.2)
    (by
      filter_upwards [(j.boundaryGerm.tail.filter_mono
            (atInfinity_le Manifold.Collars.planeCylinder)).trans p.boundaryFrame_eventually_zero] with x e
      exact Fiber.ext e rfl)

    (by
      filter_upwards [(nearBoundary_tends Manifold.Collars.planeCylinder).eventually
          j.boundaryGerm.tail] with x e
      exact (gaugePull_mono (b := makeField (cut w) 1) (c := makeField p.boundaryFrame 1) (Fiber.ext e rfl)).trans (p.boundaryFrame_matchesBoundary x))

abbrev Tangle.diskTangle (j : Barrel.Tangle p w) : p.DiskTangle := j.actual.tangle

lemma cut_eq_iff {w v : BarrelFrame} : cut w = cut v ↔ EqOn w v bore := by
  constructor
  · intro e x m
    obtain ⟨y, rfl⟩ := range_chamberCoords ▸ m
    exact (here_chamberCoords y).cancel.mp (congrFun e _)
  · intro e
    funext x
    exact pullFrame_mono (e (chamberCoords_mem x))

def Ends.barrelFrame (p : Ends) (v : p.DiskTangle) : BarrelFrame :=
  extendFrame (Inner Manifold.Collars.planeCylinder) ambientSpace chamberCoords univ v.w
    p.piecewiseFrame

namespace Ends
variable (p : Ends) (v : p.DiskTangle)

lemma cut_barrelFrame : cut (p.barrelFrame v) = v.w :=
  funext fun _ => (here_chamberCoords _).extendFrame_eq injective_chamberCoords.injOn
    (mem_univ _) ..

lemma barrelFrame_off : EqOn (p.barrelFrame v) p.piecewiseFrame boreᶜ := by
  rw [← range_chamberCoords, ← image_univ]; exact extendFrame_off

lemma barrelFrame_boundaryGerm : BoundaryGerm p (p.barrelFrame v) := by
  obtain ⟨K, c, h⟩ := mem_cocompact.mp (p.tail v)
  have u : (chamberCoords '' K)ᶜ ∈ 𝓝ˢ rim :=
    (c.image emb_chamberCoords.continuous).isClosed.isOpen_compl.mem_nhdsSet.mpr (by
      rintro _ ⟨_, n⟩ ⟨y, _, rfl⟩; exact n (chamberCoords_mem y))
  filter_upwards [u] with x m
  by_cases n : x ∈ bore
  · obtain ⟨y, rfl⟩ := range_chamberCoords ▸ n
    exact (here_chamberCoords y).cancel.mp ((congrFun (p.cut_barrelFrame v) y).trans
        (h (fun k => m ⟨y, k, rfl⟩)))
  exact p.barrelFrame_off v n

lemma tangle : Barrel.Tangle p (p.barrelFrame v) := by
  apply tangle_of_boundaryGerm (p.barrelFrame_boundaryGerm v)
  rintro x m
  obtain ⟨y, rfl⟩ := range_chamberCoords ▸ m
  apply (here_chamberCoords y).regular_of_pullback
  rw [← cut, p.cut_barrelFrame]
  exact regularFrameAt_tangle ..

end Ends

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

variable {X Y : OpenManifold 3} {o : Orientation.Field X} {v : Orientation.Field Y}
variable {H K : Manifold.Collars.OrientedManifold 3}

namespace Chart
variable (c : Chart o)

lemma regular {x} (h : x ∈ barrel) : LocalDiffeoAt ambientSpace X c.f x := (c.pos _ h).regular

lemma compact_area : IsCompact c.area :=
  compact_barrel.image_of_continuousOn fun _ h =>
    (c.regular h).smoothAt.continuous.continuousWithinAt

lemma open_slot : IsOpen c.slot :=
  LocalDiffeoAt.isOpen_image _ open_bore fun _ h => c.regular (bore_subset h)

lemma subset_area : c.slot ⊆ c.area := image_mono bore_subset

lemma mem_slot {x} (h : x ∈ barrel) : c.f x ∈ c.slot ↔ x ∈ bore := by
  constructor
  · rintro ⟨_, m, e⟩; exact c.inj (bore_subset m) h e ▸ m
  · exact fun m => ⟨_, m, rfl⟩

lemma tangle {p w} (h : c.boundaryGerm p w) (n : ∀ y ∈ c.area, RegularFrameAt X w y) :
    Barrel.Tangle p (c.read w) :=
  ⟨h, fun _ m => (n _ ⟨_, m, rfl⟩).pull_submersion (c.regular m).smoothAt (c.regular m).bij.2⟩

lemma read_eq {w w'} :
    cut (c.read w) = cut (c.read w') ↔ EqOn w w' c.slot := by
  rw [cut_eq_iff]
  constructor
  · rintro h _ ⟨_, m, rfl⟩
    exact (c.regular (bore_subset m)).cancel.mp (h m)
  exact fun h _ m => pullFrame_mono (h ⟨_, m, rfl⟩)

def place (d : Chart H.orientation) :
    Manifold.Collars.OrientedEmbedding Manifold.Collars.planeCylinder.inside H where
  f := d.f ∘ chamberCoords
  preservesOrientation := Manifold.Orientation.positive_of fun x => (positive_chamberCoords.pointwise x).comp (d.pos _ (chamberCoords_barrel x))
  inj := fun _ _ e => injective_chamberCoords (d.inj (chamberCoords_barrel _) (chamberCoords_barrel _) e)

lemma range_place (d : Chart H.orientation) : range d.place.f = d.slot :=
  (range_comp d.f chamberCoords).trans (by rw [range_chamberCoords])

lemma read_place (d : Chart H.orientation) (w : Frame H.toOpenManifold) :
    pullFrame Manifold.Collars.planeCylinder.inside.toOpenManifold d.place.f w = cut (d.read w) :=
  funext fun x => ((here_chamberCoords x).smoothAt.pullFrame_comp
      (d.regular (chamberCoords_barrel x)).smoothAt w).symm

/-- Transport chart. -/
def along (g : X.X → Y.X) (pos : ∀ x ∈ c.area, Manifold.Orientation.PreservesOrientationAt o v g x)
    (inj : InjOn g c.area) : Chart v where
  f := g ∘ c.f
  pos x m := (c.pos x m).comp (pos _ ⟨_, m, rfl⟩)
  inj := inj.comp c.inj (fun _ h => ⟨_, h, rfl⟩)

def nest (d : Inset) (h : d.area ⊆ barrel) :=
  d.along c.f (fun _ m => c.pos _ (h m)) (c.inj.mono h)

/-- Transported chart compatibility. -/
lemma read_compare (d : Chart v) (g : X.X → Y.X)
    (eqn : g ∘ c.f =ᶠ[𝓝ˢ barrel] d.f)
    (pos : ∀ x ∈ c.area, Manifold.Orientation.PreservesOrientationAt o v g x)
    {w : Frame X} {w' : Frame Y} (e : w =ᶠ[𝓝ˢ c.area] pullFrame X g w') :
    c.read w =ᶠ[𝓝ˢ barrel] d.read w' := by
  apply mem_nhdsSet_iff_forall.mpr
  intro x m
  have n : c.f x ∈ c.area := ⟨_, m, rfl⟩
  have ct := (c.regular m).smoothAt
  filter_upwards [ct.near, ct.continuous.eventually (LocalDiffeoAt.smoothAt (pos _ n).regular).near,
    ct.continuous.eventually (e.filter_mono (nhds_le_nhdsSet n)),
    (eqn.filter_mono (nhds_le_nhdsSet m)).eventuallyEq_nhds]
    with y u v ye z
  change SmoothAt ambientSpace X c.f y at u
  exact Eq.trans (pullFrame_mono ye) ((u.pullFrame_comp v w').trans
      (pullFrame_congr (A := ambientSpace) w' z).eq_of_nhds)

end Chart

lemma boundaryGerm_congr {p : Ends} {w w' : BarrelFrame} (e : w =ᶠ[𝓝ˢ barrel] w') :
    BoundaryGerm p w ↔ BoundaryGerm p w' :=
  let e' := e.filter_mono (nhdsSet_mono (show rim ⊆ barrel from sdiff_subset))
  ⟨e'.symm.trans, e'.trans⟩

def chamberPoint : Solid → Manifold.Collars.DiskPoint × Band :=
  letI : Nonempty Manifold.Collars.DiskPoint := ⟨⟨0, plate_iff.mpr (by simp)⟩⟩
  invFun chamberCoords

lemma chamberPoint_chamberCoords : LeftInverse chamberPoint chamberCoords :=
  leftInverse_invFun injective_chamberCoords

lemma chamberCoords_chamberPoint : LeftInvOn chamberCoords chamberPoint bore := by
  rw [← range_chamberCoords]
  rintro _ ⟨_, rfl⟩; rw [chamberPoint_chamberCoords]

lemma positive_chamberPoint {x} (h : x ∈ bore) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation
      Manifold.Collars.planeCylinder.inside.orientation chamberPoint x :=
  (positive_chamberCoords.pointwise _).of_comp_left injective_chamberCoords
    (((Manifold.Orientation.PreservesOrientation.identity spaceOrientation).pointwise x).germ
      (eventually_of_mem (open_bore.mem_nhds h) (fun _ m => (chamberCoords_chamberPoint m).symm)))

variable (c : Inset)

def enter (h : c.area ⊆ bore) : Chart Manifold.Collars.planeCylinder.inside.orientation :=
  c.along chamberPoint (fun _ m => positive_chamberPoint (h m))
    (chamberCoords_chamberPoint.injOn.mono h)

lemma chamberCoords_enter (h : c.area ⊆ bore) {x} (m : x ∈ barrel) :
    chamberCoords ((enter c h).f x) = c.f x :=
  chamberCoords_chamberPoint (h ⟨_, m, rfl⟩)

lemma read_enter (h : c.area ⊆ bore) (w : BarrelFrame) :
    (enter c h).read (cut w) =ᶠ[𝓝ˢ barrel] c.read w := by
  refine (enter c h).read_compare c chamberCoords ?_ (fun _ _ => positive_chamberCoords.pointwise
      _) .rfl
  apply mem_nhdsSet_iff_forall.mpr
  intro x m
  filter_upwards [(c.regular m).smoothAt.continuous (open_bore.mem_nhds (h ⟨_, m, rfl⟩))] with y hy
  exact chamberCoords_chamberPoint hy

lemma slot_enter (h : c.area ⊆ bore) : (enter c h).slot = chamberCoords ⁻¹' c.slot := by
  ext x
  constructor
  · rintro ⟨_, m, rfl⟩; exact ⟨_, m, (chamberCoords_enter _ _ (bore_subset m)).symm⟩
  · rintro ⟨_, m, e⟩; exact ⟨_, m, injective_chamberCoords ((chamberCoords_enter _ _ (bore_subset m)).trans e)⟩

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere
