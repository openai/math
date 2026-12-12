import OAI.Geometry.Skein.ClockInterpolation
import OAI.Geometry.Skein.Sector.PhasedTransport

/-!
Rescaling a rectangular aperture induces a linear isomorphism on phased skein modules. The map
depends only on the two height intervals and agrees with extension by the empty filling when the
first interval lies inside the second.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG Skein.SeparatingCut
open ParallelCore Skein.Retiming Skein.Sector
open Skein.RelativeFilling Skein.RelativeFilling.Presentation Skein.RelativeFilling.FreeModule
open Skein.AnnularTrace
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open WesternCollar
noncomputable section
namespace ApertureAlgebra.Rectangle

variable (G : DiagramOperations) (k : SlotFraming.Incidence.Corridor)
open Skein.Sector.Region
open WesternCollar.Orientation (induced)
local notation "S" => SlotFraming.PieceInclusion.cut (preservesIdentity G)

def closedBand (i j : Height) :=
  SlotChart.timeLane ⁻¹' (Set.Icc i.val j.val ×ˢ Set.Icc (-(7/4)) (7/4))

def openBand (i j : Height) :=
  SlotChart.timeLane ⁻¹' (Set.Ioo i.val j.val ×ˢ Set.Ioo (-(7/4)) (7/4))
local notation "TL" => SlotChart.timeLane
local notation "χ" => SlotChart.chart k
lemma subset_chartSource (i j) : univ ×ˢ closedBand i j ⊆ (χ).source := by
  rintro ⟨p, a⟩ ⟨_, h⟩
  exact ⟨trivial,
    levels_subset_collarInterval (show _ ∈ levels from ⟨lt_of_lt_of_le i.prop.1 h.1.1, lt_of_le_of_lt h.1.2 j.prop.2⟩),
    Icc_subset_Ioo (a₁:=(-(7/4:ℝ))) (b₁:=7/4) (by norm_num) (by norm_num) h.2⟩

lemma openBand_subset_closedBand (i j) : openBand i j ⊆ closedBand i j :=
  Set.preimage_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

def region (i j : Height) : Region S := Region.withEmptyBoundary («S»:=S)
   ((χ) '' (univ ×ˢ closedBand i j))
   ((χ) '' (univ ×ˢ openBand i j))
   (((isCompact_univ.prod ((TL).toHomeomorph.isCompact_preimage.mpr
           (isCompact_Icc.prod isCompact_Icc))).image_of_continuousOn
     ((continuousOn (χ)).mono (subset_chartSource k i j))).isClosed)
   ((χ).isOpen_image (isOpen_univ.prod ((TL).continuous.isOpen_preimage _
           (isOpen_Ioo.prod isOpen_Ioo)))
     ((Set.prod_mono subset_rfl (openBand_subset_closedBand i j)).trans (subset_chartSource k i j)))
   (Set.image_mono (Set.prod_mono subset_rfl (openBand_subset_closedBand i j)))

local notation "tag" => PhasedLink.empty (SlotFraming.PieceInclusion.cut (preservesIdentity G))
local notation "R" => region G k
variable {i j x y c : Height}

def slab (i j : Height) (h : i < j) : Region.Slab S :=
  ⟨(tag).face i, (tag).face j, h, (tag).color i, (tag).color j⟩

lemma slab_trivialBoundary (i j : Height) (h : i < j) : (slab G i j h).piece.TrivialBoundary :=
 let s : Band := { lo := i.val, hi := j.val, lt := h, levels _ k :=
    ⟨lt_of_lt_of_le i.prop.1 k.1, lt_of_le_of_lt k.2 j.prop.2⟩ }
 Meridian.trivialBoundary_ambientSlab S s

theorem slabInclusion (i j : Height) (h : i < j) :
    SlotFraming.PieceInclusion.Inclusion (R i j) (slab G i j h).piece := by
 refine ⟨TrivialBoundary.idle, slab_trivialBoundary G _ _ h, ?_, ?_⟩
 · rintro w ⟨x, t, v⟩; rw [← v]; change height ((χ) x) ∈ Icc _ _; erw [SlotChart.height_chart k x (subset_chartSource k _ _ t)]; exact t.2.1
 rintro w ⟨x, t, v⟩; rw [← v]; change height ((χ) x) ∈ Ioo _ _; erw [SlotChart.height_chart k x (subset_chartSource k _ _ ⟨trivial, openBand_subset_closedBand i j t.2⟩)]; exact t.2.1

section motion

def rescalePoint (a : Euclidean 2) (p : SupportedClock) : Euclidean 2 :=
  (TL).symm (p.clock ((TL) a).1, ((TL) a).2)

lemma coords_rescalePoint (a : Euclidean 2) (p : SupportedClock) :
    TL (rescalePoint a p) = (p.clock ((TL) a).1, ((TL) a).2) :=
  (TL).apply_symm_apply ..

lemma move_chart (z : Torus) (a : Euclidean 2) (p : SupportedClock) (t : (z, a) ∈ (χ).source) :
    (p.move S).f ((χ) (z, a)) = (χ) (z, rescalePoint a p) := by
  change (p.move S).f ((S).collar (((TL) a).1, SlotChart.width k z.swap ((TL) a).2)) =
      (S).collar (((TL) (rescalePoint a p)).1, SlotChart.width k z.swap ((TL) (rescalePoint a p)).2)
  rw [p.onChart _ _ t.2.1, coords_rescalePoint]

private lemma move_mem_carrier {p : SupportedClock} (g : RetimesCut p ((tag).color i)
      ((tag).color x)) (d : RetimesCut p ((tag).color j) ((tag).color y))
    (t : (S).X) (v : t ∈ (R i j).carrier) : (p.move S).f t ∈ (R x y).carrier := by
  obtain ⟨⟨z, a⟩, t, rfl⟩ := v
  refine ⟨(z, rescalePoint a p), ⟨trivial, ?_⟩,
      (move_chart G k z a p (subset_chartSource k _ _ t)).symm⟩
  change TL (rescalePoint a p) ∈ _ ×ˢ _; rw [coords_rescalePoint]
  refine ⟨⟨?_, ?_⟩, t.2.2⟩
  exacts [(show p.clock i.val = x.val from g.face.time) ▸ p.clock.mono.monotone t.2.1.1,
    (show p.clock j.val = y.val from d.face.time) ▸ p.clock.mono.monotone t.2.1.2]

private lemma move_mem_freeRegion {p : SupportedClock} (g : RetimesCut p ((tag).color i)
      ((tag).color x)) (d : RetimesCut p ((tag).color j) ((tag).color y))
    (t : (S).X) (v : t ∈ (R i j).freeRegion) : (p.move S).f t ∈ (R x y).freeRegion := by
  obtain ⟨⟨z, a⟩, t, rfl⟩ := v
  refine ⟨(z, rescalePoint a p), ⟨trivial, ?_⟩,
      (move_chart G k z a p (subset_chartSource k _ _ ⟨trivial,
          openBand_subset_closedBand i j t.2⟩)).symm⟩
  change TL (rescalePoint a p) ∈ _ ×ˢ _; rw [coords_rescalePoint]
  refine ⟨⟨?_, ?_⟩, t.2.2⟩
  exacts [(show p.clock i.val = x.val from g.face.time) ▸ p.clock.mono t.2.1.1,
    (show p.clock j.val = y.val from d.face.time) ▸ p.clock.mono t.2.1.2]

theorem transport {p : SupportedClock} (g : RetimesCut p ((tag).color i) ((tag).color x))
    (d : RetimesCut p ((tag).color j) ((tag).color y)) :
    RegionTransport (p.move S) (region G k i j) (region G k x y) := by
  refine ⟨TrivialBoundary.idle, TrivialBoundary.idle, fun t => ⟨fun r => ?_,
        move_mem_carrier G k g d t⟩, fun t => ⟨fun r => ?_, move_mem_freeRegion G k g d t⟩⟩
  · have z := move_mem_carrier G k (p := p.inv) g.rev d.rev _ r; rw [SupportedClock.rev_move, PositiveDiffeomorph.symm_f, Diffeomorph.symm_apply_apply] at z; exact z
  have z := move_mem_freeRegion G k (p := p.inv) g.rev d.rev _ r; rw [SupportedClock.rev_move, PositiveDiffeomorph.symm_f, Diffeomorph.symm_apply_apply] at z; exact z

end motion

open Skein.Sector.PhasedSupport

lemma height_mem_Icc (p : i < j) (u : (S).X) (t : u ∈ (R i j).carrier) :
    i.val ≤ (S).height u ∧ (S).height u ≤ j.val := (slabInclusion G k i j p).carrier_subset t

lemma height_mem_Ioo (p : i < j) (u : (S).X) (t : u ∈ (R i j).freeRegion) :
    i.val < (S).height u ∧ (S).height u < j.val := (slabInclusion G k i j p).free_subset t

lemma inclusion (e : i ≤ x) (v : y ≤ j) : SlotFraming.PieceInclusion.Inclusion (R x y) (R i j) := by
 refine ⟨TrivialBoundary.idle, TrivialBoundary.idle, fun z h => ?_ , fun z h => ?_⟩
 · obtain ⟨r, h, m⟩ := h
   exact ⟨r, ⟨h.1, ⟨le_trans (show i.val ≤ x.val from e) h.2.1.1, le_trans h.2.1.2
           (show y.val ≤ j.val from v)⟩, h.2.2⟩, m⟩
 obtain ⟨r, h, m⟩ := h
 exact ⟨r, ⟨h.1, ⟨lt_of_le_of_lt (show i.val ≤ x.val from e) h.2.1.1, lt_of_lt_of_le h.2.1.2
         (show y.val ≤ j.val from v)⟩, h.2.2⟩, m⟩

private theorem height_chart (r : TorusTube) (h : r ∈ univ ×ˢ (closedBand i j)) :
    (S).height ((χ) r) = (TL r.2).1 :=
  SlotChart.height_chart k r (subset_chartSource k i j h)

lemma mem_carrier_of_height {z : (S).X} (h : z ∈ (R i j).carrier) (p : x.val ≤ (S).height z)
    (q : (S).height z ≤ y.val) :
    z ∈ (R x y).carrier := by
 obtain ⟨r, v, rfl⟩ := h
 exact ⟨r, ⟨trivial, ⟨height_chart G k r v ▸ p, height_chart G k r v ▸ q⟩, v.2.2⟩, rfl⟩

/-- Adjacent height intervals share the full transverse section at the cut. -/
theorem gluing (p : i < j) (q : j < x) : Gluing (R j x) (R i j) (R i x) := by
 let e : SlotFraming.PieceInclusion.Inclusion (R i j) (R i x) := Rectangle.inclusion G k le_rfl q.le
 let v : SlotFraming.PieceInclusion.Inclusion (R j x) (R i x) := Rectangle.inclusion G k p.le le_rfl
 refine ⟨?_, v.free_subset, e.free_subset, ?_, ?_, fun _ _ => EventuallyEq.rfl,
     fun _ _ => EventuallyEq.rfl,
    fun _ => ⟨fun _ => EventuallyEq.rfl, fun _ => EventuallyEq.rfl⟩,
    fun _ => ⟨fun _ => EventuallyEq.rfl, fun _ => EventuallyEq.rfl⟩⟩
 · refine Subset.antisymm (fun z h => ?_ ) (union_subset v.carrier_subset e.carrier_subset)
   rcases le_total j.val ((S).height z) with k'|k'
   · exact Or.inl (mem_carrier_of_height _ _ h k' (height_mem_Icc G k (p.trans q) z h).2)
   exact Or.inr (mem_carrier_of_height _ _ h (height_mem_Icc G k (p.trans q) z h).1 k')
 · rintro z ⟨h, i⟩; exact ⟨h, fun w => (height_mem_Ioo G k q z w).1.not_ge (height_mem_Icc G k p z i).2⟩
 rintro z ⟨h, i⟩; exact ⟨i, fun w => (height_mem_Ioo G k p z w).2.not_ge (height_mem_Icc G k q z h).1⟩

variable (p : i < j) (q : j < x)

def glue (t : Region.PhasedFilling (region G k j x)) (r : Region.PhasedFilling (region G k i j)) :
    Region.PhasedFilling (region G k i x) :=
  (gluing G k p q).gluePhasedFilling t r

end ApertureAlgebra.Rectangle

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Skein Skein.SeparatingCut
open ExoticSphere.ParallelCore Skein.Retiming Skein.Sector
open OAI.Algebra.BigradedComplex Skein.RelativeFilling Skein.RelativeFilling.Presentation
open Skein.AnnularTrace
open ExoticSphere.WesternCollar
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
noncomputable section

open Skein.Sector.PhasedSupport Skein.Sector.Region

namespace ExoticSphere.ApertureAlgebra.Rescaling
variable (G : DiagramOperations) (k : SlotFraming.Incidence.Corridor)
variable {i j x y c d : Height}
local notation "S" => SlotFraming.PieceInclusion.cut (preservesIdentity G)
local notation "R" => Rectangle.region G k
local notation "pO" => PhasedLink.empty (SlotFraming.PieceInclusion.cut (preservesIdentity G))
local notation "TL" => SlotChart.timeLane

abbrev MapsLevel (p : SupportedClock) (x y : Height) := RetimesCut p ((pO).color x) ((pO).color y)

abbrev transport {p} (h : MapsLevel G p i x) (r : MapsLevel G p j y) := Rectangle.transport G k h r

lemma interpolate_mem_freeRegion {p q : SupportedClock} (a : (S).X) (h : a ∈ (R i j).freeRegion)
    (u : x < y) (v : (p.move S).f a ∈ (R x y).freeRegion) (z : (q.move S).f a ∈ (R x y).freeRegion)
    (t : ℝ) :
   ((ClockInterpolation.program p q t).move S).f a ∈ (R x y).freeRegion := by
  obtain ⟨⟨m, a⟩, r, rfl⟩ := h
  let f := (ClockInterpolation.program p q t)
  let χ := SlotChart.chart k
  have e : (m, a) ∈ χ.source :=
    Rectangle.subset_chartSource k _ _ ⟨trivial, Rectangle.openBand_subset_closedBand i j r.2⟩
  refine ⟨(m, Rectangle.rescalePoint a f), ⟨trivial, ?_⟩, (Rectangle.move_chart G k m a _ e).symm⟩
  change TL _ ∈ _ ×ˢ _; rw [Rectangle.coords_rescalePoint]; refine ⟨?_, r.2.2⟩
  have g : (S).height (χ (m, a)) = (TL a).1 := SlotChart.height_chart k _ e
  apply ClockInterpolation.program_mem_Ioo
  · erw [← g, ← p.height (S)]; exact Rectangle.height_mem_Ioo G k u _ v
  erw [← g, ← q.height S]; exact Rectangle.height_mem_Ioo G k u _ z

open Skein.ClockInterpolation

lemma cls_eq_of_rescaling {p q : SupportedClock} {F : Region.PhasedFilling (R i j)} {K t v}
    (h : i < j) (t₀ : x < y) (s : TransportsOn (p.move S) F K (B := (R x y)) t)
    (a : TransportsOn (q.move S) F K v) :
    t.cls = v.cls := by
  let Z := R x y; let A := R i j
  rcases exists_supported_isotopy p q S A.freeRegion_open (fun r t => by
    apply levels_subset_collarInterval
    let b := Rectangle.height_mem_Ioo G k h r t
    exact ⟨lt_trans i.prop.1 b.1, lt_trans b.2 j.prop.2⟩) Z.freeRegion_open s.source_support.compact s.source_support.subset_freeRegion
     (fun t => image_subset_iff.mpr (fun x p => interpolate_mem_freeRegion G k x (s.source_support.subset_freeRegion p) t₀
       (s.target_support.subset_freeRegion (mem_image_of_mem _ p)) (a.target_support.subset_freeRegion (mem_image_of_mem _ p)) _)) with ⟨m, r, k⟩
  exact TransportsOn.cls_eq_of_isotopy TrivialBoundary.idle s a r k

lemma transport_independent (e : i < j) (v : x < y) {p q : SupportedClock} (a : MapsLevel G p i x)
    (b : MapsLevel G p j y) (A : MapsLevel G q i x) (B : MapsLevel G q j y) :
 (transport G k a b).linearMap = (transport G k A B).linearMap := by
 apply Region.PhasedModule.linear_ext; intro x
 rw [RegionTransport.linearMap_cls, RegionTransport.linearMap_cls]
 obtain ⟨K, u⟩ := CompactSupport.exists_support TrivialBoundary.idle x
 exact cls_eq_of_rescaling G k e v (TransportsOn.pushPhased (transport G k a b) u)
   (TransportsOn.pushPhased (transport G k A B) u)

abbrev fit {G : DiagramOperations} {i j x y : Height} (u : i < j) (h : x < y) :=
  HeightChange.ofCompatible (PhasedLink.equivalentCuts (D := PhasedLink.empty
        (SlotFraming.PieceInclusion.cut (preservesIdentity G))) (E := PhasedLink.empty
        (SlotFraming.PieceInclusion.cut (preservesIdentity G))) u h)

def rescale (u : i < j) (h : x < y) :=
  RegionTransport.linearMap (transport G k (fit (G := G) u h).left (fit (G := G) u h).right)

lemma rescale_eq_transport {p : SupportedClock} (u : i < j) (h : x < y) (a : MapsLevel G p i x)
    (b : MapsLevel G p j y) :
 rescale G k u h = (transport G k a b).linearMap := transport_independent G k u h
   (fit (G := G) u h).left (fit (G := G) u h).right a b

lemma rescale_bijective (u : i < j) (h : x < y) : Bijective (rescale G k u h) :=
  RegionTransport.linearMap_bijective _

lemma rescale_comp (u : i < j) (v : x < y) (w : c < d) :
    rescale G k v w ∘ₗ rescale G k u v = rescale G k u w := by
 let F := fit (G := G) u v; let Y := fit (G := G) v w
 rw [rescale_eq_transport G k u v F.left F.right, rescale_eq_transport G k v w Y.left Y.right,
     rescale_eq_transport G k u w (F.left.seq Y.left) (F.right.seq Y.right),
     RegionTransport.linearMap_comp]
 exact RegionTransport.linearMap_congr _ _ (SupportedClock.trans_move ..).symm

lemma rescale_eq_inclusion (s : SlotFraming.PieceInclusion.Inclusion (R i j) (R x y)) (u : i < j)
    (v : x < y) :
  rescale G k u v = s.includePhased := by
  apply Region.PhasedModule.linear_ext; intro y
  let B := fit (G := G) u v; let h := transport G k B.left B.right
  obtain ⟨K, t⟩ := CompactSupport.exists_support TrivialBoundary.idle y
  rw [rescale, RegionTransport.linearMap_cls, SlotFraming.PieceInclusion.Inclusion.includePhased_class]; exact cls_eq_of_rescaling G k u v (TransportsOn.pushPhased h t)
     (p := B.reparametrization) (q := SupportedClock.neutral) ((SupportedClock.neutral_move S) ▸ (TransportsOn.extend s t))

lemma rescale_eq_extend (e : x ≤ i) (v : j ≤ y) (u : i < j) (r : x < y) :
  rescale G k u r = (Rectangle.inclusion G k e v).includePhased := rescale_eq_inclusion G k
    (Rectangle.inclusion G k e v) u r

end ExoticSphere.ApertureAlgebra.Rescaling

end

end OAI.Geometry
