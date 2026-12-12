import OAI.Geometry.ExoticSphere.PageCuts.NormalizedBelts
import OAI.Geometry.ExoticSphere.PageCuts.SeparatingDiagrams
import OAI.Geometry.Skein.DiskDensity.DiskFamilies

/-!
An ambient height function defines the cutting band. Deformation away from the slits preserves the
germ of a strand.
-/

/-! ## Cuts and slit models -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open Manifold.Collars.InteriorCuts Skein.TangleCategory
open Skein.SeamAction (signed)

section
open LittleDisks Skein.Cylinder

def PortSurface.many (I : Type) [Finite I] : PortSurface where
  Y := Skein.DiskDensity.disjointUnion (fun _ : I => Manifold.Collars.openSquare)
  Port := I
  slot := (Skein.DiskDensity.summandInclusions _).e
  cover := Skein.DiskDensity.disjointUnionTotal _
  sep := (Skein.DiskDensity.summandInclusions _).disjointImages

variable (F G : PortSurface)

def PortSurface.mux : DisjointPlacements (fun _ : F.Port => Manifold.Collars.openSquare) F.Y :=
  ⟨F.slot, F.sep⟩

lemma PortSurface.total : Skein.DiskDensity.Total F.mux := F.cover

lemma PortSurface.unique {i j : F.Port} {x y : Manifold.Collars.openSquare.X}
    (h : (F.slot i).f x = (F.slot j).f y) : i = j ∧ x = y := by
  obtain rfl := Skein.DiskDensity.mux_tag F.mux h
  exact ⟨rfl, (F.slot _).inj h⟩

def portEmbedding (dst : F.Port → G.Port) (bar : F.Port → LittleDisk ℝ)
    (uniq : ∀ i j, dst i = dst j → ∀ y z, Manifold.Collars.SquareCoordinates.line (bar i) y =
        Manifold.Collars.SquareCoordinates.line (bar j) z → i = j) :
    PortEmbedding F G := by
  let m : DisjointPlacements (fun _ : F.Port => Manifold.Collars.openSquare) G.Y := {
    e i := (Manifold.Collars.SquareCoordinates.scaleFirst (bar i)).comp (G.slot (dst i))
    disjointImages := by
      intro i j h
      apply disjoint_left.mpr
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      obtain ⟨e, xy⟩ :
          dst i = dst j ∧ (Manifold.Collars.SquareCoordinates.scaleFirst (bar i)).f x =
            (Manifold.Collars.SquareCoordinates.scaleFirst (bar j)).f y :=
        G.unique hy.symm
      exact h (uniq _ _ e x.1 y.1 (congrArg Prod.fst xy)) }
  exact {
    dst := dst
    interval := bar
    inc := F.total.desc m
    via i := Manifold.Collars.OrientedEmbedding.ext_fun <| funext (F.total.desc_on m i) }

variable {F G}

lemma PortEmbedding.mem (a : PortEmbedding F G) (j) (p : Manifold.Collars.openSquare.X) :
    (G.slot j).f p ∈ range a.inc.f ↔ ∃ i, a.dst i = j ∧ p.1.val ∈ (a.interval i).openBall := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨i, z, rfl⟩ := F.cover x
    rw [a.eqn] at h
    obtain ⟨rfl, rfl⟩ := G.unique h
    exact ⟨i, rfl, Manifold.Collars.SquareCoordinates.line_core ..⟩
  · rintro ⟨i, rfl, h⟩
    obtain ⟨x, rfl⟩ := (Manifold.Collars.SquareCoordinates.scaleFirst_mem _ p).mpr h
    exact ⟨_, a.eqn _ _⟩

lemma SinglePortEmbedding.mem (a : SinglePortEmbedding F) (p : Manifold.Collars.openSquare.X) :
    p ∈ range a.inc.f ↔ ∃ i, p.1.val ∈ (a.interval i).openBall := by
  change (single.slot ()).f p ∈ _ ↔ _
  rw [PortEmbedding.mem]
  exact exists_congr fun i => and_iff_right (show (() : Unit) = () from rfl)

variable (F)

lemma PortSurface.exists_land : Nonempty (SinglePortEmbedding F) := by
  let f (n : ℕ) := 1 / ((n : ℝ)+1)
  have sf : StrictAnti f := by
    intro i j h
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 1)
  let p (n : ℕ) := LittleDisk.interval (show -1 ≤ f (n+1) from
    le_trans (by norm_num : (-1:ℝ) ≤ 0) (by unfold f; positivity))
    ((sf.antitone (Nat.zero_le n)).trans (by simp [f])) (sf (Nat.lt_succ_self _))
  have h {i j : ℕ} (lt : i < j) (y z) :
      Manifold.Collars.SquareCoordinates.line (p i) y ≠ Manifold.Collars.SquareCoordinates.line
        (p j) z := by
    intro e
    have lo := Manifold.Collars.SquareCoordinates.line_core (p i) y
    have hi := Manifold.Collars.SquareCoordinates.line_core (p j) z
    rw [e] at lo
    simp only [p, Homothety.openBall_real, LittleDisk.lo_interval, LittleDisk.hi_interval,
        mem_Ioo] at lo hi
    exact (sf.antitone (show i+1 ≤ j from lt)).not_gt (lo.1.trans hi.2)
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat F.Port
  refine ⟨portEmbedding F single (fun _ => ()) (fun i => p (k i)) fun i j _ y z e => ?_⟩
  rcases lt_trichotomy (k i) (k j) with l|l|l
  · exact (h l y z e).elim
  · exact hk l
  · exact (h l z y e.symm).elim

def PortSurface.choosePlacement : SinglePortEmbedding F := Classical.choice F.exists_land

end

/-- A cutting band with global height. -/
structure CuttingBand (F : PortSurface) (M : Manifold.Collars.OrientedManifold 3) where
  height : M.X → ℝ
  continuous : Continuous height
  band : Manifold.Collars.OrientedEmbedding (slab F.Y) M
  height_band (p) : height (band.f p) = p.2.val
  fills (x) : |height x| < 1 → x ∈ range band.f

lemma orientHeight_ct (d) : Continuous (orientHeight d) := by
  cases d; exact continuous_id.neg; exact continuous_id

lemma signed_val (d : Bool) (t : OpenUnit) : (signed d t).val = orientHeight d t.val := by
  cases d <;> rfl

variable {F : PortSurface} {M : Manifold.Collars.OrientedManifold 3}

namespace CuttingBand
variable (B : CuttingBand F M)

def welt : OrientedBicollar F.Y M where
  band := B.band
  proper s := by
    rw [show B.band.f '' {p | |p.2.val| ≤ s.val} = {x | |B.height x| ≤ s.val} from ?_]
    · exact isClosed_le B.continuous.abs continuous_const
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩; rwa [B.height_band]
    · intro h
      obtain ⟨p, rfl⟩ := B.fills x (h.trans_lt s.2.2)
      exact ⟨p, B.height_band p ▸ h, rfl⟩

lemma range_core_iff_height_zero (x) : x ∈ range B.welt.midsection ↔ B.height x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩; exact B.height_band _
  · intro h
    obtain ⟨⟨y, t⟩, rfl⟩ := B.fills x (by simp [h])
    rw [B.height_band] at h
    obtain rfl : t = 0 := Subtype.ext h
    exact ⟨y, rfl⟩

def air (d : Bool) : TopologicalSpace.Opens M.X :=
  ⟨{x | 0 < orientHeight d (B.height x)}, isOpen_lt continuous_const ((orientHeight_ct _).comp B.continuous)⟩

def U (d : Bool) : Manifold.Collars.OrientedManifold 3 := openPart M (B.air d)

private lemma range_air (d) (x) :
    x ∈ range (openInclusion M (B.air d)).f ↔ 0 < orientHeight d (B.height x) :=
  ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

private lemma hit (d y t) :
    B.band.f (y, signed d t) ∈ range (openInclusion M (B.air d)).f := by
  rw [B.range_air, B.height_band, signed_val, orientHeight_orientHeight]; exact t.2.1

def cut : SeparatingCut F.Y M (B.U false) (B.U true) := by
  refine B.welt.separate (openInclusion M (B.air false)) (openInclusion M (B.air true)) ?_ ?_
    (fun x => B.hit false x.1 x.2) (fun x => B.hit true x.1 x.2)
  · ext x
    rw [mem_union, B.range_air, B.range_air, mem_compl_iff, B.range_core_iff_height_zero]
    change 0 < -_ ∨ 0 < _ ↔ _ ≠ _
    rw [neg_pos, ne_iff_lt_or_gt]
    rfl
  · refine disjoint_left.mpr fun x w e =>
      ((B.range_air true x).mp e).not_gt (neg_pos.mp ((B.range_air false x).mp w))

abbrev side (d) := sideInclusion (U := B.U) B.cut d

abbrev collar (d) := cutCollar (U := B.U) B.cut d

lemma side_range (d x) : x ∈ range (B.side d).f ↔ 0 < orientHeight d (B.height x) := by
  cases d <;> exact B.range_air ..

lemma height_side (d x) : 0 < orientHeight d (B.height ((B.side d).f x)) :=
  (B.side_range _ _).mp (mem_range_self x)

lemma meet (d y t) :
    (B.side d).f ((B.collar d).innerCollar (y, t)) = B.band.f (y, signed d t) := by
  cases d; exact B.cut.meetW ..; exact B.cut.meetE ..

lemma hue (d) : PreservesSideOrientation d (B.collar d) := by
  cases d; exact B.cut.positiveWest; exact B.cut.positiveEast

lemma lift_side (d y t x) (h : B.band.f (y, t) = (B.side d).f x) :
    ∃ u, signed d u = t ∧ (B.collar d).innerCollar (y, u) = x := by
  have hp : 0 < orientHeight d t.val := by simpa only [← h, B.height_band] using B.height_side d x
  let u : OpenUnit := ⟨_, hp, by rw [← abs_of_pos hp, orientHeight_abs]; exact abs_lt.mpr t.2⟩
  have e : signed d u = t := Subtype.ext ((signed_val _ _).trans (orientHeight_orientHeight ..))
  refine ⟨u, e, (B.side d).inj ?_⟩
  rwa [B.meet, e]

end CuttingBand

variable {G : PortSurface} {N : Manifold.Collars.OrientedManifold 3}

structure RespectsBand (A : CuttingBand F M) (B : CuttingBand G N) (i : PortEmbedding F G)
    (j : Manifold.Collars.OrientedEmbedding M N) :
    Prop where
  height (x) : B.height (j.f x) = A.height x
  band (y t) : j.f (A.band.f (y, t)) = B.band.f (i.inc.f y, t)

namespace RespectsBand
variable {A : CuttingBand F M} {B : CuttingBand G N} {i : PortEmbedding F G}
  {j : Manifold.Collars.OrientedEmbedding M N} (g : RespectsBand A B i j)

include g in
lemma reflects_band (x) : j.f x ∈ range B.band.f → x ∈ range A.band.f := by
  rintro ⟨p, h⟩
  apply A.fills
  rw [← g.height, ← h, B.height_band]
  exact abs_lt.mpr p.2.2

include g in
lemma sides (d x) : j.f x ∈ range (B.side d).f ↔ x ∈ range (A.side d).f := by
  rw [B.side_range, g.height, A.side_range]

def lift (g : RespectsBand A B i j) (d) : Manifold.Collars.OrientedEmbedding (A.U d) (B.U d) :=
  pull ((A.side d).comp j) (B.side d) fun x =>
    (g.sides d _).mpr (mem_range_self x)

lemma side_lift (d x) : (B.side d).f ((g.lift d).f x) = j.f ((A.side d).f x) :=
  pull_val ((A.side d).comp j) ..

lemma lift_collar (d y t) :
    (g.lift d).f ((A.collar d).innerCollar (y, t)) = (B.collar d).innerCollar (i.inc.f y, t) := by
  apply (B.side d).inj
  rw [g.side_lift, A.meet, B.meet, g.band]

end RespectsBand

/-- Input for the induced cut. -/
structure InducedCutData (B : CuttingBand G N) (i : PortEmbedding F G)
    (j : Manifold.Collars.OrientedEmbedding M N) :
    Prop where
  fits (y t) : B.band.f (i.inc.f y, t) ∈ range j.f
  covers (x) : |B.height (j.f x)| < 1 → ∃ y t, B.band.f (i.inc.f y,t) = j.f x

namespace InducedCutData
variable {B : CuttingBand G N} {i : PortEmbedding F G} {j : Manifold.Collars.OrientedEmbedding M N}

private def rails (r : InducedCutData B i j) : Manifold.Collars.OrientedEmbedding (slab F.Y) M :=
  pull (i.inc.onCylinder.comp B.band) j fun p => r.fits p.1 p.2

private lemma rails_eq (r : InducedCutData B i j) (y t) :
    j.f (r.rails.f (y, t)) = B.band.f (i.inc.f y, t) :=
  pull_val (i.inc.onCylinder.comp B.band) ..

def cuttingBand (r : InducedCutData B i j) : CuttingBand F M where
  height x := B.height (j.f x)
  continuous := B.continuous.comp j.embedding.continuous
  band := r.rails
  height_band := by rintro ⟨y,t⟩; rw [r.rails_eq,B.height_band]
  fills x h := by
    obtain ⟨y, t, e⟩ := r.covers x h
    exact ⟨(y, t), j.inj ((r.rails_eq ..).trans e)⟩

lemma respectsBand (r : InducedCutData B i j) : RespectsBand r.cuttingBand B i j where
  height _ := rfl
  band := r.rails_eq

end InducedCutData

/-- Depth on slit slab (increases away from the collar). -/
def sideDepth (d : Bool) (x : Band) : ℝ := if d then 1+x.val else 1-x.val

lemma sideDepth_seam (d t) : sideDepth d (seamX d t) = t.val := by
  cases d <;> simp [sideDepth, seamX]

lemma sideDepth_inj (d) : Injective (sideDepth d) := by
  cases d <;> intro x y h <;> exact Subtype.ext (by simpa [sideDepth] using h)

lemma sideDepth_pos (d) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      (cond d Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation.neg)
      (sideDepth d) := by
  cases d
  · exact Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.negative_real
        (f := fun x => 1 - x) (by fun_prop) (by simp))
  · exact Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
        (f := fun x => 1 + x) (by fun_prop) (by simp))

lemma sideDepth_here (d x) : Skein.FramedFamily.LocalDiffeoAt openBand R (sideDepth d) x :=
  (sideDepth_pos d).regular x

lemma sideDepth_ct (d) : Continuous (sideDepth d) := by
  cases d; exact continuous_const.sub continuous_subtype_val; exact continuous_const.add continuous_subtype_val

lemma sideDepth_mem (d x) : sideDepth d x ∈ Ioo 0 2 := by
  unfold sideDepth
  split <;> constructor <;> linarith [x.2.1, x.2.2]

def fromDepth (d : Bool) {D : ℝ} (h : D ∈ Ioo (0 : ℝ) 2) : Band :=
  ⟨orientHeight d (D-1), by apply abs_lt.mp; rw [orientHeight_abs, abs_lt]; constructor <;> linarith [h.1, h.2]⟩

lemma sideDepth_fromDepth (d) {D} (h : D ∈ Ioo (0 : ℝ) 2) : sideDepth d (fromDepth d h) = D := by
  cases d <;> simp [sideDepth, fromDepth, orientHeight]

/-- Exact slit model for one side. -/
structure SlitModel (B : CuttingBand F M) (d : Bool) where
  mid : PortSurface
  entry : PortEmbedding F mid
  into : Manifold.Collars.OrientedEmbedding (B.U d) (slab mid.Y)
  cuff (y t) : into.f ((B.collar d).innerCollar (y, t)) = (entry.inc.f y, seamX d t)
  slit (p) : p ∈ range into.f ↔ (sideDepth d p.2 ≤ 1 → p.1 ∈ range entry.inc.f)

namespace SlitModel
variable {B : CuttingBand F M} {d : Bool} (H : SlitModel B d)

lemma preservesEnd : PreservesEnd d (B.collar d) H.into H.entry.inc where
  eqn := H.cuff
  detects x t e := by
    obtain ⟨y, hy⟩ := (H.slit _).mp (mem_range_self x) (by
      rw [e, sideDepth_seam]; exact t.2.2.le)
    exact ⟨y, H.into.inj (by rw [H.cuff]; exact Prod.ext hy.symm e)⟩

def sectorMerge : SectorMerge d F (B.collar d) where
  mid := H.mid
  entry := H.entry
  into := H.into
  end_ok := H.preservesEnd
  sink := H.mid.choosePlacement

/-- Positivity test using connectedness from the collar. -/
lemma positive {f : (B.U d).X → (slab G.Y).X} (i : PortEmbedding F G)
    (cuff : ∀ y t, f ((B.collar d).innerCollar (y, t)) = (i.inc.f y, seamX d t))
    (loc : ∀ x, Skein.FramedFamily.LocalDiffeoAt (B.U d).toOpenManifold
        (slab G.Y).toOpenManifold f x)
    (reach : ∀ x, ∃ s, IsPreconnected s ∧ x ∈ s ∧ ∃ y t, (B.collar d).innerCollar (y, t) ∈ s) :
    Manifold.Orientation.PreservesOrientation (B.U d).orientation (slab G.Y).orientation f := by
  have e : f ∘ (B.collar d).innerCollar = i.inc.onCylinder.f ∘ (standardCollar d F.Y).innerCollar :=
    funext fun p => cuff p.1 p.2
  apply Manifold.Orientation.positive_of
  intro x
  obtain ⟨s, hs, hx, y, t, h⟩ := reach x
  have p :=
    Manifold.Orientation.PreservesOrientation.comp (standardCollar_preservesSideOrientation d F.Y)
      i.inc.onCylinder.preservesOrientation
  rw [← e] at p
  exact (((Manifold.Orientation.PreservesOrientation.pointwise (B.hue d) (y, t)).of_comp_right
        (p.pointwise (y, t)))).extend hs
    (fun z _ => loc z) h hx

end SlitModel
end PageCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open Manifold.Collars.InteriorCuts Skein.TangleCategory

namespace SlitModel
variable {F : PortSurface} {M : Manifold.Collars.OrientedManifold 3}
variable {B : CuttingBand F M} {d : Bool} (H : SlitModel B d)

private lemma also {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f)
    {K : Set Y} (hc : IsCompact K) (hs : K ⊆ range f) : IsCompact (f ⁻¹' K) := by
  rw [hf.isCompact_iff, image_preimage_eq_of_subset hs]
  exact hc

private lemma exists_compact_slit_neighborhood {s : Set M.X} (hc : IsCompact s) :
    ∃ a, 1 < a ∧ a < 2 ∧ ∃ K, IsCompact K ∧ K ⊆ range H.entry.inc.f ∧
      ∀ x, (B.side d).f x ∈ s → sideDepth d (H.into.f x).2 ≤ a → (H.into.f x).1 ∈ K := by

  let Sd := s ∩ {x | (1:ℝ)/2 ≤ orientHeight d (B.height x)}
  have Sd_c : IsCompact Sd :=
    hc.inter_right (isClosed_le continuous_const ((orientHeight_ct d).comp B.continuous))
  let T := (B.side d).f ⁻¹' Sd
  have Tc : IsCompact T := also (B.side d).embedding.isInducing Sd_c fun _ h =>
    (B.side_range _ _).mpr ((show (0 : ℝ) < 1/2 by norm_num).trans_le h.2)
  let bad := (range H.entry.inc.f)ᶜ
  let f x := (H.into.f x).1
  let r x := sideDepth d (H.into.f x).2
  have fc : Continuous f := H.into.embedding.continuous.fst
  have rc : Continuous r := (sideDepth_ct d).comp H.into.embedding.continuous.snd
  have cbad : IsCompact (T ∩ f ⁻¹' bad) :=
    Tc.inter_right (H.entry.inc.embedding.isOpen_range.isClosed_compl.preimage fc)
  obtain ⟨a, al, au, ag⟩ : ∃ a, 1 < a ∧ a < 2 ∧ ∀ x ∈ T ∩ f ⁻¹' bad, a < r x := by
    by_cases h : (T ∩ f ⁻¹' bad).Nonempty
    · obtain ⟨x, hx, hmin⟩ := cbad.exists_isMinOn h rc.continuousOn
      have gt : 1 < r x := lt_of_not_ge fun le => hx.2 ((H.slit _).mp (mem_range_self x) le)
      obtain ⟨a, l, u⟩ := exists_between gt
      exact ⟨a, l, u.trans (sideDepth_mem d _).2, fun z hz => u.trans_le (hmin hz)⟩
    exact ⟨3/2, by norm_num, by norm_num, fun x hx => (h ⟨x, hx⟩).elim⟩

  let Sw := s ∩ {x | |B.height x| ≤ 1/2}
  have Sw_c : IsCompact Sw := hc.inter_right (isClosed_le B.continuous.abs continuous_const)
  have Sw_b : Sw ⊆ range B.band.f := fun x hx =>
    B.fills x (hx.2.trans_lt (by norm_num))
  have Wc : IsCompact (B.band.f ⁻¹' Sw) := also B.band.embedding.isInducing Sw_c Sw_b
  refine ⟨a, al, au, _, (Wc.image (H.entry.inc.embedding.continuous.comp continuous_fst)).union
    ((Tc.inter_right (isClosed_le rc (continuous_const (y := a)))).image fc), ?_, ?_⟩
  · apply union_subset
    · rintro _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨x, ⟨hx, (hr : r x ≤ a)⟩, rfl⟩
      exact not_not.mp (fun h => hr.not_gt (ag x ⟨hx, h⟩))
  intro x h hr
  rcases le_total ((1:ℝ)/2) (orientHeight d (B.height ((B.side d).f x))) with l|l
  · exact .inr ⟨x, ⟨⟨h, l⟩, hr⟩, rfl⟩
  left
  have hw : (B.side d).f x ∈ Sw := ⟨h,show |_| ≤ (1:ℝ)/2 by
    rw [← orientHeight_abs d, abs_of_pos (B.height_side d x)]; exact l⟩
  obtain ⟨⟨y, t⟩, e⟩ := Sw_b hw
  refine ⟨(y, t), by rwa [mem_preimage, e], ?_⟩
  obtain ⟨u, -, rfl⟩ := B.lift_side d y t x e
  rw [H.cuff]; rfl

private structure SlitDeformation (H : SlitModel B d) (s : Set M.X) where
  a : ℝ
  p : Manifold.Collars.IncreasingDiffeo
  one : p 0 = 1
  two : p 2 = 2
  high (x) : a < x → p x = x
  e : H.mid.Y.X → ℝ
  smoothAt (y) : SmoothAt H.mid.Y.toOpenManifold R e y
  mem (y) : e y ∈ Icc 0 1
  highWater (y) : y ∉ range H.entry.inc.f → e y = 1
  still (x) : (B.side d).f x ∈ s → sideDepth d (H.into.f x).2 ≤ a →
    ∀ᶠ y in 𝓝 (H.into.f x).1, e y = 0

private lemma prepare {s : Set M.X} (hc : IsCompact s) : Nonempty (SlitDeformation H s) := by
  obtain ⟨a, al, au, K, hk, hg, h⟩ := H.exists_compact_slit_neighborhood hc
  obtain ⟨p, one, high⟩ :=
    (Manifold.Collars.IncreasingDiffeo.translate 1).splice' Manifold.Collars.IncreasingDiffeo.refl
    (zero_lt_one.trans al) (by change 0 + 1 < _; rwa [zero_add])
  obtain ⟨e, hsmooth, mem, h0, h1⟩ := bump H.mid.Y.toOpenManifold hk.isClosed
    H.entry.inc.embedding.isOpen_range.isClosed_compl (disjoint_left.mpr fun _ hx nh => nh (hg hx))
  exact ⟨⟨a, p, (one _ le_rfl).trans (zero_add _), high _ au.le, fun x hx => high x hx.le,
    e, hsmooth, mem,
    fun _ hy => (h1.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds,
    fun x hx hd => h0.filter_mono (nhds_le_nhdsSet (h x hx hd))⟩⟩

namespace SlitDeformation
variable {H} {s : Set M.X} (k : SlitDeformation H s)

private def r (t : ℝ) (y : H.mid.Y.X) := Real.smoothTransition t * k.e y

private lemma r_mem (t y) : k.r t y ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg t) (k.mem y).1,
    (mul_le_of_le_one_left (k.mem y).1 (Real.smoothTransition.le_one t)).trans (k.mem y).2⟩

private def φ (t : ℝ) (y : H.mid.Y.X) :=
  Manifold.Collars.IncreasingDiffeo.refl.blend k.p _ (k.r_mem t y)

private lemma eqn (t y x) : k.φ t y x = (1-k.r t y) * x + k.r t y * k.p x := rfl

private lemma zero (t y) : k.φ t y 0 = k.r t y := by simp [k.eqn, k.one]

private lemma two' (t y) : k.φ t y 2 = 2 := by rw [k.eqn, k.two]; ring

private def rudder (t : ℝ) (y : H.mid.Y.X) (x : Band) : Band :=
  fromDepth d (show k.φ t y (sideDepth d x) ∈ Ioo 0 2 from
    ⟨((k.r_mem t y).1.trans_eq (k.zero t y).symm).trans_lt
      ((k.φ t y).strict (sideDepth_mem d x).1),
      ((k.φ t y).strict (sideDepth_mem d x).2).trans_eq (k.two' t y)⟩)

private lemma depth_eq (t y x) : sideDepth d (k.rudder t y x) = k.φ t y (sideDepth d x) :=
  sideDepth_fromDepth ..

private lemma smooth {n : ℕ} {P : OpenManifold n} {z : P.X}
    {t : P.X → ℝ} {y : P.X → H.mid.Y.X} {x : P.X → Band}
    (ht : SmoothAt P R t z) (hy : SmoothAt P H.mid.Y.toOpenManifold y z)
      (hx : SmoothAt P openBand x z) :
    SmoothAt P openBand (fun w => k.rudder (t w) (y w) (x w)) z := by
  have hr : SmoothAt P R (fun w => k.r (t w) (y w)) z :=
    SmoothAt.mul ((smoothAt_of_global (A := R) (B := R) Real.smoothTransition.contDiff.contMDiff _).comp ht)
      ((k.smoothAt _).comp hy)
  have hd := (sideDepth_here d _).smoothAt.comp hx
  have hp := (smoothAt_of_global (A := R) (B := R) k.p.smooth.contMDiff _).comp hd
  have hw : SmoothAt P R (sideDepth d ∘ (fun w => k.rudder (t w) (y w) (x w))) z := by
    simp only [Function.comp_def, k.depth_eq, k.eqn]
    exact (((smoothAt_const (B := R) (1 : ℝ)).sub hr).mul hd).add (hr.mul hp)
  exact Eventually.mono hw fun _ => SmoothStructure.contMDiffAt_cancel_left (sideDepth_here d _)
    (sideDepth_inj _)

private lemma pos (t y) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation (k.rudder t y) := by
  apply (sideDepth_pos d).of_comp_left (sideDepth_inj d)
  rw [show sideDepth d ∘ k.rudder t y = (k.φ t y) ∘ sideDepth d from funext (k.depth_eq t y)]
  apply (sideDepth_pos d).comp
  cases d
  · exact (k.φ t y).positive.neg
  · exact (k.φ t y).positive

private def deformSlab (t : ℝ) :
    Manifold.Collars.OrientedEmbedding (slab H.mid.Y) (slab H.mid.Y) where
  f p := (p.1, k.rudder t p.1 p.2)
  inj := by
    rintro ⟨y, x⟩ ⟨v, z⟩ e
    obtain rfl : y = v := congrArg Prod.fst e
    refine Prod.ext rfl (show x = z from sideDepth_inj d <| (k.φ t y).inj ?_)
    rw [← k.depth_eq, ← k.depth_eq]
    exact congrArg (sideDepth d ∘ Prod.snd) e
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand _)
      (Manifold.Orientation.withBand _) _
    rw [Manifold.Orientation.withBand_eq]
    apply Manifold.Orientation.positive_of
    rintro ⟨y, x⟩
    have sm : SmoothAt (H.mid.Y.toOpenManifold.prod openBand) openBand
        (fun q => k.rudder t q.1 q.2) (y, x) :=
      k.smooth (smoothAt_const (B := R) t) smoothAt_fst smoothAt_snd
    exact (Manifold.Orientation.positiveAt_over_iff (u := H.mid.Y.orientation) sm).mpr
      ((k.pos t y).pointwise x)

private lemma fixes (t : ℝ) (p : (slab H.mid.Y).X) (h : k.r t p.1 = 0 ∨ k.a < sideDepth d p.2) :
    (k.deformSlab t).f p = p := by
  refine Prod.ext rfl (show k.rudder _ _ _ = p.2 from sideDepth_inj d ?_)
  rw [k.depth_eq, k.eqn]
  rcases h with h|h
  · rw [h]; ring
  · rw [k.high _ h]; ring

private lemma one_lt_apply (t y) {x} (hx : 1 < x) : 1 < k.φ t y x := by
  apply lt_of_le_of_lt _ ((k.φ t y).strict hx)
  rw [k.eqn]
  have hp : 1 ≤ k.p 1 := k.one.symm.trans_le (k.p.mono zero_le_one)
  nlinarith [(k.r_mem t y).1]

private lemma retrim (k : SlitDeformation H s) :
    AdmitsCollarMotion H.into ((B.side d).f ⁻¹' s) := by
  refine ⟨k.deformSlab, funext fun p => k.fixes _ _ (.inl (by simp [r])), ?_, ?_, ?_, ?_⟩
  · exact SmoothAt.global (A := R.prod (slab H.mid.Y).toOpenManifold)
      (B := H.mid.Y.toOpenManifold.prod openBand) fun _ =>
      smoothAt_snd.fst.pair (k.smooth smoothAt_fst smoothAt_snd.fst smoothAt_snd.snd)
  · intro t p hp
    apply (H.slit _).mpr
    intro (hd : sideDepth d (k.rudder t p.1 p.2) ≤ 1)
    rw [k.depth_eq] at hd
    exact (H.slit p).mp hp (le_of_not_gt fun h => hd.not_gt (k.one_lt_apply _ _ h))
  · rintro _ ⟨p, rfl⟩
    apply (H.slit _).mpr
    intro (hd : sideDepth d (k.rudder 1 p.1 p.2) ≤ 1)
    rw [k.depth_eq] at hd
    change p.1 ∈ _
    by_contra h
    have hz : k.φ 1 p.1 0 = 1 := by simp [k.zero,r,k.highWater p.1 h]
    exact hd.not_gt (hz.symm.trans_lt ((k.φ 1 p.1).strict (sideDepth_mem _ _).1))
  · intro t x hx
    rcases le_or_gt (sideDepth d (H.into.f x).2) k.a with l|g
    · filter_upwards [continuous_fst.continuousAt.eventually (k.still x hx l)] with p hp
      exact k.fixes t p (.inl (by simp [r, show k.e p.1 = 0 from hp]))
    · have hc : ∀ᶠ p in 𝓝 (H.into.f x), k.a < sideDepth d p.2 :=
        (isOpen_lt continuous_const ((sideDepth_ct d).comp continuous_snd)).mem_nhds g
      exact hc.mono fun p hp => k.fixes t p (.inr hp)

end SlitDeformation

lemma admitsCollarMotion (w : Link M) :
    AdmitsCollarMotion H.into (Skein.TangleCategory.support (pullFrame _ (B.side d).f w.w)) := by
  rw [show Skein.TangleCategory.support (pullFrame _ (B.side d).f w.w) = (B.side d).f ⁻¹' Skein.TangleCategory.support w.w from
    Set.ext fun x => LocalDiffeoAt.supp_iff ((B.side d).preservesOrientation.regular x)]
  obtain ⟨k⟩ := H.prepare w.cp
  exact k.retrim

end SlitModel
end PageCuts

end

end OAI.Geometry.ExoticSphere
