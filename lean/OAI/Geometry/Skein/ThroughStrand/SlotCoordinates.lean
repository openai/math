import OAI.Geometry.ExoticSphere.CollarSlots.SlotAtlas
import OAI.Geometry.Skein.ThroughStrand.Expansion

/-!
Compact collar coordinates provide room to prepare and expand the ends of through strands.
-/

namespace OAI.Geometry.Skein.ThroughStrand

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open ExoticSphere.Incidence
open ExoticSphere.Decomposition ExoticSphere.CollarSlots ExoticSphere.AnnularWords EnhancedSewing

namespace Slot

def zoom : Bool → Manifold.Collars.IncreasingDiffeo
  | true => .affine (3/2) 0 (by norm_num)
  | false => .affine (5/4) (-(1/4)) (by norm_num)

def zone : Bool → Set ℝ
  | true => Ioo (-(3/2)) (3/2)
  | false => Ioo (-(3/2)) 1

lemma zoom_zone {b x} : zoom b x ∈ zone b ↔ x ∈ Band := by
  cases b
  · exact (zoom false).maps_Ioo (by norm_num [zoom, Manifold.Collars.IncreasingDiffeo.affine])
      (by norm_num [zoom, Manifold.Collars.IncreasingDiffeo.affine]) _
  · exact (zoom true).maps_Ioo (by norm_num [zoom, Manifold.Collars.IncreasingDiffeo.affine])
      (by norm_num [zoom, Manifold.Collars.IncreasingDiffeo.affine]) _

lemma one_false : zoom false 1 = 1 := by norm_num [zoom, Manifold.Collars.IncreasingDiffeo.affine]

lemma zone_full {b} : zone b ⊆ full := by
  cases b <;> exact Ioo_subset_Ioo (by norm_num [collarLength]) (by norm_num [collarLength])

lemma zone_band {b} : Band ⊆ zone b := by
  cases b <;> exact Ioo_subset_Ioo (by norm_num) (by norm_num)

def profile (b : Bool) (t : Band) : Band :=
  ⟨(zoom b).symm t, zoom_zone (b := b) |>.mp (by rw [Manifold.Collars.IncreasingDiffeo.right]; exact zone_band t.prop)⟩

lemma profile_pos (b) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation (profile b) :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (zoom b).symm.positive)

lemma profile_zoom (b t) : zoom b (profile b t) = t :=
  (zoom b).right _

def low : Band := ⟨-(9/10), by constructor <;> norm_num⟩

def high : Band := ⟨9/10, by constructor <;> norm_num⟩

lemma below (b t) : Slot.low < profile b t := by
  apply (zoom b).strict.lt_iff_lt.mp
  rw [profile_zoom]
  exact lt_trans (by cases b <;> norm_num [Slot.low, zoom, Manifold.Collars.IncreasingDiffeo.affine]) t.prop.1

lemma middle {x : Band} (h : zoom true x ∈ Icc (-(5/4)) (5/4)) : x ∈ Ioo Slot.low high := by
  constructor
  · exact (zoom true).strict.lt_iff_lt.mp
      (lt_of_lt_of_le (by norm_num [zoom, Slot.low, Manifold.Collars.IncreasingDiffeo.affine]) h.1)
  · exact (zoom true).strict.lt_iff_lt.mp
      (lt_of_le_of_lt h.2 (by norm_num [zoom, Slot.high, Manifold.Collars.IncreasingDiffeo.affine]))

variable {r : HeightSplitting} {p : SeamDecomposition r} {M : Models}
  {L : Manifold.Collars.CollaredPiece 2}

structure Coordinates (p : SeamDecomposition r) (mode : ExoticSphere.Incidence.Slot → Bool)
    (w : ExoticSphere.Incidence.Slot → ThroughStrand.Tube M L) where
  post : L.inside.X → PointLabel p
  chart (s : ExoticSphere.Incidence.Slot) : Angles × ℝ → L.inside.X
  coords (s z t) (h : t ∈ zone (mode s)) :
    post (chart s (z, t)) = .tube s z t
  pos (s z t) (h : t ∈ zone (mode s)) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation L.inside.orientation (chart s) (z, t)
  chart_eq (s z) (t : Band) : chart s (z, t) = (w s).f (z, t)
  escape (s) (e : mode s = false) (K : Set L.inside.X) (hc : IsCompact K) :
    ∃ a : ℝ, -1 < a ∧ a < 1 ∧ ∀ t ∈ Ioo a 1, ∀ z, chart s (z, t) ∉ K

lemma zoom_pos (M : Models) (b) :
    Manifold.Orientation.PreservesOrientation M.torus.cylinder.inside.orientation
      cylinderOrientation (Prod.map id (fun t : Band => zoom b t)) := by
  unfold cylinderOrientation
  rw [Manifold.Collars.cylinder_orientation, M.torus_dir, models.torus_dir]
  exact (Manifold.Orientation.PreservesOrientation.identity _).prod
    (Manifold.Orientation.positive_band_val.comp (zoom b).positive)

namespace Coordinates
variable {w : ExoticSphere.Incidence.Slot → ThroughStrand.Tube M L}
  {mode : ExoticSphere.Incidence.Slot → Bool}
variable (W : Coordinates p mode w)

def tube (s : ExoticSphere.Incidence.Slot) : ThroughStrand.Tube M L where
  f := W.chart s ∘ Prod.map id (fun t => zoom (mode s) t.val)
  preservesOrientation := Manifold.Orientation.positive_of fun (z, t) =>
    ((zoom_pos M (mode s)).pointwise _).comp (W.pos s z _ (zoom_zone.mpr t.prop))
  inj := by
    rintro ⟨z, t⟩ ⟨y, u⟩ h
    have e := (W.coords s z _ (zoom_zone.mpr t.prop)).symm.trans
      ((congrArg W.post h).trans (W.coords s y _ (zoom_zone.mpr u.prop)))
    injection e with _ hz ht
    exact Prod.ext hz (Subtype.ext ((zoom _).inj ht))

lemma disjoint_ranges :
    Pairwise (fun i j => Disjoint (range (W.tube i).f) (range (W.tube j).f)) := by
  intro i j n; apply disjoint_left.mpr
  rintro _ ⟨⟨z, t⟩, rfl⟩ ⟨⟨y, u⟩, h⟩
  have e := (W.coords i z _ (zoom_zone.mpr t.prop)).symm.trans
    ((congrArg W.post h.symm).trans (W.coords j y _ (zoom_zone.mpr u.prop)))
  injection e with hi _ _
  exact n hi

lemma fit (s) :
    (W.tube s).f ∘ reparamHeight (profile (mode s)) = (w s).f := by
  funext ⟨z, t⟩
  change W.chart s (z, zoom (mode s) (profile (mode s) t)) = _
  rw [profile_zoom, W.chart_eq]

lemma escapesCompact (s) (e : mode s = false) : EscapesCompact (W.tube s) := by
  intro K k
  obtain ⟨a, h₁, h₂, f⟩ := W.escape s e K k
  let x : Band := ⟨a, h₁, h₂⟩
  refine ⟨profile (mode s) x, fun t ht => f _ ⟨?_, ?_⟩⟩
  · exact (profile_zoom _ x).symm.trans_lt ((zoom _).strict ht)
  · exact ((zoom _).strict t.prop.2).trans_eq (by rw [e, one_false])

def disjointExpansions : DisjointExpansions w where
  enlarged := W.tube
  disjoint_ranges := W.disjoint_ranges
  expansion s :=
    if e : mode s = false then
      escapingExpansion _ (profile_pos _).regular (W.fit s) Slot.low (below _) (W.escapesCompact s e)
    else
      interiorExpansion _ (profile_pos _).regular (W.fit s) Slot.low Slot.high
        (show Slot.low.val < Slot.high.val from by norm_num [Slot.low, Slot.high]) (fun t => by
          have : mode s = true := Bool.eq_true_of_not_eq_false e
          rw [this]; apply middle; rw [profile_zoom]
          exact ⟨le_trans (by norm_num) t.prop.1.le,le_trans t.prop.2.le (by norm_num)⟩)

end Coordinates
end Slot

end

end OAI.Geometry.Skein.ThroughStrand
