import OAI.Geometry.ExoticSphere.PageCuts.SlitWindows

/-!
A system of ribbon placements pulls the separating seam back to a cut of the source.
-/

/-! ## The induced cut at source -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open LittleDisks Manifold.Collars.InteriorCuts

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι} {T : C.SeamWidth}

lemma band_small (y : Band) : |y.val| ≤ 1 := (abs_lt.mpr y.2).le

def BeltSystem.jetty (C : BeltSystem n ι) [Finite ι] := PortSurface.many C.Track

def BeltSystem.occupiedPort (C : BeltSystem n ι) (x : C.Track) : OccupiedPort n :=
  ⟨portIndex n (C.pos x),_,C.window_sub x (C.reach_mem x (show |(0:ℝ)| ≤ 1 by norm_num))⟩

def BeltSystem.hold (C : BeltSystem n ι) [Finite ι] (x : C.Track) (y z : Band) :=
  (C.jetty.slot x).f (y, z)

namespace SeamCoordinates
variable (g : SeamCoordinates T)

private lemma portParametrization_exists (x : C.Track) :
    ∃ p : LittleDisk ℝ, ∀ y : Band, Manifold.Collars.SquareCoordinates.line
      (g.portChart (C.occupiedPort x)) (Manifold.Collars.SquareCoordinates.line p y) =
      g.bandCoordinate (C.reach x y.val) := by
  let b := g.portChart (C.occupiedPort x)
  let m : Homothety ℝ :=
    ⟨g.scale * C.pos x, g.scale * (C x.1).width, mul_pos g.pos (C x.1).width_pos⟩
  let q := b.toHomothety⁻¹ * m
  have mm (t) (h : |t| ≤ 1) : m.f t = g.side (C.reach x t) := by
    rw [g.side_at x (C.reach_mem x h)]
    change _ + g.scale * (C x.1).width * t = g.scale * (C.pos x + _)
    rw [mul_add, mul_assoc]
  have bound : ‖q.c‖ + q.r ≤ 1 := by
    obtain ⟨t, ht, e⟩ := q.max_norm_f
    have hit : m.f t ∈ b.openBall := by
      rw [mm t ht.le, g.portChart_core]
      exact ⟨_, C.window_sub x (C.reach_mem x ht.le), rfl⟩
    rw [← e, Homothety.mul_f]
    exact le_of_lt hit
  refine ⟨⟨q, bound⟩, fun y => Subtype.ext ?_⟩
  change b.f (q.f y.val) = g.side _
  rw [Homothety.mul_f, b.f_inv, mm _ (band_small y)]

def portParametrization (x : C.Track) := (g.portParametrization_exists x).choose

lemma face (x : C.Track) (y : Band) :
    Manifold.Collars.SquareCoordinates.line (g.portChart (C.occupiedPort x))
      (Manifold.Collars.SquareCoordinates.line (g.portParametrization x) y) =
      g.bandCoordinate (C.reach x y.val) :=
  (g.portParametrization_exists x).choose_spec y

variable [Finite ι]

def embedPorts : PortEmbedding C.jetty (portUnion n) :=
  portEmbedding _ _ C.occupiedPort g.portParametrization fun x v e y z h => by
    have u : g.bandCoordinate (C.reach x y.val) = g.bandCoordinate (C.reach v z.val) := by
      rw [← g.face, ← g.face, e, h]
    exact (C.reach_unique (band_small y) (band_small z)
      (g.side.inj (congrArg Subtype.val u))).1

lemma transit_apply (x y z) :
    g.slitPortEmbedding.inc.f (g.embedPorts.inc.f (C.hold x y z)) =
      (g.bandCoordinate (C.reach x y.val), z) := by
  rw [BeltSystem.hold, g.embedPorts.eqn, g.slitPortEmbedding.eqn]
  exact Prod.ext (g.face x y) rfl

end SeamCoordinates

/-- Physical angle θ (inverted at `annulusInterior`). -/
def spin (θ : Circle) (r z : Band) : annulusInterior.X := ((θ⁻¹, z), r)

namespace BeltArrangement
variable (b : BeltArrangement C)

def stop (i : ι) (θ : Circle) (r z : Band) := (b.slots.e i).f (PageCuts.spin θ r z)

lemma stops (p : b.source.X) : ∃ i θ r z, p = b.stop i θ r z := by
  obtain ⟨i, ⟨⟨θ, z⟩, r⟩, rfl⟩ := b.cover p
  exact ⟨i, θ⁻¹, r, z, by rw [stop, PageCuts.spin, inv_inv]⟩

lemma along_stop (i θ r z) :
    b.embed.f (b.stop i θ r z) = ((b.time.beltMotion b.layer).e i).f (PageCuts.spin θ r z) :=
  congrArg (fun j => j.f (PageCuts.spin θ r z)) (b.along i)

lemma fst (i θ r z) :
    (b.embed.f (b.stop i θ r z)).1.val = (C i).belt (θ, r.val) := by
  rw [b.along_stop, BeltSystem.SeamWidth.beltMotion_proj, PageCuts.spin, inv_inv]

lemma snd (i θ r z) :
    (b.embed.f (b.stop i θ r z)).2 =
      b.time.rescaleBand b.layer i (b.embed.f (b.stop i θ r z)).1.val.im 1 z := by
  rw [b.along_stop]; rfl

/-- Parametrization of the seam. -/
def seamPath (x : C.Track) (y z : Band) (t : ℝ) :=
  b.stop x.1 (b.time.angle x t) (signBand (C.sign x) y) z

variable (g : SeamCoordinates b.time)

lemma chart_apply (x : C.Track) (y z : Band) {t} (h : |t| ≤ 1) :
    g.pageChart.f (b.embed.f (b.seamPath x y z t)) = ((g.bandCoordinate (C.reach x y.val), z),
        t) := by
  let p := b.embed.f (b.seamPath x y z t)
  have eq : p.1.val = ⟨C.reach x y.val, -b.time.width * t⟩ := by
    unfold p seamPath
    rw [b.fst, b.time.formula x h (band_small _), signBand, orientHeight_orientHeight]
  have e : g.transverseCoord p.1 = t := g.collar_coord h (by
    rw [eq, g.length_at x (C.reach_mem x (band_small y))])
  have bot : p.2 = z :=
    (b.snd ..).trans (b.time.rescaleBand_near _ _ (g.collar_tick (e.symm ▸ h)) z)
  exact Prod.ext (Prod.ext
    (show g.bandCoordinate p.1.val.re = _ by rw [eq]) bot) e

variable [Finite ι]

lemma embed_seamPath (x y z) (t : Band) :
    b.embed.f (b.seamPath x y z t.val) = g.cuttingBand.band.f (g.embedPorts.inc.f (C.hold x y z),
        t) := by
  apply g.pageChart.inj
  rw [b.chart_apply g x y z (band_small t), g.pageChart_band, g.transit_apply]

lemma inducedCutData : InducedCutData g.cuttingBand g.embedPorts b.embed where
  fits k t := by
    obtain ⟨x, ⟨y, z⟩, rfl⟩ := C.jetty.cover k
    exact ⟨_, b.embed_seamPath g x y z t⟩
  covers p h := by
    obtain ⟨i, θ, r, z, rfl⟩ := b.stops p
    have s := g.collar_tick h.le
    rw [b.fst] at s
    obtain ⟨a, t, ht, rfl⟩ := b.time.sweep (band_small r) s
    let x : C.Track := ⟨i, a⟩
    let y := signBand (C.sign x) r
    have e : b.stop i (b.time.angle ⟨i, a⟩ t) r z = b.seamPath x y z t := by
      unfold seamPath y; rw [signBand_signBand (C.sign x) r]
    rw [e] at h ⊢
    have hit : g.cuttingBand.height (b.embed.f (b.seamPath x y z t)) = t :=
      congrArg (fun p => p.2) (b.chart_apply g x y z ht)
    rw [hit] at h
    exact ⟨_, _, (b.embed_seamPath g x y z ⟨t, abs_lt.mp h⟩).symm⟩

def cuttingBand : CuttingBand C.jetty b.source := (b.inducedCutData g).cuttingBand

lemma respectsBand : RespectsBand (b.cuttingBand g) g.cuttingBand g.embedPorts b.embed :=
  (b.inducedCutData g).respectsBand

lemma band_hold (x y z t) :
    (b.cuttingBand g).band.f (C.hold x y z, t) = b.seamPath x y z t.val := by
  apply b.embed.inj; rw [(b.respectsBand g).band, b.embed_seamPath g]

lemma stop_side (d i θ r z) :
    b.stop i θ r z ∈ range ((b.cuttingBand g).side d).f ↔ θ ∈ (C i).mat d := by
  rw [CuttingBand.side_range]
  change (0 < orientHeight d (g.transverseCoord (b.embed.f (b.stop i θ r z)).1)) ↔ _
  rw [← g.halfSpace_transverseCoord, b.fst, (C i).mem_halfSpace _ _ (band_small r)]

end BeltArrangement

end PageCuts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open LittleDisks Manifold.Collars.InteriorCuts
open Skein.SeamAction (signed)

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι}

abbrev extendedBand : OpenManifold 1 :=
  R.restrict ⟨extendedInterval, show IsOpen (Ioo (-2 : ℝ) 2) from isOpen_Ioo⟩

abbrev arcStrip : OpenManifold 2 := extendedBand.prod openBand

abbrev arcSlab : OpenManifold 3 := arcStrip.prod openBand

lemma extendedBand_here (s) : Skein.FramedFamily.LocalDiffeoAt extendedBand R Subtype.val s :=
  localDiffeoAt_val _ _

lemma extendedBand_connected : PreconnectedSpace extendedBand.X :=
  isPreconnected_iff_preconnectedSpace.mp (show IsPreconnected
      (Ioo (-2 : ℝ) 2) from isPreconnected_Ioo)

lemma arcSlab_connected : PreconnectedSpace arcSlab.X := by
  have := extendedBand_connected
  exact inferInstanceAs (PreconnectedSpace ((extendedBand.X × Band) × Band))

def edge (σ : Bool) (t : OpenUnit) : extendedBand.X :=
  ⟨orientHeight σ (2-t.val), by
    apply abs_lt.mp
    rw [orientHeight_abs, abs_lt]
    constructor <;> linarith [t.2.1, t.2.2]⟩

def halfDiskInterval (σ : Bool) : LittleDisk ℝ where
  c := orientHeight σ (1/2)
  r := 1/2
  pos := by norm_num
  bound := by rw [Real.norm_eq_abs,orientHeight_abs]; norm_num

lemma half_core (σ) (y : Band) :
    y.val ∈ (halfDiskInterval σ).openBall ↔ 0 < orientHeight σ y.val := by
  rw [Homothety.mem_openBall, Real.norm_eq_abs, abs_lt]
  change (- (1/2) < y.val - orientHeight σ (1/2) ∧ _ < (1/2)) ↔ _

  cases σ <;> simp only [halfDiskInterval, orientHeight] <;> have := y.2.1 <;> have := y.2.2 <;> grind

lemma half_unique {σ τ y z}
    (e : Manifold.Collars.SquareCoordinates.line (halfDiskInterval σ) y =
        Manifold.Collars.SquareCoordinates.line (halfDiskInterval τ) z) : σ = τ := by
  have a := (half_core σ _).mp (Manifold.Collars.SquareCoordinates.line_core _ y)
  have b := (half_core τ _).mp (Manifold.Collars.SquareCoordinates.line_core _ z)
  rw [e] at a
  cases σ <;> cases τ <;> simp [orientHeight] at a b <;> grind

namespace BeltSystem
variable (C)

def endpoint (d : Bool) (c : C.Cell) (σ : Bool) : C.Track :=
  ⟨c.1, (C c.1).endpoint d c.2 σ⟩

lemma endpoint_sign (d c σ) : C.sign (C.endpoint d c σ) = σ :=
  (C _).endpoint_sign ..

lemma incidentArc_endpoint (d c σ) : C.incidentArc d (C.endpoint d c σ) = c :=
  congrArg (Sigma.mk c.1) ((C c.1).incidentArc_endpoint ..)

lemma incidentArc_onto (d) : Surjective (C.incidentArc d) :=
  fun c => ⟨_, C.incidentArc_endpoint d c true⟩

variable [Finite ι]

def cellPortSurface := PortSurface.many C.Cell

def inlet (d : Bool) : PortEmbedding C.jetty C.cellPortSurface :=
  portEmbedding _ _ (C.incidentArc d) (fun x => halfDiskInterval (C.sign x))
    fun _ _ e _ _ h => C.incidentArc_ext e (half_unique h)

lemma inlet_mem (d) (c : C.Cell) (p : Manifold.Collars.openSquare.X) :
    (C.cellPortSurface.slot c).f p ∈ range (C.inlet d).inc.f ↔ p.1.val ≠ 0 := by
  rw [PortEmbedding.mem]
  change (∃ x, C.incidentArc d x = c ∧ p.1.val ∈ (halfDiskInterval (C.sign x)).openBall) ↔ _

  simp only [half_core]
  constructor
  · rintro ⟨x, -, h⟩ e; rw [e, orientHeight_zero] at h; exact h.false
  · intro h
    obtain ⟨σ, m⟩ : ∃ σ, 0 < orientHeight σ p.1.val :=
      (lt_or_gt_of_ne h).elim (fun k => ⟨false, neg_pos.mpr k⟩) (fun k => ⟨true, k⟩)
    exact ⟨_, C.incidentArc_endpoint d c σ, by rw [C.endpoint_sign]; exact m⟩

end BeltSystem

namespace SlitCoordinates

private def bandCoordinates (k : arcStrip.X) := (k.1.val, k.2.val)

private lemma coords_mem_strip (k) : bandCoordinates k ∈ strip :=
  ⟨k.1.2, k.2.2⟩

def slitCoordinates (d : Bool) (k : arcStrip.X) : Band × Band :=
  let m := bij.mapsTo (coords_mem_strip k)
  (fromDepth d m.1, ⟨_, m.2.1⟩)

private lemma relation (d) :
    Prod.map (sideDepth d) Subtype.val ∘ slitCoordinates d = turn ∘ bandCoordinates :=
  funext fun _ => Prod.ext (sideDepth_fromDepth ..) rfl

private lemma rel (d k) :
    Prod.map (sideDepth d) Subtype.val (slitCoordinates d k) = turn (bandCoordinates k) :=
  congrFun (relation d) k

lemma slitCoordinates_here (d k) :
    Skein.FramedFamily.LocalDiffeoAt arcStrip (openBand.prod openBand) (slitCoordinates d) k := by
  have bv : ∀ y, Skein.FramedFamily.LocalDiffeoAt openBand R Subtype.val y :=
    Manifold.Orientation.positive_band_val.regular
  have l := (sideDepth_here d (slitCoordinates d k).1).prod (bv (slitCoordinates d k).2)
  apply SmoothStructure.cancel_left (f := slitCoordinates d) (x := k) l
    ((sideDepth_inj d).prodMap Subtype.val_injective)
  rw [relation]
  exact (localDiffeomorph (coords_mem_strip k)).comp ((extendedBand_here _).prod (bv _))

lemma slitCoordinates_inj (d) : Injective (slitCoordinates d) := by
  intro u v e
  have wet : bandCoordinates u = bandCoordinates v :=
    bij.injOn (coords_mem_strip u) (coords_mem_strip v) (by
    change (turn ∘ bandCoordinates) u = (turn ∘ bandCoordinates) v

    rw [← relation d, comp_apply, e]; rfl)
  have a : u.1.val = v.1.val := congrArg Prod.fst wet
  have b : u.2.val = v.2.val := congrArg Prod.snd wet
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

lemma slitCoordinates_mem (d) (x y : Band) :
    (x, y) ∈ range (slitCoordinates d) ↔ (sideDepth d x ≤ 1 → y.val ≠ 0) := by
  constructor
  · rintro ⟨k, h⟩
    have m : (sideDepth d x, y.val) ∈ slit := by
      change Prod.map (sideDepth d) Subtype.val (x, y) ∈ slit
      rw [← h, rel]
      exact bij.mapsTo (coords_mem_strip k)
    exact fun l => m.2.2.resolve_left l.not_gt
  · intro h
    have m : (sideDepth d x, y.val) ∈ slit :=
      ⟨sideDepth_mem .., y.2, or_iff_not_imp_left.mpr fun l => h (not_lt.mp l)⟩
    obtain ⟨⟨s, r⟩, hs, e⟩ := bij.surjOn m
    refine ⟨(⟨s, hs.1⟩, ⟨r, hs.2⟩), ((sideDepth_inj d).prodMap Subtype.val_injective) ?_⟩
    rw [rel]; exact e

lemma slitCoordinates_edge (d σ t y) :
    slitCoordinates d (edge σ t, signBand σ y) = (seamX d t, Manifold.Collars.SquareCoordinates.line
        (halfDiskInterval σ) y) := by
  apply ((sideDepth_inj d).prodMap Subtype.val_injective)
  rw [rel]

  change turn (orientHeight σ (2-t.val), (signBand σ y).val) =
    (sideDepth d (seamX d t), orientHeight σ (1/2) + 1/2*y.val)
  rw [sideDepth_seam, SlitCoordinates.cuff ⟨t.2.1, t.2.2.le⟩ (signBand σ y).property]
  congr 1
  cases σ <;> simp [orientHeight, signBand, rad] <;> ring

def extendCoordinates (d : Bool) (p : arcSlab.X) :
    (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).X :=
  (((slitCoordinates d p.1).2, p.2), (slitCoordinates d p.1).1)

lemma extendCoordinates_here (d p) :
    Skein.FramedFamily.LocalDiffeoAt arcSlab (Manifold.Collars.InteriorCuts.slab
        Manifold.Collars.openSquare).toOpenManifold (extendCoordinates d) p := by
  have q := (slitCoordinates_here d p.1).prod (localDiffeoAt_id (A := openBand) (x := p.2))
  exact (here_swap _).comp (LocalDiffeoAt.comp (Manifold.Orientation.positive_assoc
        Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation |>.regular _) q)

lemma extendCoordinates_inj (d) : Injective (extendCoordinates d) :=
  fun _ _ e => Prod.ext
    (slitCoordinates_inj d (congrArg (fun p => (p.2, p.1.1)) e)) (congrArg (fun p => p.1.2) e)

lemma extendCoordinates_mem (d p) :
    p ∈ range (extendCoordinates d) ↔ (sideDepth d p.2 ≤ 1 → p.1.1.val ≠ 0) := by
  rw [← slitCoordinates_mem]
  exact ⟨by rintro ⟨q,rfl⟩; exact ⟨_,rfl⟩, by
    rintro ⟨k, e⟩
    exact ⟨(k,p.1.2), by rw [extendCoordinates,e]; rfl⟩⟩

end SlitCoordinates

namespace BeltSystem.SeamWidth
variable (T : C.SeamWidth) (d : Bool)

def path (c : C.Cell) (s : extendedBand.X) := (T.beltParametrization c.1 d).path c.2 s.val

lemma path_incidentArc_edge (x : C.Track) (t : OpenUnit) :
    T.path d (C.incidentArc d x) (edge (C.sign x) t) = T.angle x (signed d t).val := by
  rw [signed_val]
  exact (T.beltParametrization x.1 d).tip x.2 ⟨t.2.1, t.2.2.le⟩

def rotatedArcSlab (c : C.Cell) (p : arcSlab.X) : annulusInterior.X :=
  PageCuts.spin (T.path d c p.1.1) p.1.2 p.2

open Manifold.Surface (smoothCircle)

private lemma vane (p) :
    Skein.FramedFamily.LocalDiffeoAt ((smoothCircle.prod openBand).prod openBand) smoothAnnulus
    (fun q => PageCuts.spin q.1.1 q.1.2 q.2) p := by
  let j := Equiv.prodAssoc Circle Band Band
  have a :=
    Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation
  exact LocalDiffeoAt.comp ((a.inverse j.left_inv j.surjective).regular _)
    ((LocalDiffeoAt.prod (Manifold.Orientation.negative_reflect_circ.regular p.1.1) (here_swap (p.1.2, p.2))).comp (a.regular p))

lemma localDiffeoAt_rotatedArcSlab (c : C.Cell) (p) :
    Skein.FramedFamily.LocalDiffeoAt arcSlab smoothAnnulus (T.rotatedArcSlab d c) p :=
  (vane _).comp <| ((((T.beltParametrization _ d).localDiffeomorph c.2 _ p.1.1.property).comp
    (extendedBand_here p.1.1)).prod (localDiffeoAt_id (A := openBand) (x := p.1.2))).prod (localDiffeoAt_id (A := openBand) (x := p.2))

end BeltSystem.SeamWidth

namespace BeltArrangement
variable [Finite ι] (b : BeltArrangement C) (g : SeamCoordinates b.time) (d : Bool)

private lemma arcChart_exists (c : C.Cell) (p) : ∃ x, ((b.cuttingBand g).side d).f x =
    (b.slots.e c.1).f (b.time.rotatedArcSlab d c p) :=
  (b.stop_side g d c.1 (b.time.path d c p.1.1) p.1.2 p.2).mpr
    ((b.time.beltParametrization _ d).halfSpace c.2 p.1.1.property)

def arcChart (c : C.Cell) (p : arcSlab.X) : ((b.cuttingBand g).U d).X :=
  (b.arcChart_exists g d c p).choose

lemma arcChart_slot (c p) :
    ((b.cuttingBand g).side d).f (b.arcChart g d c p) = (b.slots.e c.1).f
      (b.time.rotatedArcSlab d c p) :=
  (b.arcChart_exists g d c p).choose_spec

lemma arcChart_eq (c p) :
    ((b.cuttingBand g).side d).f (b.arcChart g d c p) = b.stop c.1 (b.time.path d c p.1.1) p.1.2
      p.2 :=
  b.arcChart_slot ..

lemma arcChart_here (c p) :
    Skein.FramedFamily.LocalDiffeoAt arcSlab ((b.cuttingBand g).U d).toOpenManifold
      (b.arcChart g d c) p := by
  apply SmoothStructure.cancel_left (((b.cuttingBand g).side d).preservesOrientation.regular _)
    ((b.cuttingBand g).side d).inj
  rw [show ((b.cuttingBand g).side d).f ∘ (b.arcChart g d c) =
    (b.slots.e c.1).f ∘ b.time.rotatedArcSlab d c from funext (b.arcChart_slot g d c)]
  exact LocalDiffeoAt.comp ((b.slots.e _).preservesOrientation.regular _)
    (b.time.localDiffeoAt_rotatedArcSlab d c p)

lemma arcChart_ct (c) : Continuous (b.arcChart g d c) :=
  continuous_iff_continuousAt.mpr fun p => (b.arcChart_here g d c p).continuous

lemma arcChart_cover (x) : ∃ c p, b.arcChart g d c p = x := by
  obtain ⟨i, θ, r, z, e⟩ := b.stops (((b.cuttingBand g).side d).f x)
  have m := (b.stop_side g d i θ r z).mp ⟨x, e⟩
  obtain ⟨c, t, ht, rfl⟩ := (b.time.beltParametrization i d).reach θ m
  refine ⟨⟨i, c⟩, ((⟨t, ht⟩, r), z), ((b.cuttingBand g).side d).inj ?_⟩
  rw [b.arcChart_eq]
  exact e.symm

lemma arcChart_sep {c c' p p'} (e : b.arcChart g d c p = b.arcChart g d c' p') :
    c = c' ∧ p = p' := by
  have u := congrArg ((b.cuttingBand g).side d).f e
  rw [b.arcChart_slot, b.arcChart_slot] at u
  rcases c with ⟨i, c⟩
  rcases c' with ⟨j, c'⟩
  obtain rfl : i = j := Skein.DiskDensity.mux_tag _ u
  have eq := (b.slots.e i).inj u
  obtain ⟨rfl, h⟩ := (b.time.beltParametrization i d).sep (c := c) (c' := c')
    p.1.1.property p'.1.1.property
    (inv_injective (congrArg (fun x => x.1.1) eq))
  exact ⟨rfl, Prod.ext (Prod.ext (Subtype.ext h) (congrArg (fun x : annulusInterior.X => x.2) eq))
    (congrArg (fun x => x.1.2) eq)⟩

lemma collar_arcChart (x : C.Track) (y z : Band) (t : OpenUnit) :
    ((b.cuttingBand g).collar d).innerCollar (C.hold x y z, t) =
      b.arcChart g d (C.incidentArc d x) ((edge (C.sign x) t, signBand (C.sign x) y), z) := by
  apply ((b.cuttingBand g).side d).inj
  rw [CuttingBand.meet, b.band_hold, b.arcChart_eq, b.time.path_incidentArc_edge]
  rfl

private lemma passage (x) :
    ∃ s, IsPreconnected s ∧ x ∈ s ∧ ∃ y t, ((b.cuttingBand g).collar d).innerCollar (y, t) ∈ s := by
  obtain ⟨c, p, rfl⟩ := b.arcChart_cover g d x
  obtain ⟨w, rfl⟩ := C.incidentArc_onto d c
  have := arcSlab_connected
  refine ⟨_, isPreconnected_range (b.arcChart_ct g d _), mem_range_self p, C.hold w 0 0,
    ⟨1/2,by constructor <;> norm_num⟩,?_⟩
  rw [b.collar_arcChart]
  exact mem_range_self _

private lemma map_can (x) : ∃ q, ∀ c p, b.arcChart g d c p = x →
    q = (C.cellPortSurface.slot c).onCylinder.f (SlitCoordinates.extendCoordinates d p) := by
  obtain ⟨c, p, rfl⟩ := b.arcChart_cover g d x
  refine ⟨(C.cellPortSurface.slot c).onCylinder.f (SlitCoordinates.extendCoordinates d p),
      fun c' p' e => ?_⟩
  obtain ⟨rfl, rfl⟩ := b.arcChart_sep g d e
  rfl

private def send (x : ((b.cuttingBand g).U d).X) :
    (Manifold.Collars.InteriorCuts.slab C.cellPortSurface.Y).X :=
  (b.map_can g d x).choose

private lemma sent (c p) : b.send g d (b.arcChart g d c p) =
    (C.cellPortSurface.slot c).onCylinder.f (SlitCoordinates.extendCoordinates d p) :=
  (b.map_can ..).choose_spec c p rfl

private lemma send_cuff (y t) :
    b.send g d (((b.cuttingBand g).collar d).innerCollar (y, t)) =
      ((C.inlet d).inc.f y, seamX d t) := by
  obtain ⟨x, ⟨u, z⟩, rfl⟩ := C.jetty.cover y
  change b.send g d (((b.cuttingBand g).collar d).innerCollar (C.hold x u z, t)) = _
  rw [b.collar_arcChart, b.sent, SlitCoordinates.extendCoordinates,
      SlitCoordinates.slitCoordinates_edge, (C.inlet d).eqn]
  rfl

private lemma send_slit (q) :
    q ∈ range (b.send g d) ↔ (sideDepth d q.2 ≤ 1 → q.1 ∈ range (C.inlet d).inc.f) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, p, rfl⟩ := b.arcChart_cover g d x
    rw [b.sent]
    intro h
    exact (C.inlet_mem d c _).mpr
      ((SlitCoordinates.extendCoordinates_mem d _).mp (mem_range_self p) h)
  · rcases q with ⟨y, u⟩
    obtain ⟨c, p, rfl⟩ := C.cellPortSurface.cover y
    intro h
    obtain ⟨r, e⟩ := (SlitCoordinates.extendCoordinates_mem d (p, u)).mpr fun l =>
      (C.inlet_mem d c _).mp (h l)
    exact ⟨b.arcChart g d c r, by rw [b.sent, e]; rfl⟩

private lemma send_inj : Injective (b.send g d) := by
  intro x y e
  obtain ⟨c, p, rfl⟩ := b.arcChart_cover g d x
  obtain ⟨c', p', rfl⟩ := b.arcChart_cover g d y
  rw [b.sent, b.sent] at e
  obtain rfl : c = c' := (C.cellPortSurface.unique
    (x := (SlitCoordinates.extendCoordinates d p).1) (y := (SlitCoordinates.extendCoordinates d p').1) (congrArg Prod.fst e)).1
  rw [SlitCoordinates.extendCoordinates_inj d ((C.cellPortSurface.slot c).onCylinder.inj e)]

private lemma two_step {n m k : ℕ} {A : OpenManifold n} {P : OpenManifold m} {Q : OpenManifold k}
    {f : A.X → P.X} {h : P.X → Q.X} {x : A.X}
    (p : Skein.FramedFamily.LocalDiffeoAt A P f x) (q : Skein.FramedFamily.LocalDiffeoAt A Q
        (h ∘ f) x) : Skein.FramedFamily.LocalDiffeoAt P Q h (f x) := by
  have r : Skein.FramedFamily.LocalDiffeoAt A Q (h ∘ f) (p.inv (f x)) := by rwa [p.at_inv]
  exact (r.comp p.localDiffeoAt_inv).congr (p.right.fun_comp h)

private lemma send_here (x) :
    Skein.FramedFamily.LocalDiffeoAt ((b.cuttingBand g).U d).toOpenManifold
      (Manifold.Collars.InteriorCuts.slab C.cellPortSurface.Y).toOpenManifold (b.send g d) x := by
  obtain ⟨c, p, rfl⟩ := b.arcChart_cover g d x
  apply two_step (b.arcChart_here g d c p)
  rw [show b.send g d ∘ b.arcChart g d c =
    (C.cellPortSurface.slot c).onCylinder.f ∘ SlitCoordinates.extendCoordinates d from funext (b.sent g d c)]
  exact LocalDiffeoAt.comp ((C.cellPortSurface.slot c).onCylinder.preservesOrientation.regular _)
    (SlitCoordinates.extendCoordinates_here d p)

def moat : SlitModel (b.cuttingBand g) d where
  mid := C.cellPortSurface
  entry := C.inlet d
  into := {
    f := b.send g d
    preservesOrientation := SlitModel.positive (C.inlet d) (b.send_cuff g d)
      (b.send_here g d) (b.passage g d)
    inj := b.send_inj g d }
  cuff := b.send_cuff g d
  slit := b.send_slit g d

lemma moored (c p) :
    (b.moat g d).into.f (b.arcChart g d c p) =
      (C.cellPortSurface.slot c).onCylinder.f (SlitCoordinates.extendCoordinates d p) :=
  b.sent ..

end BeltArrangement
end PageCuts

end

end OAI.Geometry.ExoticSphere
