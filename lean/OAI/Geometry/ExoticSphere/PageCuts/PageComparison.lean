import OAI.Geometry.ExoticSphere.PageCuts.ExcursionMatchings

/-!
Restrictions of the global strands to source rectangles identify the endpoint rows needed for the
page comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open Manifold.Collars.InteriorCuts Skein.TangleCategory
open Skein (Euclidean)
open Manifold.SupportedIsotopy (axes)

section
variable {i j k : ℕ} {A : OpenManifold i} {D : OpenManifold j} {E : OpenManifold k}
    {f : A.X → (D.prod E).X} {x : A.X}

private lemma fst_tan (h : SmoothAt A (D.prod E) f x) (v) :
    (derivAt A (D.prod E) f x v).1 = derivAt A D (Prod.fst ∘ f) x v := by
  rw [smoothAt_fst.d_comp h, d_fst]; rfl

private lemma snd_tan (h : SmoothAt A (D.prod E) f x) (v) :
    (derivAt A (D.prod E) f x v).2 = derivAt A E (Prod.snd ∘ f) x v := by
  rw [smoothAt_snd.d_comp h, d_snd]; rfl

private lemma affine {l : Band → Band} {c m : ℝ} {x}
    (hl : SmoothAt openBand openBand l x) (e : ∀ y, (l y).val = c + m*y.val) (v : ℝ) :
    derivAt openBand openBand l x v = m*v := by
  have dy : SmoothAt openBand R Subtype.val (l x) :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)

  have db : derivAt openBand R Subtype.val (l x) = .id ℝ ℝ :=
    Manifold.Cutting.Orientation.mfderiv_band _
  have r := dy.d_comp hl
  have eq : Subtype.val ∘ l = (fun y => c + y.val • m) :=
    funext fun y => (e y).trans (by rw [smul_eq_mul, mul_comm])
  erw [db, eq] at r
  exact (DFunLike.congr_fun r.symm v).trans ((d_ray _ c m x v).trans (mul_comm v m))

private lemma smooth_signBand (σ y) : SmoothAt openBand openBand (signBand σ) y := by
  apply smooth_band.mpr
  have s : SmoothAt openBand R Subtype.val y :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)
  cases σ; exact s.neg; exact s

private lemma d_signBand (σ y) (v : ℝ) :
    derivAt openBand openBand (signBand σ) y v = orientHeight σ v := by
  have e (t) : (signBand σ t).val = 0 + orientHeight σ 1 * t.val := by
    cases σ <;> simp [orientHeight, signBand]
  rw [PageCuts.affine (smooth_signBand σ y) e]
  cases σ <;> simp [orientHeight]

lemma d_lay (a : LittleDisks.LittleDisk ℝ) (p) (v : ℝ × ℝ) :
    derivAt Manifold.Collars.openSquare.toOpenManifold Manifold.Collars.openSquare.toOpenManifold
      (Manifold.Collars.SquareCoordinates.scaleFirst a).f p v = (a.r*v.1, v.2) := by
  have h :
      SmoothAt (openBand.prod openBand) (openBand.prod openBand)
        (Manifold.Collars.SquareCoordinates.scaleFirst a).f p :=
    (placeHere (Manifold.Collars.SquareCoordinates.scaleFirst a) p).smoothAt
  apply Prod.ext
  · have dy := LocalDiffeoAt.smoothAt ((Manifold.Collars.SquareCoordinates.line_pos a).regular p.1)
    erw [fst_tan h]
    change derivAt (openBand.prod openBand) openBand (Manifold.Collars.SquareCoordinates.line a ∘
        Prod.fst) _ _ = _
    erw [dy.d_comp smoothAt_fst, d_fst]
    exact PageCuts.affine dy (fun t => show _ = a.c + a.r * t.val from rfl) v.1

  · erw [snd_tan h]
    change derivAt (openBand.prod openBand) openBand Prod.snd p v = _
    rw [d_snd]; rfl

end

def exchangeAxes (b : Bool) : (ℝ × ℝ) ≃L[ℝ] Skein.Euclidean 2 :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans <|
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (if b then .neg ℝ else .refl ℝ ℝ)).trans axes.symm

lemma exchangeAxes_axes (b v) :
    exchangeAxes b v 0 = v.2 ∧ exchangeAxes b v 1 = if b then -v.1 else v.1 := by
  have h : exchangeAxes b v = axes.symm (v.2, if b then -v.1 else v.1) := by
    cases b <;> rfl
  rw [h]
  exact Prod.mk.inj (axes.apply_symm_apply (v.2, if b then -v.1 else v.1))

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι} {b : BeltArrangement C}

namespace PageDiagram
variable (s : PageDiagram C)

def site (x : C.Track) (u : s.CombinedEndpoints x.1) : Manifold.Collars.openSquare.X :=
  (s.y ⟨x, u⟩, 0)

lemma site_inj (x) : Injective (s.site x) :=
  fun _ _ e => (s.inc _).injective
    ((signBand_signBand (C.sign x)).injective (congrArg (fun p :
            Manifold.Collars.openSquare.X => p.1) e))

def endpoints (x : C.Track) : Configuration Manifold.Collars.openSquare where
  sites := (finite_range (s.site x)).toFinset
  atSite _ h := exchangeAxes (s.bit ⟨x, ((finite_range (s.site x)).mem_toFinset.mp h).choose⟩)

lemma endpoints_supp (x) : Skein.TangleCategory.support (s.endpoints x).w = range (s.site x) :=
  (spot_support _).trans (finite_range _).coe_toFinset

lemma endpoints_site (x u) :
    (s.endpoints x).w (s.site x u) = (exchangeAxes (s.bit ⟨x, u⟩)).toContinuousLinearMap := by
  have h : s.site x u ∈ (s.endpoints x).sites :=
    (finite_range (s.site x)).mem_toFinset.mpr (mem_range_self u)
  rw [FramedPoints.w, dite_eq_left h]
  have hz := (finite_range (s.site x)).mem_toFinset.mp h
  exact congrArg (fun j => (exchangeAxes (s.bit ⟨x, j⟩)).toContinuousLinearMap)
    (s.site_inj x hz.choose_spec)

variable [Finite ι]

def combinedEndpoints : Configuration C.jetty.Y := C.jetty.mux.conf s.endpoints

lemma combinedEndpoints_slot (x) :
    pullFrame _ (C.jetty.slot x).f s.combinedEndpoints.w = (s.endpoints x).w :=
  (C.jetty.mux.sets _).read x

lemma combinedEndpoints_supp : Skein.TangleCategory.support s.combinedEndpoints.w = range s.markedPoint := by
  have h x p : (C.jetty.slot x).f p ∈ Skein.TangleCategory.support s.combinedEndpoints.w ↔ p ∈ range (s.site x) := by
    rw [← (placeHere (C.jetty.slot x) _).supp_iff, s.combinedEndpoints_slot, s.endpoints_supp]
  apply Set.ext
  intro q
  constructor
  · obtain ⟨x, p, rfl⟩ := C.jetty.cover q
    rw [h]; rintro ⟨u, rfl⟩; exact ⟨⟨x, u⟩, rfl⟩
  · rintro ⟨⟨x, u⟩, rfl⟩
    exact (h x _).mpr (mem_range_self u)

lemma markedPoint_inj : Injective s.markedPoint := by
  rintro ⟨x, u⟩ ⟨y, v⟩ e
  obtain ⟨rfl, h⟩ := C.jetty.unique (i := x) (j := y) (x := s.site x u) (y := s.site y v) e
  exact congrArg (Sigma.mk x) (s.site_inj x h)

end PageDiagram

/-- Frame product with band. -/
def extendFrame {Y : Manifold.Collars.OrientedManifold 2} (w : Frame Y.toOpenManifold) :=
  pullFrame (Manifold.Collars.InteriorCuts.slab Y).toOpenManifold Prod.fst w

lemma extendFrame_pullback {Y Z : Manifold.Collars.OrientedManifold 2}
    (i : Manifold.Collars.OrientedEmbedding Y Z) (w : Frame Z.toOpenManifold) :
    pullFrame (Manifold.Collars.InteriorCuts.slab Y).toOpenManifold i.onCylinder.f
      (PageCuts.extendFrame w) =
      PageCuts.extendFrame (pullFrame _ i.f w) :=
  funext fun p =>
    ((placeHere i.onCylinder p).smoothAt.pullFrame_comp smoothAt_fst w).trans
      (smoothAt_fst.pullFrame_comp (placeHere i _).smoothAt w).symm

lemma carries_extendedFrame {Y Z : Manifold.Collars.OrientedManifold 2}
    {i : Manifold.Collars.OrientedEmbedding Y Z} {w v} (c : PushesFrame i w v) :
    PushesFrame i.onCylinder (PageCuts.extendFrame w) (PageCuts.extendFrame v) where
  back' := by erw [extendFrame_pullback i,c.back']
  off p hp := by
    have n := c.off p.1 (by
      rintro ⟨x, hx⟩; exact hp ⟨(x, p.2), Prod.ext hx rfl⟩)
    exact (pullFrame_mono (f := Prod.fst) (x := p) (b' := 0) n)

namespace BeltSystem.SeamWidth

/-- Map from cutting seam slot to annular slot. -/
def rotateEndpoint (T : C.SeamWidth) (x : C.Track)
    (p : (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).X) :=
  PageCuts.spin (T.angle x p.2.val) (signBand (C.sign x) p.1.1) p.1.2

lemma rotateEndpoint_tangent (T : C.SeamWidth) (x : C.Track)
    (p : (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).X)
    (h : SmoothAt (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).toOpenManifold
        smoothAnnulus (T.rotateEndpoint x) p)
    (w : (ℝ × ℝ) × ℝ) :
    let t :=
      derivAt (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).toOpenManifold
        smoothAnnulus (T.rotateEndpoint x) p w
    t.1.2 = w.1.2 ∧ t.2 = orientHeight (C.sign x) w.1.1 := by
  let A := openBand.prod openBand
  change SmoothAt (A.prod openBand)
    ((Manifold.Surface.smoothCircle.prod openBand).prod openBand) (T.rotateEndpoint x) p at h
  constructor
  · erw [fst_tan h, snd_tan h.fst]
    change derivAt (A.prod openBand) openBand (Prod.snd ∘ Prod.fst) p w = _
    erw [smoothAt_snd.d_comp smoothAt_fst, d_snd, d_fst]; rfl

  · erw [snd_tan h]
    change derivAt (A.prod openBand) openBand (signBand (C.sign x) ∘ (Prod.fst ∘ Prod.fst)) p w = _
    erw [(smooth_signBand ..).d_comp (smoothAt_fst.comp smoothAt_fst),
      smoothAt_fst.d_comp smoothAt_fst, d_fst, d_fst]
    exact d_signBand _ _ w.1.1

lemma rotateEndpoint_site (T : C.SeamWidth) (s : PageDiagram C) (x u t) :
    T.rotateEndpoint x (s.site x u, t) =
      (((T.angle x t.val)⁻¹, 0), s.level x.1 u) := by
  apply Prod.ext
  · rfl
  · exact signBand_signBand _ _

/-- Local frame computation. -/
lemma rotateEndpoint_frame (T : C.SeamWidth) (s : PageDiagram C) (x)
    (h : ∀ p, SmoothAt (Manifold.Collars.InteriorCuts.slab
          Manifold.Collars.openSquare).toOpenManifold smoothAnnulus (T.rotateEndpoint x) p)
    {f : Frame smoothAnnulus} (tun : RotatedCircles (s.word x.1).toSigns (s.level x.1) f) :
    pullFrame (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).toOpenManifold
      (T.rotateEndpoint x) f = PageCuts.extendFrame (s.endpoints x).w := by
  funext p
  apply ContinuousLinearMap.ext
  intro w
  change f (T.rotateEndpoint x p) _ = _
  rw [PageCuts.extendFrame]
  erw [pullFrame_fst]
  rcases p with ⟨p, t⟩
  by_cases m : p ∈ range (s.site x)
  · obtain ⟨u, rfl⟩ := m
    let r := s.site x u
    let v :=
      derivAt (Manifold.Collars.InteriorCuts.slab Manifold.Collars.openSquare).toOpenManifold
        smoothAnnulus (T.rotateEndpoint x) (r, t) w
    obtain ⟨vz, vy⟩ := T.rotateEndpoint_tangent x _ (h (r, t)) w

    change f (T.rotateEndpoint x (s.site x u, t)) v = (s.endpoints x).w (s.site x u) w.1
    rw [rotateEndpoint_site, s.endpoints_site]
    apply axes.injective
    change axes _ = axes (exchangeAxes _ _)
    apply Prod.ext
    · exact (((tun.form u ((T.angle x t.val)⁻¹) v).1.trans vz).trans
          (exchangeAxes_axes (s.bit ⟨x, u⟩) w.1).1.symm)
    · refine ((tun.form u ((T.angle x t.val)⁻¹) v).2.trans ?_).trans
        (exchangeAxes_axes (s.bit ⟨x, u⟩) w.1).2.symm
      change v.2 = _ at vy
      rw [vy]
      change (if (s.word x.1).sign u then _ else _) =
        (if (if C.sign x then (s.word x.1).sign u else !(s.word x.1).sign u) then _ else _)
      cases C.sign x <;> cases (s.word x.1).sign u <;> simp [orientHeight]
  · have off : T.rotateEndpoint x (p, t) ∉ Skein.TangleCategory.support f := by
      rw [tun.axis]
      rintro ⟨u, z, e⟩
      have py : signBand (C.sign x) p.1 = s.level _ u := congrArg (fun a : smoothAnnulus.X => a.2) e
      have pz : p.2 = 0 := congrArg (fun a : smoothAnnulus.X => a.1.2) e
      exact m ⟨u, Prod.ext
        (show signBand (C.sign x) (s.level _ u) = p.1 from
          by rw [← py,signBand_signBand _ _]) pz.symm⟩
    change f _ _ = (s.endpoints x).w p _
    rw [zero_of_off off,
      zero_of_off (show p ∉ Skein.TangleCategory.support (s.endpoints x).w from (s.endpoints_supp x).symm ▸ m)]
    rfl

end BeltSystem.SeamWidth

lemma LinkPlacement.through [Finite ι] (v : LinkPlacement b) (g : SeamCoordinates b.time) :
    pullFrame _ (b.cuttingBand g).band.f v.src.w = PageCuts.extendFrame
      v.toPageDiagram.combinedEndpoints.w := by
  let A := b.cuttingBand g
  funext p
  rcases p with ⟨y, t⟩
  obtain ⟨x, w, rfl⟩ := C.jetty.cover y
  let j :
      Manifold.Collars.OrientedEmbedding (Manifold.Collars.InteriorCuts.slab
          Manifold.Collars.openSquare) (Manifold.Collars.InteriorCuts.slab C.jetty.Y) :=
    (C.jetty.slot x).onCylinder
  let i := b.slots.e x.1
  have eq : A.band.f ∘ j.f = i.f ∘ b.time.rotateEndpoint x :=
    funext fun p => b.band_hold g x p.1.1 p.1.2 p.2
  have r (p) :
      Skein.FramedFamily.LocalDiffeoAt (Manifold.Collars.InteriorCuts.slab
          Manifold.Collars.openSquare).toOpenManifold smoothAnnulus (b.time.rotateEndpoint x)
        p := by
    apply SmoothStructure.cancel_left (placeHere i _) i.inj
    erw [← eq]
    exact (placeHere _ _).comp (placeHere j p)
  have p :=
    b.time.rotateEndpoint_frame v.toPageDiagram x (fun q => (r q).smoothAt) (v.rotated_word x.1)
  have l :
      pullFrame _ j.f (pullFrame _ A.band.f v.src.w) =
      PageCuts.extendFrame (v.toPageDiagram.endpoints x).w := by
    rw [← p]
    funext q
    refine ((placeHere j q).smoothAt.pullFrame_comp (placeHere A.band _).smoothAt v.src.w).trans ?_
    rw [eq]
    exact ((r q).smoothAt.pullFrame_comp (placeHere i _).smoothAt v.src.w).symm

  have k :
      pullFrame _ j.f (PageCuts.extendFrame v.toPageDiagram.combinedEndpoints.w) =
        PageCuts.extendFrame (v.toPageDiagram.endpoints x).w :=
    (extendFrame_pullback _ _).trans (congrArg PageCuts.extendFrame (v.toPageDiagram.combinedEndpoints_slot x))
  exact (placeHere j (w, t)).cancel.mp (congrFun (l.trans k.symm) _)

open Skein.Cylinder
variable {F G : PortSurface} {L : EndpointPairings}

namespace EndpointRows

def mapBy (p : EndpointRows L F) (i : PortEmbedding F G) : EndpointRows L G where
  port ν := i.dst ∘ p.port ν
  y ν x := Manifold.Collars.SquareCoordinates.line (i.interval (p.port ν x)) (p.y ν x)
  endpoints ν := (DisjointPlacements.single i.inc).conf (fun _ => p.endpoints ν)

variable (p : EndpointRows L F) (i : PortEmbedding F G)

lemma carry (ν) : PushesFrame i.inc (p.endpoints ν).w ((p.mapBy i).endpoints ν).w where
  back' := ((DisjointPlacements.single i.inc).sets (fun _ => p.endpoints ν)).read ()
  off _ hy := ((DisjointPlacements.single i.inc).sets (fun _ => p.endpoints ν)).off (fun h =>
    hy ((mem_iUnion.mp h).choose_spec))

lemma points (ν) : i.inc.f ∘ p.point ν = (p.mapBy i).point ν :=
  funext fun _ => i.eqn ..

lemma map_frame (ν x) (y z : ℝ) :
    p.localFrame ν x (y, z) =
      (p.mapBy i).localFrame ν x ((i.interval (p.port ν x)).r*y, z) := by
  let w := ((p.mapBy i).endpoints ν).w
  let k := p.port ν x
  let f := Manifold.Collars.SquareCoordinates.scaleFirst (i.interval k)
  let j := G.slot (i.dst k)
  let s := (p.y ν x, (0 : Band))
  have e :
      p.localFrame ν x =
      pullFrame _ f.f (pullFrame _ j.f w) s := by
    change pullFrame _ (F.slot k).f (p.endpoints ν).w s = _
    rw [← (p.carry i ν).back']
    erw [(placeHere (F.slot k) s).smoothAt.pullFrame_comp (placeHere i.inc _).smoothAt,
      (placeHere f s).smoothAt.pullFrame_comp (placeHere j _).smoothAt,
      show i.inc.f ∘ (F.slot k).f = j.f ∘ f.f from funext (i.eqn k)]
  rw [e]
  change (p.mapBy i).localFrame ν x (derivAt _ _ (Manifold.Collars.SquareCoordinates.scaleFirst _).f
      s (y, z)) = _
  rw [d_lay]

lemma map_ok (h : p.Compatible) : (p.mapBy i).Compatible where
  sites ν := by
    rw [← spot_support, (p.carry i ν).supp_eq, spot_support, h.sites,
      ← range_comp, p.points]
  inj ν := by
    rw [← p.points]; exact i.inc.inj.comp (h.inj ν)
  bb ν x := by
    have f := h.bb ν x
    rwa [p.map_frame i, mul_zero] at f
  bit ν x := by
    let r := (i.interval (p.port ν x)).r
    have hr : 0 < r := (i.interval _).pos
    have u := h.bit ν x

    let y := (p.mapBy i).localFrame ν x (1, 0) 1
    have eq : p.localFrame ν x (1, 0) 1 = r * y := by
      rw [p.map_frame i, show (r*1, (0 : ℝ)) = r • ((1, 0) : ℝ × ℝ) by
        exact Prod.ext rfl (mul_zero _).symm, map_smul]
      rfl
    rw [eq] at u
    change if L.bit ν x then y < 0 else 0 < y
    split <;> split at u <;> try contradiction
    all_goals nlinarith

end EndpointRows

variable {M N : Manifold.Collars.OrientedManifold 3} {A : CuttingBand F M} {B : CuttingBand G N}
    {i : PortEmbedding F G} {j : Manifold.Collars.OrientedEmbedding M N} {w : Link M} {v : Link N}

lemma RespectsBand.through (g : RespectsBand A B i j) {f : Frame F.Y.toOpenManifold} {k}
    (h : pullFrame _ A.band.f w.w = PageCuts.extendFrame f)
    (c : PushesFrame j w.w v.w) (q : PushesFrame i.inc f k) :
    pullFrame _ B.band.f v.w = PageCuts.extendFrame k := by
  have e : PushesFrame i.inc.onCylinder (pullFrame _ A.band.f w.w) (pullFrame _ B.band.f v.w) :=
    tow A.band B.band i.inc.onCylinder
      (funext fun p => (g.band p.1 p.2).symm) g.reflects_band c
  erw [h] at e
  exact e.unique (carries_extendedFrame q)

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

open Manifold.Collars.InteriorCuts Skein.TangleCategory

namespace PageComparison

variable {n : ℕ} {ι : Type} [Finite ι] {C : BeltSystem n ι} {b : BeltArrangement C}
    (v : Bool → LinkPlacement b) (g : SeamCoordinates b.time)

def endpointPairings : EndpointPairings where
  Leg ν := (v ν).toPageDiagram.Leg
  bit ν := (v ν).toPageDiagram.bit
  tau d ν := (v ν).toPageDiagram.tau d
  involutive d ν := (v ν).toPageDiagram.twice d
  moves d ν := (v ν).toPageDiagram.moves d

def pins : EndpointRows (endpointPairings v) C.jetty where
  port _ := Sigma.fst
  y ν := (v ν).toPageDiagram.y
  endpoints ν := (v ν).toPageDiagram.combinedEndpoints

private lemma polar (ν : Bool) (x : (endpointPairings v).Leg ν) (y) :
    (pins v).localFrame ν x y 0 = y.2 ∧
    (pins v).localFrame ν x y 1 = if (endpointPairings v).bit ν x then -y.1 else y.1 := by
  let s := (v ν).toPageDiagram
  have e :
      (pins v).localFrame ν x = (exchangeAxes ((endpointPairings v).bit ν
            x)).toContinuousLinearMap := by
    rcases x with ⟨k, u⟩
    exact (congrFun (s.combinedEndpoints_slot k) (s.site k u)).trans (s.endpoints_site k u)
  rw [e]
  exact exchangeAxes_axes ..

lemma pins_ok : (pins v).Compatible where
  sites ν := (spot_support _).symm.trans (v ν).toPageDiagram.combinedEndpoints_supp
  inj ν := (v ν).toPageDiagram.markedPoint_inj
  bb ν x := by rw [(polar ..).1,(polar ..).2]; simp
  bit ν x := by rw [(polar ..).2]; split <;> norm_num

def flags : EndpointRows (endpointPairings v) (portUnion n) :=
  (pins v).mapBy g.embedPorts

lemma flags_ok : (flags v g).Compatible :=
  (pins v).map_ok g.embedPorts (pins_ok v)

private lemma flag_face (ν : Bool) (x : (endpointPairings v).Leg ν) :
    Manifold.Collars.SquareCoordinates.line (g.portChart ((flags v g).port ν x))
      ((flags v g).y ν x) =
      g.bandCoordinate ((v ν).toPageDiagram.a x) :=
  g.face _ _

private lemma flag_order (ν x z)
    (e : (flags v g).port ν z = (flags v g).port ν x) :
    (flags v g).y ν z < (flags v g).y ν x ↔
      (v ν).toPageDiagram.a z < (v ν).toPageDiagram.a x := by
  rw [← (Manifold.Collars.SquareCoordinates.line_mono
        (g.portChart ((flags v g).port ν x))).lt_iff_lt, flag_face,
    ← e, flag_face]
  exact g.side.strict.lt_iff_lt

lemma alternate (h : ParityLaw n) : (flags v g).Alternate := by
  have ports (ν : Bool) (z : (endpointPairings v).Leg ν) (i : OccupiedPort n) :
      (flags v g).port ν z = i ↔ (v ν).toPageDiagram.port z = i.val :=
    Subtype.val_injective.eq_iff.symm

  constructor
  · intro ν i
    simp only [ports]
    exact ((v ν).toPageDiagram.alternate h _).1
  · intro ν x
    let j := (v ν).toPageDiagram.port x
    have e :
        {z | (flags v g).port ν z = (flags v g).port ν x ∧
          (flags v g).y ν z < (flags v g).y ν x} =
        {z | (v ν).toPageDiagram.port z = j ∧ (v ν).toPageDiagram.a z < (v ν).toPageDiagram.a x} := by
      ext z
      exact (and_congr_right (flag_order v g ν x z)).trans
        (and_congr (ports ν z ((flags v g).port ν x)) Iff.rfl)
    rw [e]
    exact ((v ν).toPageDiagram.alternate h _).2 x rfl

lemma switches (d : Bool) (x : (endpointPairings v).All) :
    (flags v g).atPort ((endpointPairings v).turn d x) ≠ (flags v g).atPort x :=
  fun e => C.leaves d ((pins v).atPort x) (congrArg (fun w : OccupiedPort n => w.val) e)

lemma deterministic (d : Bool) (x y : (endpointPairings v).All)
    (e : (pins v).atPort x = (pins v).atPort y) :
    (pins v).atPort ((endpointPairings v).turn d x) = (pins v).atPort
      ((endpointPairings v).turn d y) :=
  congrArg (C.mark d) e

private lemma follows (x : (endpointPairings v).All) (w : List Bool) :
    ((flags v g).atPort ((endpointPairings v).follow w x)).val =
      C.itinerary ((pins v).atPort x) w := by
  induction w generalizing x with
  | nil => rw [C.start]; rfl
  | cons d w ih =>
    rw [EndpointPairings.follow, comp_apply, ih, C.step]
    rfl

lemma itinerary (x y : (endpointPairings v).All)
    (h : ∀ w, (flags v g).atPort ((endpointPairings v).follow w x) =
      (flags v g).atPort ((endpointPairings v).follow w y)) :
    (pins v).atPort x = (pins v).atPort y := by
  apply C.itinerary_inj
  funext w
  rw [← follows v g, ← follows v g, h]

def inner : SeparatingDiagram (endpointPairings v) where
  cutSurface := C.jetty
  ambient := b.source
  U := (b.cuttingBand g).U
  cut := (b.cuttingBand g).cut
  sectorMerge d := (b.moat g d).sectorMerge
  endpoints := pins v
  links ν := (v ν).src

def outer : SeparatingDiagram (endpointPairings v) where
  cutSurface := portUnion n
  ambient := pageAmbient n
  U := g.cuttingBand.U
  cut := g.cuttingBand.cut
  sectorMerge d := (g.slitModel d).sectorMerge
  endpoints := flags v g
  links ν := (v ν).tgt

lemma inner_ok : (inner v g).Compatible where
  endpointRows := pins_ok v
  through ν := (v ν).through g
  blackboardFramed d ν := (v ν).blackboardFramed_src g d
  pairedColorings d ν := (v ν).pairedColorings_src g d
  admitsCollarMotion d ν := (b.moat g d).admitsCollarMotion (v ν).src

lemma outer_ok : (outer v g).Compatible where
  endpointRows := flags_ok v g
  through ν := (b.respectsBand g).through ((v ν).through g) (v ν).push ((pins v).carry g.embedPorts ν)
  blackboardFramed d ν := (v ν).blackboardFramed_tgt g d
  pairedColorings d ν := by
    have e :
        (outer v g).collarMark d ν = g.cuttingBand.tip d ∘ g.embedPorts.inc.f ∘
          (v ν).toPageDiagram.markedPoint :=
      congrArg (g.cuttingBand.tip d ∘ ·) ((pins v).points g.embedPorts ν).symm
    rw [e]
    exact (v ν).pairedColorings_tgt g d
  admitsCollarMotion d ν := (g.slitModel d).admitsCollarMotion (v ν).tgt

def diagramEmbedding : DiagramEmbedding (inner v g) (outer v g) :=
  ⟨g.embedPorts, b.embed⟩

lemma diagramEmbedding_ok : (diagramEmbedding v g).Compatible where
  band := Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p => (b.respectsBand g).band p.1 p.2)
  preimage_band_subset := fun x => (b.respectsBand g).reflects_band x
  sides d := fun x => ((b.respectsBand g).sides d x).mpr
  foot ν x := congrFun ((pins v).points g.embedPorts ν) x
  pull ν := (v ν).push.back'
  reach ν _ m := not_not.mp fun k => m ((v ν).push.off _ k)

def twoSidedComparison (h : ParityLaw n) : TwoSidedComparison where
  pairings := endpointPairings v
  source := inner v g
  target := outer v g
  embed := diagramEmbedding v g
  src := inner_ok v g
  tgt := outer_ok v g
  ok := diagramEmbedding_ok v g
  alternate := PageComparison.alternate v g h
  switches := switches v g
  deterministic := deterministic v
  itinerary := itinerary v g

end PageComparison

theorem beltComparison : BeltComparison := by
  intro n h ι _ C b v
  obtain ⟨g⟩ := seamCoordinates b.time
  exact AdmitsComparison.twoSidedComparison (PageComparison.twoSidedComparison v g h)

end PageCuts

end

end OAI.Geometry.ExoticSphere
