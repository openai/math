import OAI.Geometry.ExoticSphere.Annulus.BoundaryOrder
import OAI.Geometry.Skein.Cylinder.BoundaryPrisms

/-!
Use disjoint plate charts at the boundary points to reconstruct local pairings from planar
projections.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines

open Function Set Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily PageCuts
open Manifold.SupportedIsotopy (axes)
open scoped Classical

def tangentY : Manifold.Collars.planeDisk.atlas.E := axes.symm ((1, 0) : ℝ × ℝ)

def tangentZ : Manifold.Collars.planeDisk.atlas.E := axes.symm ((0, 1) : ℝ × ℝ)

variable {P Q : Manifold.Collars.OrientedManifold 2}

private structure NormalTest (P : Manifold.Collars.OrientedManifold 2) (u : P.X → ℝ)
    (du : P.atlas.E → ℝ) :
    Prop where
  smoothAt x : SmoothAt P.toOpenManifold R u x
  differential_eq (x v) : derivAt P.toOpenManifold R u x v = du v

private lemma NormalTest.diag {u du r dr} (f : NormalTest P u du) (g : NormalTest Q r dr)
    (j : Manifold.Collars.OrientedEmbedding P Q)
    (c s : ℝ) (h : ∀ x, r (j.f x) = c + s * u x)
    (x v) : dr (derivAt P.toOpenManifold Q.toOpenManifold j.f x v) = s * du v := by
  let a (z : ℝ) := c + s * z
  have hsmooth : SmoothAt R R a (u x) :=
    smoothAt_of_global (show ContDiff ℝ _ a from by unfold a; fun_prop).contMDiff _
  have d_a : derivAt R R a (u x) = s • ContinuousLinearMap.id ℝ ℝ :=
    (d_self ..).trans (((hasFDerivAt_id _).const_mul s).const_add c).fderiv
  have dj : SmoothAt P.toOpenManifold Q.toOpenManifold j.f x :=
    LocalDiffeoAt.smoothAt (j.preservesOrientation.regular x)
  have k := (g.smoothAt (j.f x)).d_comp dj
  rw [show r ∘ j.f = a ∘ u from funext h, hsmooth.d_comp (f.smoothAt x), d_a] at k
  rw [← g.differential_eq (j.f x), ← f.differential_eq x]
  exact DFunLike.congr_fun k.symm v

private lemma diskNormalTest (l : Skein.Euclidean 2 →L[ℝ] ℝ) :
    NormalTest Manifold.Collars.planeDisk (fun x => l x.val) l := by
  have sl y : SmoothAt (Manifold.Collars.euclidean 2).toOpenManifold R l y :=
    smoothAt_of_global l.contDiff.contMDiff _
  have sb x :
      SmoothAt Manifold.Collars.planeDisk.toOpenManifold
        (Manifold.Collars.euclidean 2).toOpenManifold Subtype.val x :=
    LocalDiffeoAt.smoothAt ((Manifold.Collars.openDisk_pos 2).regular x)
  exact ⟨fun _ => (sl _).comp (sb _), fun x v => by
    have dl : derivAt (Manifold.Collars.euclidean 2).toOpenManifold R l x.val = l :=
      (d_self ..).trans l.hasFDerivAt.fderiv
    have db :
        derivAt Manifold.Collars.planeDisk.toOpenManifold
          (Manifold.Collars.euclidean 2).toOpenManifold Subtype.val x =
        ContinuousLinearMap.id ℝ (Skein.Euclidean 2) :=
      mfderiv_extChartAt_self (I := Manifold.Collars.planeDisk.atlas.I) (x := x)
    change derivAt Manifold.Collars.planeDisk.toOpenManifold R (l ∘ Subtype.val) x v = _
    rw [(sl _).d_comp (sb x), dl, db]
    rfl⟩

private lemma diskY :
    NormalTest Manifold.Collars.planeDisk (fun x => (axes x.val).1) (fun v => (axes v).1) :=
  diskNormalTest ((ContinuousLinearMap.fst ..).comp axes.toContinuousLinearMap)

private lemma brickY :
    NormalTest Manifold.Collars.openSquare (fun x => x.1.val) (fun v => v.1) := by
  have s x : SmoothAt openBand R Subtype.val x :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular x)
  exact ⟨fun _ => (s _).comp smoothAt_fst, fun x v => by
    have db : derivAt openBand R Subtype.val x.1 = ContinuousLinearMap.id ℝ ℝ :=
      mfderiv_extChartAt_self (I := openBand.atlas.I) (x := x.1)
    change derivAt (openBand.prod openBand) R (Subtype.val ∘ Prod.fst) x v = _
    rw [(s _).d_comp smoothAt_fst, db, d_fst]
    rfl⟩

private lemma diskZ :
    NormalTest Manifold.Collars.planeDisk (fun x => (axes x.val).2) (fun v => (axes v).2) :=
  diskNormalTest ((ContinuousLinearMap.snd ..).comp axes.toContinuousLinearMap)

private lemma brickZ :
    NormalTest Manifold.Collars.openSquare (fun x => x.2.val) (fun v => v.2) := by
  have s x : SmoothAt openBand R Subtype.val x :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular x)
  exact ⟨fun _ => (s _).comp smoothAt_snd, fun x v => by
    have db : derivAt openBand R Subtype.val x.2 = ContinuousLinearMap.id ℝ ℝ :=
      mfderiv_extChartAt_self (I := openBand.atlas.I) (x := x.2)
    change derivAt (openBand.prod openBand) R (Subtype.val ∘ Prod.snd) x v = _
    rw [(s _).d_comp smoothAt_snd, db, d_snd]
    rfl⟩

lemma d_crop (c : Manifold.Collars.SquareCoordinates.Scales) (x v) :
    derivAt Manifold.Collars.planeDisk.toOpenManifold Manifold.Collars.openSquare.toOpenManifold
      (Manifold.Collars.SquareCoordinates.scales c).f x v =
      (c.y.val * (axes v).1, c.z.val * (axes v).2) := by
  refine Prod.ext
    (diskY.diag brickY _ 0 _ (fun x => ?_) x v)
    (diskZ.diag brickZ _ 0 _ (fun x => ?_) x v)
  · rw [zero_add]
    exact Manifold.Collars.SquareCoordinates.dilation_line _
      (Manifold.Collars.SquareCoordinates.ofDisk.f x).1
  · rw [zero_add]
    exact Manifold.Collars.SquareCoordinates.dilation_line _
      (Manifold.Collars.SquareCoordinates.ofDisk.f x).2

variable {L : EndpointPairings} {F : PortSurface} (p : EndpointRows L F) (a : SinglePortEmbedding F)

def pier (i : F.Port) : Manifold.Collars.OrientedEmbedding Manifold.Collars.openSquare Manifold.Collars.planeDisk :=
  (F.slot i).comp a.plateMap

lemma pier_at (i : F.Port) (x : Manifold.Collars.openSquare.X) :
    axes ((pier a i).f x).val = ((a.interval i).f x.1.val / 2, x.2.val / 2) := by
  rw [pier, a.viaPlate]
  refine (Manifold.Collars.SquareCoordinates.toDisk_val _).trans (Prod.ext ?_ ?_)
  all_goals exact (mul_comm _ _).trans (mul_one_div ..)

lemma d_pier (i : F.Port) (x) (v : ℝ × ℝ) :
    axes (derivAt Manifold.Collars.openSquare.toOpenManifold
        Manifold.Collars.planeDisk.toOpenManifold (pier a i).f x v) =
      ((a.interval i).r / 2 * v.1, 1/2 * v.2) := by
  refine Prod.ext
    (brickY.diag diskY _ ((a.interval i).c / 2) _ (fun x => ?_) x v)
    (brickZ.diag diskZ _ 0 _ (fun x => ?_) x v)
  all_goals rw [pier_at]; simp [LittleDisks.Homothety.f]; ring

section Cyan

def BlackboardFramed (b : Bool) (dy dz : Skein.Euclidean 2) :=
  (0 < dz 0 ∧ dz 1 = 0) ∧ if b then dy 1 < 0 else 0 < dy 1

lemma blackboardFramed_scale {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (b) (y z) :
    PlanarLines.BlackboardFramed b (r • y) (s • z) ↔ PlanarLines.BlackboardFramed b y z := by
  change (((0 < s * z 0) ∧ (s * z 1 = 0)) ∧ if b then r * y 1 < 0 else 0 < r * y 1) ↔ _
  simp [PlanarLines.BlackboardFramed, hs.ne', mul_pos_iff_of_pos_left hs,
      mul_pos_iff_of_pos_left hr,
    show r * y 1 < 0 ↔ y 1 < 0 by simpa using (mul_lt_mul_iff_of_pos_left hr (b := y 1) (c := 0))]

lemma crop_blackboardFramed (c : Manifold.Collars.SquareCoordinates.Scales)
    (w : Frame Manifold.Collars.openSquare.toOpenManifold) (x b) :
    let u :=
      pullFrame Manifold.Collars.planeDisk.toOpenManifold
        (Manifold.Collars.SquareCoordinates.scales c).f w x
    let v := w ((Manifold.Collars.SquareCoordinates.scales c).f x)
    PlanarLines.BlackboardFramed b (u tangentY) (u tangentZ) ↔ PlanarLines.BlackboardFramed b
      (v ((1, 0) : ℝ × ℝ)) (v ((0, 1) : ℝ × ℝ)) := by
  simp only [pullFrame_eq, ContinuousLinearMap.comp_apply, d_crop, tangentY, tangentZ,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [show ((c.y.val * (1:ℝ),c.z.val * 0) : ℝ × ℝ) = c.y.val • ((1,0):ℝ × ℝ) by simp,
    show ((c.y.val * (0:ℝ),c.z.val * 1) : ℝ × ℝ) = c.z.val • ((0,1):ℝ × ℝ) by simp,
    map_smul, map_smul]
  exact blackboardFramed_scale c.y.property.1 c.z.property.1 ..

lemma pier_blackboardFramed (i : F.Port) (w : Frame Manifold.Collars.planeDisk.toOpenManifold)
    (x b) :
    let u := pullFrame Manifold.Collars.openSquare.toOpenManifold (pier a i).f w x
    let v := w ((pier a i).f x)
    PlanarLines.BlackboardFramed b (u ((1, 0) : ℝ × ℝ)) (u ((0, 1) : ℝ × ℝ)) ↔
      PlanarLines.BlackboardFramed b (v tangentY) (v tangentZ) := by
  let d' :=
    derivAt Manifold.Collars.openSquare.toOpenManifold Manifold.Collars.planeDisk.toOpenManifold
      (pier a i).f x
  have u : d' ((1, 0) : ℝ × ℝ) = ((a.interval i).r/2) • tangentY := by
    apply axes.injective; unfold d'
    rw [d_pier, map_smul]; simp [tangentY]
  have v : d' ((0, 1) : ℝ × ℝ) = (1/2 : ℝ) • tangentZ := by
    apply axes.injective; unfold d'
    rw [d_pier, map_smul]; simp [tangentZ]
  simp only [pullFrame_eq, ContinuousLinearMap.comp_apply]
  rw [u, v, map_smul, map_smul]
  exact blackboardFramed_scale (half_pos (a.interval i).pos) (by norm_num) ..

end Cyan

structure Pins (S : Set L.All) (y : L.All → ℝ) (q : Bool → Configuration Manifold.Collars.planeDisk)
    (z : L.All → Manifold.Collars.planeDisk.X) : Prop where
  sites (ν) : TangleCategory.support (q ν).w = z '' {x ∈ S | x.1 = ν}
  inj (ν) : InjOn z {x ∈ S | x.1 = ν}
  level : ∀ x ∈ S, (axes (z x).val).2 = 0
  order : ∀ x ∈ S, ∀ v ∈ S, (axes (z x).val).1 < (axes (z v).val).1 → y x < y v
  blackboardFramed : ∀ x ∈ S,
    PlanarLines.BlackboardFramed (sign x) ((q x.1).w (z x) tangentY) ((q x.1).w (z x) tangentZ)

def placedConfig (ν : Bool) : Configuration Manifold.Collars.planeDisk :=
  Cylinder.pushConfig a.plateMap (p.endpoints ν)

def placedPoint : L.All → Manifold.Collars.planeDisk.X
  | ⟨ν,x⟩ => a.plateMap.f (p.point ν x)

lemma placeHere {n : ℕ} {X Y : Manifold.Collars.OrientedManifold n}
    (i : Manifold.Collars.OrientedEmbedding X Y) (x) :
    LocalDiffeoAt X.toOpenManifold Y.toOpenManifold i.f x := i.preservesOrientation.regular x

lemma send_support (j : Manifold.Collars.OrientedEmbedding P Q) (q : Configuration P) :
    TangleCategory.support (Cylinder.pushConfig j q).w = j.f '' TangleCategory.support q.w := by
  rw [← Cylinder.pushConfig_read j q]
  ext y
  constructor
  · intro hy
    have : y ∈ range j.f := by_contra fun n => hy (Cylinder.pushConfig_off n q)
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, (placeHere _ _).supp_iff.mpr hy, rfl⟩
  rintro ⟨x, hx, rfl⟩
  exact (placeHere _ _).supp_iff.mp hx

lemma fence_pins (ok : p.Compatible) :
    Pins univ (ordinate p a) (placedConfig p a) (placedPoint p a) where
  sites ν := by
    rw [placedConfig, send_support, spot_support, ok.sites]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨ν, x⟩, ⟨trivial, rfl⟩, rfl⟩
    rintro _ ⟨⟨ν, x⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  inj ν := by
    rintro ⟨_, x⟩ ⟨-, rfl⟩ ⟨_, z⟩ ⟨-, rfl⟩ h
    exact congrArg _ (ok.inj _ (a.plateMap.inj h))
  level := by
    rintro ⟨ν, x⟩ -
    exact (congrArg Prod.snd (pier_at a (p.port ν x) (p.y ν x, 0))).trans (zero_div _)
  order _ _ _ _ h := h
  blackboardFramed := by
    rintro ⟨ν, x⟩ -
    apply (pier_blackboardFramed a (p.port ν x) (placedConfig p a ν).w (p.y ν x, 0) _).mp
    have e := ((placeHere (F.slot (p.port ν x)) (p.y ν x, 0)).smoothAt.pullFrame_comp
      (placeHere a.plateMap _).smoothAt (Cylinder.pushConfig a.plateMap (p.endpoints ν)).w).symm
    rw [Cylinder.pushConfig_read] at e
    rw [show pullFrame Manifold.Collars.openSquare.toOpenManifold (pier a (p.port ν x)).f
        (placedConfig p a ν).w (p.y ν x, 0) =
      p.localFrame ν x from e]
    exact ⟨ok.bb ν x, ok.bit ν x⟩

private lemma pull_exists (j : Manifold.Collars.OrientedEmbedding P Q) (q : Configuration Q) :
    ∃ r : Configuration P, r.w = pullFrame P.toOpenManifold j.f q.w :=
  mk_spot (fun x => (placeHere _ _).pull (regularFrameAt_spot q _))
    (by
      rw [show TangleCategory.support (pullFrame P.toOpenManifold j.f q.w) = j.f ⁻¹' TangleCategory.support q.w from
        Set.ext fun _ => (placeHere _ _).supp_iff, spot_support]
      exact (q.sites.finite_toSet.preimage j.inj.injOn).isCompact)

def pull (j : Manifold.Collars.OrientedEmbedding P Q) (q : Configuration Q) : Configuration P :=
  (pull_exists j q).choose

lemma pull_w (j : Manifold.Collars.OrientedEmbedding P Q) (q : Configuration Q) :
    (pull j q).w = pullFrame P.toOpenManifold j.f q.w := (pull_exists j q).choose_spec

structure ChartCover (F : PortSurface) where
  crop : F.Port → Manifold.Collars.SquareCoordinates.Scales

namespace ChartCover
variable (D : ChartCover F)

def slot (i : F.Port) : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk F.Y :=
  (Manifold.Collars.SquareCoordinates.scales (D.crop i)).comp (F.slot i)

def disjointPlacements :
    Cylinder.DisjointPlacements (fun _ : F.Port => Manifold.Collars.planeDisk) F.Y where
  e := D.slot
  disjointImages := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp (F.sep h) ⟨_, rfl⟩ ⟨_, e⟩

def Hits (r : Configuration F.Y) := TangleCategory.support r.w ⊆ D.disjointPlacements.images

def CoversFeet : Prop := ∀ ν, D.Hits (p.endpoints ν)

def pick (r : Configuration F.Y) (i : F.Port) := pull (D.slot i) r

lemma sets (r : Configuration F.Y) (h : D.Hits r) : D.disjointPlacements.Sets (D.pick r) r where
  read _ := (pull_w ..).symm
  off n := not_not.mp fun e => n (h e)

lemma picks (r : Configuration F.Y) (h : D.Hits r) :
    D.disjointPlacements.conf (D.pick r) = r :=
  Cylinder.DisjointPlacements.sets_unique (D.disjointPlacements.sets _) (D.sets r h)

lemma hits_of_points {r : Configuration F.Y} (V : Set Band)
    (seed : ∀ i, ∀ y ∈ V, (y, 0) ∈ range (Manifold.Collars.SquareCoordinates.scales (D.crop i)).f)
    (h : ∀ x ∈ TangleCategory.support r.w, ∃ i y, y ∈ V ∧ (F.slot i).f (y, 0) = x) :
    D.Hits r := by
  intro x hx
  obtain ⟨i, y, hy, rfl⟩ := h x hx
  obtain ⟨z, e⟩ := seed i y hy
  exact mem_iUnion.mpr ⟨i, z, congrArg (F.slot i).f e⟩

def seeded (t : Ioo (0 : ℝ) 1) : ChartCover F :=
  ⟨fun i => Manifold.Collars.SquareCoordinates.diskScales (a.interval i) t⟩

lemma seeded_coversFeet (ok : p.Compatible) : ∃ t, (seeded a t).CoversFeet p := by
  obtain ⟨t, h⟩ :=
    Manifold.Collars.SquareCoordinates.diskScales_mid (range fun x : L.All => p.y x.1 x.2)
      (finite_range _)
  refine ⟨t, fun ν => hits_of_points _ _ (fun i => h (a.interval i)) ?_⟩
  rw [spot_support, ok.sites]
  rintro _ ⟨x, rfl⟩
  exact ⟨p.port ν x, _, ⟨⟨ν, x⟩, rfl⟩, rfl⟩

private theorem seated {i ν z} {x : L.Leg ν}
    (e : (D.slot i).f z = p.point ν x) : p.port ν x = i := by
  by_contra ne
  exact disjoint_left.mp (F.sep ne) ⟨_, rfl⟩ ⟨_, e⟩

private def center : Manifold.Collars.planeDisk.X := ⟨0, mem_ball_zero_iff.mpr (by simp)⟩

def pin (i : F.Port) (x : L.All) : Manifold.Collars.planeDisk.X :=
  if h : p.point x.1 x.2 ∈ range (D.slot i).f then h.choose else center

lemma in_place (ok : p.Compatible) (holds : D.CoversFeet p) {i : F.Port} {x : L.All}
    (hx : x ∈ block p i) :
    (D.slot i).f (D.pin p i x) = p.point x.1 x.2 := by
  have h : p.point x.1 x.2 ∈ TangleCategory.support (p.endpoints x.1).w := by rw [spot_support,ok.sites]; exact ⟨_,rfl⟩
  obtain ⟨j, z, e⟩ := mem_iUnion.mp (holds x.1 h)
  have ji : j = i := (seated p D e).symm.trans hx
  subst j
  have k : p.point x.1 x.2 ∈ range (D.slot i).f := ⟨z, e⟩
  rw [pin, dite_eq_left k]
  exact k.choose_spec

lemma in_slot (ok : p.Compatible) (holds : D.CoversFeet p) {i : F.Port} {x : L.All}
    (hx : x ∈ block p i) :
    (Manifold.Collars.SquareCoordinates.scales (D.crop i)).f (D.pin p i x) = (p.y x.1 x.2, 0) := by
  obtain ⟨_, x⟩ := x
  cases (show p.port _ x = i from hx)
  exact (F.slot _).inj (D.in_place p ok holds hx)

lemma crop_y (c : Manifold.Collars.SquareCoordinates.Scales) (z : Manifold.Collars.planeDisk.X) :
    ((Manifold.Collars.SquareCoordinates.scales c).f z).1.val = c.y.val * (axes z.val).1 :=
  Manifold.Collars.SquareCoordinates.dilation_line c.y (Manifold.Collars.SquareCoordinates.ofDisk.f
      z).1

lemma crop_z (c : Manifold.Collars.SquareCoordinates.Scales) (z : Manifold.Collars.planeDisk.X) :
    ((Manifold.Collars.SquareCoordinates.scales c).f z).2.val = c.z.val * (axes z.val).2 :=
  Manifold.Collars.SquareCoordinates.dilation_line c.z (Manifold.Collars.SquareCoordinates.ofDisk.f
      z).2

lemma chartCover_pins (ok : p.Compatible) (holds : D.CoversFeet p) (i : F.Port) :
    Pins (block p i) (localY p) (fun ν => D.pick (p.endpoints ν) i) (D.pin p i) where
  sites ν := by
    dsimp only [pick]
    rw [pull_w]
    ext z
    rw [(placeHere _ _).supp_iff, spot_support, ok.sites]
    constructor
    · rintro ⟨x, e⟩
      have hx : (⟨ν, x⟩ : L.All) ∈ block p i := seated p D e.symm
      exact ⟨_, ⟨hx, rfl⟩, (D.slot _).inj ((D.in_place p ok holds hx).trans e)⟩
    · rintro ⟨⟨_, x⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨x, (D.in_place p ok holds hx).symm⟩
  inj ν := by
    rintro ⟨_, x⟩ ⟨hx, rfl⟩ ⟨_, y⟩ ⟨hy, rfl⟩ h
    have e₁ := D.in_place p ok holds hx
    rw [h, D.in_place p ok holds hy] at e₁
    exact congrArg _ (ok.inj _ e₁.symm)
  level x hx := by
    apply (mul_eq_zero.mp ?_).resolve_left
      (D.crop i).z.property.1.ne'
    rw [←crop_z, D.in_slot p ok holds hx]
    rfl
  order x hx v hv h := by
    have k := mul_lt_mul_of_pos_left h (D.crop i).y.property.1
    rw [←crop_y, ←crop_y, D.in_slot p ok holds hx, D.in_slot p ok holds hv] at k
    exact k
  blackboardFramed := by
    rintro ⟨ν, x⟩ hx
    dsimp only [pick]
    rw [pull_w]
    let z := D.pin p i ⟨ν, x⟩
    have k :=
      ((placeHere (Manifold.Collars.SquareCoordinates.scales (D.crop i)) z).smoothAt.pullFrame_comp
      (placeHere (F.slot i) _).smoothAt (p.endpoints ν).w).symm
    change pullFrame Manifold.Collars.planeDisk.toOpenManifold (D.slot i).f _ _ = _ at k
    rw [k]
    apply (crop_blackboardFramed ..).mpr
    unfold z; rw [D.in_slot p ok holds hx]
    cases (show p.port ν x = i from hx)
    exact ⟨ok.bb ν x, ok.bit ν x⟩

end ChartCover

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function Set Filter Manifold.Gluing Manifold.Cutting
open Skein Manifold.Collars.InteriorCuts Skein.TangleCategory Skein.FramedFamily PageCuts
open Manifold.SupportedIsotopy (axes)
open scoped Classical

abbrev Drawing (P : Manifold.Collars.OrientedManifold 2) := Frame (slab P).toOpenManifold

structure PlanarProjection (v : Drawing Manifold.Collars.planeDisk) : Prop where
  clear : InjOn xy (TangleCategory.support v)
  frameNormal : ∀ x ∈ TangleCategory.support v, 0 < v x zaxis 0 ∧ v x zaxis 1 = 0

def ZeroLevel (v : Drawing Manifold.Collars.planeDisk) : Prop :=
  ∀ x ∈ TangleCategory.support v, (axes x.1.val).2 = 0

lemma zero_clear {v : Drawing Manifold.Collars.planeDisk} (h : ZeroLevel v) :
    InjOn xy (TangleCategory.support v) :=
  fun _ hx _ hy e =>
    Prod.ext (Subtype.ext (axes.injective (Prod.ext (congrArg Prod.snd e)
      ((h _ hx).trans (h _ hy).symm)))) (Subtype.ext (congrArg Prod.fst e))

section
variable {L : EndpointPairings}

def tip (z : L.All → Manifold.Collars.planeDisk.X) (east : Bool → Bool) (t : Band)
    (x : L.All) : (slab Manifold.Collars.planeDisk).X :=
  (z x, if east x.1 then t else
     ⟨-t.val,by constructor <;> linarith [t.2.1, t.2.2]⟩)

abbrev SamplesNearEnds (v : Drawing Manifold.Collars.planeDisk) (S : Set L.All)
    (z : L.All → Manifold.Collars.planeDisk.X) (east : Bool → Bool) :=
  ∀ᶠ t in atTop, Sample (TangleCategory.support v) S (tip z east t)

abbrev MatchesNearEnds (v : Drawing Manifold.Collars.planeDisk) (S : Set L.All)
    (z : L.All → Manifold.Collars.planeDisk.X) (east : Bool → Bool)
    (m : Pairing L.All) := ∀ᶠ t in atTop, Matches (TangleCategory.support v) S (tip z east t) m

end

structure TransportsFrame {P Q : Manifold.Collars.OrientedManifold 2} (u : Drawing P)
    (j : Manifold.Collars.OrientedEmbedding P Q) (v : Drawing Q) :
    Prop where
  read : pullFrame _ j.onCylinder.f v = u
  reach : TangleCategory.support v ⊆ range j.onCylinder.f

namespace TransportsFrame
variable {P Q R : Manifold.Collars.OrientedManifold 2} {j : Manifold.Collars.OrientedEmbedding P Q}
  {k : Manifold.Collars.OrientedEmbedding Q R}
    {u : Drawing P} {v : Drawing Q} {w : Drawing R}

lemma iff (h : TransportsFrame u j v) (x) : j.onCylinder.f x ∈ TangleCategory.support v ↔ x ∈ TangleCategory.support u := by
  rw [← h.read]
  exact (placeHere _ _).supp_iff.symm

lemma trans (h : TransportsFrame u j v) (g : TransportsFrame v k w) :
    TransportsFrame u (j.comp k) w where
  read := by
    rw [←h.read, ←g.read]
    exact funext fun x => ((placeHere j.onCylinder x).smoothAt.pullFrame_comp
        (placeHere k.onCylinder _).smoothAt w).symm
  reach _ hx := by
    obtain ⟨y, rfl⟩ := g.reach hx
    obtain ⟨x, rfl⟩ := h.reach ((g.iff y).mp hx)
    exact ⟨_, rfl⟩

end TransportsFrame

variable {L : EndpointPairings} {F : PortSurface}

def RealizesPairing (p : EndpointRows L F) (u : Drawing F.Y) (m : Pairing L.All) :=
  ∀ (a : SinglePortEmbedding F) (v), TransportsFrame u a.plateMap v →
    PlanarProjection v ∧ MatchesNearEnds v univ (placedPoint p a) id m

lemma RealizesPairing.stepUp {A B : SeparatingDiagram L} {c : DiagramEmbedding A B}
    (hc : c.Compatible)
    {u : Drawing A.cutSurface.Y} {v : Drawing B.cutSurface.Y} {m}
    (h : RealizesPairing A.endpoints u m) (g : TransportsFrame u c.port.inc v) :
      RealizesPairing B.endpoints v m := by
  intro a w k
  have e : placedPoint A.endpoints (c.port.seq a) = placedPoint B.endpoints a :=
    funext (by rintro ⟨ν, x⟩; exact congrArg a.plateMap.f (hc.foot ν x))
  rw [←e]
  exact h _ w (g.trans k)

variable (p : EndpointRows L F) {D : ChartCover F} (a : SinglePortEmbedding F)

structure AssemblesFrame (D : ChartCover F) (u : F.Port → Drawing Manifold.Collars.planeDisk)
    (v : Drawing F.Y) :
    Prop where
  read (i) : pullFrame _ (D.slot i).onCylinder.f v = u i
  reach : ∀ y ∈ TangleCategory.support v, ∃ i, y ∈ range (D.slot i).onCylinder.f

namespace AssemblesFrame

def castSlot (D : ChartCover F) (a : SinglePortEmbedding F) (i : F.Port) :
    Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.planeDisk :=
  (D.slot i).comp a.plateMap

variable {a} {u : F.Port → Drawing Manifold.Collars.planeDisk} {v : Drawing F.Y}
  {w : Drawing Manifold.Collars.planeDisk}
    (r : AssemblesFrame D u v) (g : TransportsFrame v a.plateMap w)

include r g

lemma pullback_eq (i) : pullFrame _ (castSlot D a i).onCylinder.f w = u i := by
  rw [←r.read, ←g.read]
  exact funext fun x => ((placeHere (D.slot i).onCylinder x).smoothAt.pullFrame_comp
    (placeHere a.plateMap.onCylinder _).smoothAt w).symm

lemma in_supp (i) (x) : (castSlot D a i).onCylinder.f x ∈ TangleCategory.support w ↔ x ∈ TangleCategory.support (u i) := by
  rw [← r.pullback_eq g]
  exact (placeHere _ _).supp_iff.symm

lemma cover (x) (hx : x ∈ TangleCategory.support w) : ∃ i, x ∈ range (castSlot D a i).onCylinder.f := by
  obtain ⟨y, rfl⟩ := g.reach hx
  obtain ⟨i, z, rfl⟩ := r.reach y ((g.iff _).mp hx)
  exact ⟨i, z, rfl⟩

lemma paste (ok : p.Compatible) (holds : D.CoversFeet p) (t) :
    Paste (TangleCategory.support w) univ (tip (placedPoint p a) id t)
      (fun i => (castSlot D a i).onCylinder.f) (fun i => TangleCategory.support (u i))
      (block p) (fun i => tip (D.pin p i) id t) where
  emb i := Manifold.Collars.OrientedEmbedding.embedding _
  sep := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, k⟩
    have e : (D.slot j).f y.1 = (D.slot i).f x.1 :=
      a.plateMap.inj (congrArg Prod.fst k)
    exact disjoint_left.mp (D.disjointPlacements.disjointImages h) ⟨_, rfl⟩ ⟨_, e⟩
  pull i := Set.ext (r.in_supp g i)
  cover := r.cover g
  feet x := iff_of_true trivial ⟨p.atPort x, rfl⟩
  agrees i := by
    rintro ⟨_, x⟩ hx
    exact Prod.ext (congrArg a.plateMap.f (D.in_place p ok holds hx)) rfl

lemma samplesNearEnds_of_components (ok : p.Compatible) (holds : D.CoversFeet p)
    (h : ∀ i, SamplesNearEnds (u i) (block p i) (D.pin p i) id) :
    SamplesNearEnds w univ (placedPoint p a) id :=
  (eventually_all.mpr h).mono (fun t => (r.paste p g ok holds t).sample)

lemma fixes (ok : p.Compatible) (holds : D.CoversFeet p) {m}
    (h : MatchesNearEnds w univ (placedPoint p a) id m) : Fixed m p.atPort := by
  obtain ⟨t, ht⟩ := h.exists
  exact (r.paste p g ok holds t).ports (fun _ => rfl) ht

lemma level (hu : ∀ i, ZeroLevel (u i)) : ZeroLevel w := by
  intro x hx
  obtain ⟨i, y, rfl⟩ := r.cover g x hx
  change (axes ((pier a i).f _).val).2 = _
  rw [pier_at]
  simp [ChartCover.crop_z, hu i y ((r.in_supp g ..).mp hx)]

omit r g in
lemma derivAt_onCylinder_zaxis (j : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
      Manifold.Collars.planeDisk) (x : (slab Manifold.Collars.planeDisk).X) :
    derivAt _ _ j.onCylinder.f x zaxis = (derivAt _ _ j.f x.1 tangentZ, 0) := by
  change derivAt (Manifold.Collars.planeDisk.toOpenManifold.prod openBand)
    (Manifold.Collars.planeDisk.toOpenManifold.prod openBand)
    (fun x => ((j.f ∘ Prod.fst) x, x.2)) x zaxis = _
  have l := (placeHere j x.1).smoothAt
  erw [(l.comp smoothAt_fst).d_pair smoothAt_snd, l.d_comp smoothAt_fst, d_fst, d_snd]
  rfl

omit r g in
lemma d_cast (i : F.Port) (x : (slab Manifold.Collars.planeDisk).X) :
    derivAt _ _ (castSlot D a i).onCylinder.f x zaxis =
      (1/2 * (D.crop i).z.val) • zaxis := by
  rw [derivAt_onCylinder_zaxis]
  apply Prod.ext
  · apply axes.injective
    change axes (derivAt Manifold.Collars.planeDisk.toOpenManifold
        Manifold.Collars.planeDisk.toOpenManifold
      ((pier a i).f ∘ (Manifold.Collars.SquareCoordinates.scales (D.crop i)).f) x.1 tangentZ) =
      axes ((1/2 * (D.crop i).z.val) • tangentZ)
    rw [(placeHere _ _).smoothAt.d_comp (placeHere _ _).smoothAt, ContinuousLinearMap.comp_apply,
      d_pier, d_crop, map_smul]
    simp [tangentZ]
  · exact (smul_zero _).symm

lemma planarProjection (h : ∀ i, PlanarProjection (u i)) (l : ∀ i, ZeroLevel (u i)) :
    PlanarProjection w where
  clear := zero_clear (r.level g l)
  frameNormal x hx := by
    obtain ⟨i, y, rfl⟩ := r.cover g x hx
    have k := (h i).frameNormal y ((r.in_supp g ..).mp hx)
    erw [← r.pullback_eq g, pullFrame_eq, ContinuousLinearMap.comp_apply, d_cast, map_smul] at k
    have pos : 0 < (1/2 * (D.crop i).z.val) := mul_pos (by norm_num) (D.crop i).z.property.1
    exact ⟨(mul_pos_iff_of_pos_left pos).mp k.1,
      (mul_eq_zero.mp k.2).resolve_left pos.ne'⟩

omit g in
lemma realizesPairing (ok : p.Compatible) (holds : D.CoversFeet p)
    (h : ∀ i, PlanarProjection (u i)) (l : ∀ i, ZeroLevel (u i))
    {m} (k : ∀ i, MatchesNearEnds (u i) (block p i) (D.pin p i) id m) : RealizesPairing p v m :=
  fun _ _ s => ⟨r.planarProjection s h l,
    (eventually_all.mpr k).mono (fun t => (r.paste p s ok holds t).matches_paste)⟩

end AssemblesFrame
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
