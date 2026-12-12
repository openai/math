import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Coordinates

/-!
Changes of coordinates and local rescalings transport compactly supported conormal fields.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace

section pair

variable {n m : ℕ} {M : OpenManifold n} {N : OpenManifold m} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma smooth_vecPair {f : M.X → E × F} {x} :
    SmoothAt M (vec (E × F)) f x ↔ SmoothAt M ((vec E).prod (vec F)) f x := by
  unfold SmoothAt
  change (∀ᶠ y in 𝓝 x,
    @ContMDiffAt _ _ _ _ _ _ _ M.atlas.I _ _ _ _ _ _ _ _
      𝓘(ℝ, E × F) _ _ (chartedSpaceSelf _) ∞ f y) ↔ _
  rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
  rfl

lemma d_vecPair (f : M.X → E × F) x :
    derivAt M (vec (E × F)) f x = derivAt M ((vec E).prod (vec F)) f x := by
  change (@mfderiv _ _ _ _ _ _ _ M.atlas.I _ _ _ _ _ _ _ _
    𝓘(ℝ, E × F) _ _ (chartedSpaceSelf _) f x :
      M.atlas.E →L[ℝ] E × F) = _
  rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
  rfl

def CoordinateChart.insert (p : CoordinateChart M E) (q : CoordinateChart N F) :
    CoordinateChart (M.prod N) (F × E) where
  map z := ((q.map ∘ Prod.snd) z, (p.map ∘ Prod.fst) z)
  tangentEquiv := (p.tangentEquiv.prodCongr q.tangentEquiv).trans (.prodComm _ _ _)
  inj := fun _ _ h => Prod.ext (p.inj (congrArg Prod.snd h)) (q.inj (congrArg Prod.fst h))
  smooth z := smooth_vecPair.mpr (((q.smooth _).comp smoothAt_snd).pair ((p.smooth _).comp smoothAt_fst))
  jet z := by
    rw [d_vecPair,
      ((q.smooth _).comp smoothAt_snd).d_pair ((p.smooth _).comp smoothAt_fst),
      (p.smooth _).d_comp smoothAt_fst, (q.smooth _).d_comp smoothAt_snd,
      p.jet, q.jet, d_fst, d_snd]
    rfl

end pair

def line : CoordinateChart Cylinder.straightR ℝ where
  map := id
  tangentEquiv := .refl _ _
  smooth _ := smoothAt_id
  jet _ := d_id
  inj := injective_id

def band : CoordinateChart openBand ℝ where
  map := Subtype.val
  tangentEquiv := .refl _ _
  smooth x := (Cylinder.band_here x).smoothAt
  jet x := by
    have h : x ∈ Manifold.TangentOrientation.chartDomain openBand.atlas.I x :=
      mem_extChartAt_source _
    have k := (Manifold.TangentOrientation.toChart_eq_mfderiv h).symm
    rw [Manifold.TangentOrientation.toChart, Manifold.TangentOrientation.transition_self] at k
    exact k
  inj := Subtype.val_injective

def unitLine : CoordinateChart openUnitInterval ℝ where
  map := Subtype.val
  tangentEquiv := .refl _ _
  smooth x := (localDiffeoAt_val (A := R) ⟨OpenUnit, (isOpen_Ioo (a := (0 : ℝ)) (b := 1))⟩ x).smoothAt
  jet x := by
    have h : x ∈ Manifold.TangentOrientation.chartDomain openUnitInterval.atlas.I x :=
      mem_extChartAt_source _
    have k := (Manifold.TangentOrientation.toChart_eq_mfderiv h).symm
    rw [Manifold.TangentOrientation.toChart, Manifold.TangentOrientation.transition_self] at k
    exact k
  inj := Subtype.val_injective

def twice : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) (by norm_num))).toContinuousLinearEquiv

def normalize (t : ℝ) : ℝ := twice t - 1

lemma normalize_eq (t) : normalize t = 2*t-1 := rfl

lemma normalize_smooth (x) : SmoothAt (vec ℝ) (vec ℝ) normalize x :=
  (smoothAt_self_iff _ _ _ _).mpr (Eventually.of_forall fun _ =>
    twice.contDiff.contDiffAt.sub contDiffAt_const)

def filmTime : CoordinateChart openUnitInterval ℝ where
  map := normalize ∘ unitLine.map
  tangentEquiv := twice
  smooth _ := (normalize_smooth _).comp (unitLine.smooth _)
  jet _ := by
    rw [(normalize_smooth _).d_comp (unitLine.smooth _), d_self, unitLine.jet]
    unfold normalize
    rw [fderiv_sub_const, twice.hasFDerivAt.fderiv]
    rfl
  inj := fun _ _ h => unitLine.inj (twice.injective (sub_left_injective h))

lemma planeEquiv_smooth (x) :
    SmoothAt (Manifold.Collars.euclidean 2).toOpenManifold (vec TransversePlane)
      TangleCategory.planeEquiv x :=
  (smoothAt_self_iff (show Module.finrank ℝ (Skein.Euclidean 2) = 2 by simp [Skein.Euclidean]) rfl _
      _).mpr
    (Eventually.of_forall fun _ => TangleCategory.planeEquiv.contDiff.contDiffAt)

def diskChart : CoordinateChart Manifold.Collars.planeDisk.toOpenManifold TransversePlane where
  map := TangleCategory.planeEquiv ∘ Subtype.val
  tangentEquiv := TangleCategory.planeEquiv
  inj := plateCoords_open.injective
  smooth x := (planeEquiv_smooth _).comp (plate_here x).smoothAt
  jet x := by
    rw [(planeEquiv_smooth _).d_comp (plate_here x).smoothAt, d_subtypeVal]
    suffices derivAt (Manifold.Collars.euclidean 2).toOpenManifold
        (vec
          TransversePlane) TangleCategory.planeEquiv x.val = TangleCategory.planeEquiv.toContinuousLinearMap by
      rw [this]; rfl
    exact (d_self _ _ _ _).trans TangleCategory.planeEquiv.hasFDerivAt.fderiv

def tangleChart : CoordinateChart (Cylinder.infiniteCylinder Manifold.Collars.planeDisk) Space :=
  diskChart.insert line

def boxChart : CoordinateChart (OAI.Geometry.Skein.TangleCategory.cylinder Manifold.Collars.planeDisk) Space := diskChart.insert band

def movieChart : CoordinateChart filmAmbient.toOpenManifold SpaceTime := boxChart.insert filmTime

def cylinderChart : CoordinateChart filmAmbient.toOpenManifold SpaceTime := boxChart.insert unitLine

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace

variable {n k : ℕ} {M : OpenManifold n} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : CoordinateChart M E}
  {f g : M.X → M.X} {a : RescalingMap E}

lemma CoordinateChart.crop_add (p : CoordinateChart M E) (s t : ConormalField E) :
    p.crop (s+t) = p.crop s + p.crop t := by
  funext x; simp only [Pi.add_apply, CoordinateChart.crop_eq, map_add]

lemma CoordinateChart.crop_sub (p : CoordinateChart M E) (s t : ConormalField E) :
    p.crop (s-t) = p.crop s - p.crop t := by
  funext x; simp only [Pi.sub_apply, CoordinateChart.crop_eq, map_sub]

structure LocalRescaling (p : CoordinateChart M E) (f : M.X → M.X) (a : RescalingMap E) : Prop where
  inj : Injective a.read
  left (x) : a.read (p.map (f x)) = p.map x

lemma raw_send (a : RescalingMap E) (s : ConormalField E) :
    raw (a.send s) = TangleCategory.pullFrame (vec E) (B := vec E) a.read (raw s) := by

  funext x
  rw [pullFrame_eq, d_self, (a.hasFDerivAt x).fderiv]
  rfl

lemma reader_here (a : RescalingMap E) (x : E) :
    LocalDiffeoAt (vec E) (vec E) a.read x := by
  refine SmoothAt.localDiffeoAt ((smoothAt_self_iff _ _ _ _).mpr
    (.of_forall fun _ => a.smooth.contDiffAt)) ?_
  rw [d_self, (a.hasFDerivAt x).fderiv]
  exact ⟨(LinearMap.injective_iff_surjective).mpr (a.onto x), a.onto x⟩

namespace LocalRescaling

lemma here (h : LocalRescaling p f a) (x) : LocalDiffeoAt M M f x := by
  let w := a.read ∘ p.map
  have i : Injective w := h.inj.comp p.inj
  have e : w (f x) = p.map x := h.left x
  have r : LocalDiffeoAt M (vec E) w (f x) := (reader_here a _).comp (p.here _)
  have k := r.localDiffeoAt_inv
  have m := r.right
  rw [e] at k m
  refine (k.comp (p.here x)).congr ?_
  filter_upwards [(p.smooth x).continuous.eventually m] with y hy
  exact i (hy.trans (h.left y).symm)

lemma back_crop (h : LocalRescaling p f a) (s : ConormalField E) :
    TangleCategory.pullFrame M f (p.crop (a.send s)) = p.crop s := by
  funext x
  unfold CoordinateChart.crop
  rw [raw_send, (h.here x).smoothAt.pullFrame_comp (p.smooth _),
    ((p.smooth _).comp (h.here x).smoothAt).pullFrame_comp (reader_here a _).smoothAt,
    show a.read ∘ (p.map ∘ f) = p.map from funext h.left]

lemma range_of (h : LocalRescaling p f a) {y} (k : a.read (p.map y) ∈ range p.map) :
    y ∈ range f := by
  obtain ⟨x, k⟩ := k
  exact ⟨x, p.inj (h.inj ((h.left x).trans k))⟩

variable {N : OpenManifold k}

lemma up (h : LocalRescaling p f a) (q : CoordinateChart N ℝ) :
    LocalRescaling (p.insert q) (Prod.map f id) a.up :=
  ⟨fun _ _ e => Prod.ext (without_expected_type congrArg Prod.fst e) (h.inj (congrArg Prod.snd e)),
    fun x => Prod.ext rfl (h.left x.1)⟩

end LocalRescaling

section
variable {u v x y z : TangleCategory.Frame M}

/-- Matching under pullback and support in range. -/
structure PushforwardFrame (f : M.X → M.X) (u x : TangleCategory.Frame M) : Prop where
  backEq : TangleCategory.pullFrame M f x = u
  supported : TangleCategory.support x ⊆ range f

structure PushforwardPair (f g : M.X → M.X) (u v z : TangleCategory.Frame M) : Prop where
  pullback_left : TangleCategory.pullFrame M f z = u
  pullback_right : TangleCategory.pullFrame M g z = v
  supported : TangleCategory.support z ⊆ range f ∪ range g

lemma plant_off {S : Set M.X} (h : TangleCategory.support x ⊆ S) {p} (k : p ∉ S) :
    x p = 0 := by_contra fun n => k (h n)

lemma PushforwardFrame.add (h : PushforwardFrame f u x) (k : PushforwardFrame g v y)
    (d : Disjoint (range f) (range g)) :
    PushforwardPair f g u v (x+y) := by
  constructor
  · rw [← h.backEq]
    funext p
    exact pullFrame_mono (by rw [Pi.add_apply,plant_off k.supported
      (disjoint_left.mp d (mem_range_self _)), add_zero])

  · rw [← k.backEq]
    funext p
    exact pullFrame_mono (by rw [Pi.add_apply,plant_off h.supported
      (disjoint_left.mp d.symm (mem_range_self _)), zero_add])
  · exact fun p hp => by_contra fun m => hp (by
      obtain ⟨i, j⟩ := not_or.mp m
      rw [Pi.add_apply, plant_off h.supported i, plant_off k.supported j, zero_add])

private lemma on_slot (k : ∀ p, LocalDiffeoAt M M f p)
    (e : TangleCategory.pullFrame M f x = TangleCategory.pullFrame M f y) :
    EqOn x y (range f) := by
  rintro _ ⟨p, rfl⟩
  exact (k p).cancel.mp (congrFun e p)

private lemma ext_on_support {S : Set M.X} (h : TangleCategory.support x ⊆ S)
    (k : TangleCategory.support y ⊆ S)
    (e : EqOn x y S) : x = y :=
  funext fun p => if m : p ∈ S then e m else
    (plant_off h m).trans (plant_off k m).symm

lemma PushforwardFrame.unique (h : PushforwardFrame f u x) (k : PushforwardFrame f u y)
    (wf : ∀ p, LocalDiffeoAt M M f p) : x = y :=
  ext_on_support h.supported k.supported (on_slot wf (h.backEq.trans k.backEq.symm))

lemma PushforwardPair.unique (h : PushforwardPair f g u v x) (k : PushforwardPair f g u v y)
    (wf : ∀ p, LocalDiffeoAt M M f p) (wg : ∀ p, LocalDiffeoAt M M g p) : x = y :=
  ext_on_support h.supported k.supported
    ((on_slot wf (h.pullback_left.trans k.pullback_left.symm)).union
        (on_slot wg (h.pullback_right.trans k.pullback_right.symm)))

end

lemma LocalRescaling.pushforwardFrame (h : LocalRescaling p f a) {s : ConormalField E}
    (m : MovieMap.support s ⊆ range p.map) :
    PushforwardFrame f (p.crop s) (p.crop (a.send s)) where
  backEq := h.back_crop s
  supported := fun y hy =>
    h.range_of (m (a.support_send.mp ((p.crop_mark _ y).mp hy)))

lemma LocalRescaling.pushforwardFrame_up {N : OpenManifold k} (h : LocalRescaling p f a)
    (q : CoordinateChart N ℝ) {s : ConormalField (ℝ × E)}
    (m : MapsTo Prod.snd (MovieMap.support s) (range p.map)) :
    PushforwardFrame (Prod.map f id) ((p.insert q).crop s) ((p.insert q).crop (a.up.send s)) where
  backEq := (h.up q).back_crop s
  supported := by
    rintro ⟨x, t⟩ hx
    obtain ⟨y, e⟩ := h.range_of
      (m (a.up.support_send.mp (((p.insert q).crop_mark _ _).mp hx)))
    exact ⟨(y, t), Prod.ext e rfl⟩

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
