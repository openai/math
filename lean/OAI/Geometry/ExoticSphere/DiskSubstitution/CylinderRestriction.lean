import OAI.Geometry.ExoticSphere.DiskSubstitution.IntervalCuts

/-!
Restricting a scaled cylinder to a smaller interval gives compatible disk charts and boundary data.
-/

/-! ## Y cylinders -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

/-- Disk point at level zero. -/
def low (t : ℝ) : Skein.Euclidean 2 := zip2 (t, 0)

/-- Extend scale of y-axis to disk scale. -/
def extendScale (g : Homothety ℝ) : Homothety (Skein.Euclidean 2) := ⟨low g.c, g.r, g.pos⟩

lemma norm_low (t) : ‖low t‖ = |t| := Boundary.norm_tip t

section

variable (g : Homothety ℝ)

lemma extendScale_zip (y z) :
    (extendScale g).f (zip2 (y, z)) = zip2 (g.f y, g.r*z) := by
  refine ((map_add zip2 (g.c, 0) (g.r • (y, z))).trans (by
    rw [map_smul]; rfl)).symm.trans ?_
  exact congrArg _ (Prod.ext rfl (zero_add _))

lemma extendScale_low (y) : (extendScale g).f (low y) = low (g.f y) := by
  rw [low, extendScale_zip, mul_zero]; rfl

lemma extendScale_core_low (y) : low y ∈ (extendScale g).openBall ↔ y ∈ g.openBall := by
  obtain ⟨y, rfl⟩ : ∃ t, g.f t = y := ⟨_, g.f_inv _⟩
  rw [← extendScale_low, Homothety.openBall_f, Homothety.openBall_f, norm_low, Real.norm_eq_abs]

lemma extendScale_pos :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
      (Manifold.Collars.euclidean 2).orientation (extendScale g).f := by
  apply positive_zip2.of_comp_right zip2.surjective
  have a :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation g.f :=
    Manifold.Orientation.positive_real (contDiff_const.add (contDiff_const.mul contDiff_id)) (fun x => by
      change 0 < deriv (fun y => g.c + g.r * y) x; simpa using g.pos)
  have b :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (g.r * ·) :=
    Manifold.Orientation.positive_real (contDiff_const.mul contDiff_id) (fun x => by simpa using g.pos)
  rw [show (extendScale g).f ∘ zip2 = zip2 ∘ Prod.map g.f (g.r * ·)
    from funext fun _ => extendScale_zip ..]
  exact (a.prod b).neg.comp positive_zip2

lemma extendScale_smooth (x) :
    SmoothAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) (extendScale g).f x :=
  LocalDiffeoAt.smoothAt ((extendScale_pos g).regular x)

lemma extendScale_d (x v) :
    derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) (extendScale g).f x v =
      g.r • v :=
  DFunLike.congr_fun ((d_self (TangleCategory.Euclidean 2).atlas.dim
        (TangleCategory.Euclidean 2).atlas.dim (extendScale g).f x).trans
    (((hasFDerivAt_id x).const_smul g.r).const_add (low g.c)).fderiv) v

/-- Compress disk cylinder. -/
def rescaleTransverse (g : Homothety ℝ) (x : Solid) : Solid :=
  ((axisCoord x, g.f x.1.2), g.r*x.2)

lemma rescaleTransverse_yz (x) :
    normalCoords (rescaleTransverse g x) = (extendScale g).f (normalCoords x) :=
  (extendScale_zip ..).symm

lemma rescaleTransverse_mul (h) (x) :
    rescaleTransverse (g*h) x = rescaleTransverse g (rescaleTransverse h x) :=
  Prod.ext (Prod.ext rfl (Homothety.mul_f ..)) (mul_assoc ..)

lemma rescaleTransverse_one (x) : rescaleTransverse 1 x = x :=
  Prod.ext (Prod.ext rfl (Homothety.one_f ..)) (one_mul ..)

lemma rescaleTransverse_inv (x) : rescaleTransverse g (rescaleTransverse g⁻¹ x) = x := by
  rw [← rescaleTransverse_mul, mul_inv_cancel, rescaleTransverse_one]

lemma inv_rescaleTransverse (x) : rescaleTransverse g⁻¹ (rescaleTransverse g x) = x := by
  rw [← rescaleTransverse_mul, inv_mul_cancel, rescaleTransverse_one]

lemma rescaleTransverse_pos :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation
      (rescaleTransverse g) := by
  apply positive_axisCoord.of_comp_left splitCoords.injective
  have e : (fun p => (normalCoords p, axisCoord p)) ∘ rescaleTransverse g =
      Prod.map (extendScale g).f id ∘ (fun p => (normalCoords p, axisCoord p)) :=
    funext fun x => Prod.ext (rescaleTransverse_yz g x) rfl
  erw [e]
  exact positive_axisCoord.comp ((extendScale_pos g).prod
      (Manifold.Orientation.PreservesOrientation.identity _))

lemma rescaleTransverse_smooth (x) : SmoothAt ambientSpace ambientSpace (rescaleTransverse g) x :=
  LocalDiffeoAt.smoothAt ((rescaleTransverse_pos g).regular x)

lemma rescaleTransverse_upward (x) :
    derivAt ambientSpace ambientSpace (rescaleTransverse g) x vertical = g.r • vertical := by
  apply splitCoords.injective
  apply Prod.ext
  · have e :=
      DFunLike.congr_fun ((smoothAt_normalCoords _).d_comp (rescaleTransverse_smooth g x)) vertical
    erw [show normalCoords ∘ rescaleTransverse g = (extendScale g).f ∘ normalCoords from funext
        (rescaleTransverse_yz g),
      (extendScale_smooth g _).d_comp (smoothAt_normalCoords x), ContinuousLinearMap.comp_apply,
      extendScale_d, d_normalCoords, ContinuousLinearMap.comp_apply, d_normalCoords] at e
    exact e.symm.trans (map_smul zip2 _ _).symm
  · have e :=
      DFunLike.congr_fun ((smoothAt_axisCoord _).d_comp (rescaleTransverse_smooth g x)) vertical
    erw [show axisCoord ∘ rescaleTransverse g = axisCoord from rfl, d_axisCoord,
      ContinuousLinearMap.comp_apply, d_axisCoord] at e
    exact e.symm.trans (mul_zero g.r).symm

end

abbrev diskOfInterval (g : CylinderReparam.Interval) : LittleDisk (Skein.Euclidean 2) :=
  ⟨extendScale g.toHomothety, (norm_low g.c).symm ▸ g.bound⟩

abbrev stripEmbedding (g : CylinderReparam.Interval) : Inset :=
  ⟨rescaleTransverse g.toHomothety, fun _ _ => (rescaleTransverse_pos _).pointwise _,
    (LeftInverse.injective (inv_rescaleTransverse g.toHomothety)).injOn⟩

section
variable (g : CylinderReparam.Interval)

lemma stripEmbedding_body (x) :
    normalCoords ((stripEmbedding g).f x) ∈ (diskOfInterval g).closedBall ↔ ‖normalCoords x‖ ≤
      1 := by
  rw [rescaleTransverse_yz]
  exact Homothety.closedBall_f ..

lemma stripEmbedding_core (x) :
    normalCoords ((stripEmbedding g).f x) ∈ (diskOfInterval g).openBall ↔ ‖normalCoords x‖ <
      1 := by
  rw [rescaleTransverse_yz]
  exact Homothety.openBall_f ..

lemma stripEmbedding_maps : MapsTo (stripEmbedding g).f barrel barrel :=
  fun _ m => ⟨m.1, (diskOfInterval g).fits_closedBall ((stripEmbedding_body ..).mpr m.2)⟩

lemma stripEmbedding_inside : MapsTo (stripEmbedding g).f bore bore :=
  fun _ m => ⟨m.1, (diskOfInterval g).fits_openBall ((stripEmbedding_core ..).mpr m.2)⟩

lemma stripEmbedding_area :
    (stripEmbedding g).area = barrel ∩ normalCoords ⁻¹' (diskOfInterval g).closedBall := by
  apply Subset.antisymm
  · rintro _ ⟨_, m, rfl⟩; exact ⟨stripEmbedding_maps g m, (stripEmbedding_body ..).mpr m.2⟩
  · rintro x ⟨b, n⟩
    exact ⟨rescaleTransverse g.toHomothety⁻¹ x, ⟨b.1, (stripEmbedding_body g _).mp (by
      erw [show (stripEmbedding g).f (rescaleTransverse g.toHomothety⁻¹ x) = x from rescaleTransverse_inv ..]; exact n)⟩, rescaleTransverse_inv ..⟩

lemma stripEmbedding_slot :
    (stripEmbedding g).slot = bore ∩ normalCoords ⁻¹' (diskOfInterval g).openBall := by
  apply Subset.antisymm
  · rintro _ ⟨_, m, rfl⟩; exact ⟨stripEmbedding_inside g m, (stripEmbedding_core ..).mpr m.2⟩
  · rintro x ⟨b, n⟩
    exact ⟨rescaleTransverse g.toHomothety⁻¹ x, ⟨b.1, (stripEmbedding_core g _).mp (by
      erw [show (stripEmbedding g).f (rescaleTransverse g.toHomothety⁻¹ x) = x from rescaleTransverse_inv ..]; exact n)⟩, rescaleTransverse_inv ..⟩

lemma stripEmbedding_preservesPlane : PreservesPlane (stripEmbedding g) where
  clear x _ e := ⟨mul_eq_zero.mpr (.inr e), _, g.pos, rescaleTransverse_upward _ x⟩
  pull _ _ e := (mul_eq_zero.mp e).resolve_left g.pos.ne'

def diskEmbedding :
    Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.planeDisk where
  f x := ⟨(diskOfInterval g).f x.val, plate_iff.mpr ((diskOfInterval g).fits_openBall
    (((diskOfInterval g).openBall_f _).mpr (plate_iff.mp x.property)))⟩
  preservesOrientation := positive_plate.of_comp_left Subtype.val_injective
    (positive_plate.comp (extendScale_pos g.toHomothety))
  inj := fun _ _ e => Subtype.ext ((diskOfInterval g).inj (congrArg Subtype.val e))

lemma diskEmbedding_core (x) : ((diskEmbedding g).f x).val ∈ (diskOfInterval g).openBall :=
  ((diskOfInterval g).openBall_f _).mpr (plate_iff.mp x.property)

lemma diskEmbedding_rect : SignedDisk.IsAffineDisk (diskEmbedding g) :=
  ⟨_, _, g.pos, fun _ => rfl⟩

lemma diskEmbedding_stripEmbedding (x : Manifold.Collars.DiskPoint × Band) :
    chamberCoords (Prod.map (diskEmbedding g).f id x) = (stripEmbedding g).f (chamberCoords x) := by
  apply splitCoords.injective
  refine Prod.ext ?_ rfl
  change normalCoords _ = normalCoords _
  rw [yz_chamberCoords, rescaleTransverse_yz, yz_chamberCoords]
  rfl

lemma diskEmbedding_d (x v) :
    derivAt Manifold.Collars.planeDisk.toOpenManifold Manifold.Collars.planeDisk.toOpenManifold
      (diskEmbedding g).f x v = g.r • v := by
  let s := LocalDiffeoAt.smoothAt ((diskEmbedding g).preservesOrientation.regular x)
  have e := DFunLike.congr_fun ((LocalDiffeoAt.smoothAt (positive_plate.regular _)).d_comp s) v
  erw [show Subtype.val ∘ (diskEmbedding g).f = (extendScale g.toHomothety).f ∘
      Subtype.val from rfl,
    (extendScale_smooth _ _).d_comp (LocalDiffeoAt.smoothAt (positive_plate.regular x)),
    d_plate, d_plate, ContinuousLinearMap.comp_apply, extendScale_d] at e
  exact e.symm

end

lemma extendScale_body_band (g : CylinderReparam.Interval) {v}
    (m : v ∈ (diskOfInterval g).closedBall) :
    v 0 ∈ Icc g.lo g.hi := by
  rw [← g.closedBall_real, g.mem_closedBall]
  exact (PiLp.norm_apply_le _ _).trans (((diskOfInterval g).mem_closedBall _).mp m)

lemma extendScale_core_band (g : CylinderReparam.Interval) {v}
    (m : v ∈ (diskOfInterval g).openBall) :
    v 0 ∈ Ioo g.lo g.hi := by
  rw [← g.openBall_real, g.mem_openBall]
  exact (PiLp.norm_apply_le _ _).trans_lt (((diskOfInterval g).mem_openBall _).mp m)

abbrev slotEmbedding (g : OrderedPair) (i : Bool) := stripEmbedding (stackingIntervals g i)

lemma core_sub_body (g : CylinderReparam.Interval) :
    (diskOfInterval g).openBall ⊆ (diskOfInterval g).closedBall :=
  fun _ h => (Homothety.mem_closedBall ..).mpr ((Homothety.mem_openBall ..).mp h).le

namespace CylinderSplits

variable (g : OrderedPair)

abbrev slotCore (i : Bool) := (diskOfInterval (stackingIntervals g i)).openBall

abbrev slotCores := ⋃ i, slotCore g i

abbrev place (i : Bool) := diskEmbedding (stackingIntervals g i)

lemma disjoint_ranges :
    Pairwise fun i j => Disjoint (diskOfInterval (stackingIntervals g i)).closedBall (slotCore g j) := by
  rintro (_|_) (_|_) n <;> try exact (n rfl).elim
  · exact disjoint_left.mpr fun _ m k => (extendScale_core_band _ k).1.not_ge
      ((extendScale_body_band _ m).2.trans g.le)
  · exact disjoint_left.mpr fun _ m k => (extendScale_core_band _ k).2.not_ge
      (g.le.trans (extendScale_body_band _ m).1)

lemma disjoint : Pairwise fun i j => Disjoint (slotCore g i) (slotCore g j) :=
  fun _ _ e => (disjoint_ranges g e).mono_left (core_sub_body _)

lemma disjoint_slots :
    Pairwise fun i j => Disjoint (slotEmbedding g i).area (slotEmbedding g j).slot := by
  intro i j e
  rw [stripEmbedding_area, stripEmbedding_slot]
  exact disjoint_left.mpr fun _ m k => disjoint_left.mp (disjoint_ranges g e) m.2 k.2

lemma only {i v} (m : v ∈ (diskOfInterval (stackingIntervals g i)).closedBall) (k : v ∈ slotCores g) :
    v ∈ slotCore g i := by
  obtain ⟨j, s⟩ := mem_iUnion.mp k
  by_cases e : i = j
  · exact e ▸ s
  exact (disjoint_left.mp (disjoint_ranges g e) m s).elim

lemma range (i) (x : Manifold.Collars.DiskPoint) :
    x ∈ Set.range (place g i).f ↔ x.val ∈ slotCore g i := by
  constructor
  · rintro ⟨_, rfl⟩; exact diskEmbedding_core ..
  · intro m
    exact ⟨⟨_, plate_iff.mpr m⟩, Subtype.ext (Homothety.f_inv
          (diskOfInterval (stackingIntervals g i)).toHomothety x.val)⟩

lemma order {v w} (m : v ∈ slotCore g false) (k : w ∈ slotCore g true) :
    v 0 < w 0 :=
  (extendScale_core_band _ m).2.trans (g.le.trans_lt (extendScale_core_band _ k).1)

def axis : SignedDisk.OrderedPair where
  l := place g false
  r := place g true
  order _ _ := order g (diskEmbedding_core ..) (diskEmbedding_core ..)
  disjointRanges := disjoint_left.mpr fun _ m k =>
    lt_irrefl _ (order g ((range ..).mp m) ((range ..).mp k))
  lo := diskEmbedding_rect _
  hi := diskEmbedding_rect _

end CylinderSplits
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.TangleCategory Skein.FramedFamily Diagram
open Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Disk.Matching
open LittleDisks Skein.CylinderReparam

lemma port_ext {p q : Ends} (l : p.l = q.l) (r : p.r = q.r) : p = q := by
  cases p; cases q; cases l; cases r; rfl

private lemma ordered_eq {a} (p q : SignedDisk.Ordered a) : p = q := by
  let r := fun x y => SignedDisk.yc x < SignedDisk.yc y
  have : Std.Antisymm r := ⟨fun _ _ h g => False.elim (lt_asymm h g)⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have s (w : SignedDisk.Ordered a) : (List.ofFn w.atIndex).Pairwise r :=
    List.pairwise_ofFn.mpr w.inc
  have e := (s p).eq_of_mem_iff (s q) (fun x =>
    List.mem_ofFn.trans (((p.hits x).symm.trans (q.hits x)).trans List.mem_ofFn.symm))
  have d : p.n = q.n := by simpa using congrArg List.length e
  cases p; cases q; cases d
  cases List.ofFn_inj.mp e
  rfl

private lemma keys_eq {a b : SignedDisk.OrderedConfig} (h : a.config = b.config) : a = b := by
  cases a; cases b; cases h; exact congrArg _ (ordered_eq ..)

lemma mouth_ext {a b : Disk.Barrel.Boundary} (h : a.config.w = b.config.w) : a = b := by
  have e := keys_eq (a := a.toOrderedConfig) (b := b.toOrderedConfig) (spot_ext h)
  cases a; cases b; cases e; rfl

abbrev verticalCoord (x : Manifold.Collars.DiskPoint) := x.val 1

def PlanarFrame (w : Frame Manifold.Collars.planeDisk.toOpenManifold) : Prop :=
  ∀ x ∈ TangleCategory.support w, verticalCoord x = 0 ∧
    0 < (w x SignedDisk.vertical) 0 ∧ (w x SignedDisk.vertical) 1 = 0

lemma planarFrame (a : Disk.Barrel.Boundary) : PlanarFrame a.config.w := by
  intro x m
  have n : x ∈ a.config.sites := (spot_support _).subset m
  rw [FramedPoints.w, dite_eq_left n]
  exact ⟨a.level x n, a.ord.positiveFraming x n⟩

lemma mouth_of {w : Frame Manifold.Collars.planeDisk.toOpenManifold}
    (nice : ∀ x, RegularFrameAt Manifold.Collars.planeDisk.toOpenManifold w x)
      (compact : IsCompact (TangleCategory.support w))
    (h : PlanarFrame w) : ∃ a : Disk.Barrel.Boundary, a.config.w = w := by
  obtain ⟨p, rfl⟩ := mk_spot nice compact
  have level x (m : x ∈ p.sites) : verticalCoord x = 0 :=
    (h x ((spot_support p).symm ▸ m)).1
  let s := p.sites.image SignedDisk.yc
  let e := s.orderIsoOfFin rfl
  choose f g v using fun i => Finset.mem_image.mp (e i).property
  refine ⟨⟨⟨p, ⟨_, f, ?_, ?_, ?_⟩⟩, level⟩, rfl⟩
  · intro x
    refine ⟨fun m => ?_, by rintro ⟨i, rfl⟩; exact g i⟩
    obtain ⟨i, d⟩ := e.surjective ⟨SignedDisk.yc x, Finset.mem_image.mpr ⟨_, m, rfl⟩⟩
    have a := (v i).trans (congrArg Subtype.val d)
    refine ⟨i, Subtype.ext ?_⟩
    ext j; fin_cases j
    · exact a
    · exact (level _ (g i)).trans (level _ m).symm
  · intro i j lt
    change SignedDisk.yc (f i) < SignedDisk.yc (f j)
    exact (v i).trans_lt ((v j).symm ▸ (e.strictMono lt : (e i).val < (e j).val))
  · intro x m
    have d := (h x ((spot_support p).symm ▸ m)).2
    rw [FramedPoints.w, dite_eq_left m] at d
    exact d

section
variable (g : CylinderReparam.Interval) (a : Disk.Barrel.Boundary)

lemma diskEmbedding_val (x) :
    ∃ y z, x.val = zip2 (y, z) ∧
      ((diskEmbedding g).f x).val = zip2 (g.f y, g.r*z) := by
  refine ⟨_, _, (zip2_eta _).symm, ?_⟩
  exact ((extendScale_zip g.toHomothety ..).symm.trans
    (congrArg (extendScale g.toHomothety).f (zip2_eta x.val))).symm

lemma diskEmbedding_y (x) : SignedDisk.yc ((diskEmbedding g).f x) = g.f (SignedDisk.yc x) := by
  obtain ⟨_, _, p, q⟩ := diskEmbedding_val g x
  rw [SignedDisk.yc, q, SignedDisk.yc, p, zip2_fst, zip2_fst]

lemma diskEmbedding_z (x) : verticalCoord ((diskEmbedding g).f x) = 0 ↔ verticalCoord x = 0 := by
  obtain ⟨_, _, p, q⟩ := diskEmbedding_val g x
  unfold verticalCoord
  rw [q, p, zip2_snd, zip2_snd, mul_eq_zero, or_iff_right g.pos.ne']

lemma restrictMouth_exists :
    ∃ b : Disk.Barrel.Boundary, b.config.w = pullFrame _ (diskEmbedding g).f a.config.w := by
  have k : ∀ x, LocalDiffeoAt _ _ (diskEmbedding g).f x :=
    (diskEmbedding g).preservesOrientation.regular
  apply mouth_of
  · intro x
    exact (regularFrameAt_spot ..).pull_submersion (k x).smoothAt (k x).bij.surjective
  · exact ((a.config.sites.finite_toSet.preimage (diskEmbedding g).inj.injOn).subset
      (fun x m => (spot_support _).subset ((k x).supp_iff.mp m))).isCompact
  · intro x m
    obtain ⟨z, p, e⟩ := planarFrame a _ ((k x).supp_iff.mp m)
    refine ⟨(diskEmbedding_z ..).mp z, ?_⟩
    erw [pullFrame, ContinuousLinearMap.comp_apply, diskEmbedding_d, map_smul]
    exact ⟨mul_pos g.pos p, (congrArg (g.r * ·) e).trans (mul_zero _)⟩

def restrictMouth (g : CylinderReparam.Interval) (a : Disk.Barrel.Boundary) :=
  (restrictMouth_exists g a).choose

lemma restrictMouth_eq :
    (restrictMouth g a).config.w = pullFrame _ (diskEmbedding g).f a.config.w :=
  (restrictMouth_exists g a).choose_spec

lemma restrictMouth_sites (x) :
    x ∈ (restrictMouth g a).config.sites ↔ (diskEmbedding g).f x ∈ a.config.sites := by
  rw [← Finset.mem_coe, ← Finset.mem_coe, ← spot_support, ← spot_support, restrictMouth_eq]
  exact LocalDiffeoAt.supp_iff ((diskEmbedding g).preservesOrientation.regular x)

lemma restrictMouth_foot {v : Skein.Euclidean 2} (m : ‖v‖ < 1) :
    pullFrame (TangleCategory.Euclidean 2) (extendScale g.toHomothety).f a.pointFrame v =
      (restrictMouth g a).pointFrame v := by
  let x : Manifold.Collars.DiskPoint := ⟨v, plate_iff.mpr m⟩
  apply (LocalDiffeoAt.cancel (positive_plate.regular x)).mp
  have e :=
    (LocalDiffeoAt.smoothAt (positive_plate.regular x)).pullFrame_comp
      (extendScale_smooth g.toHomothety _) a.pointFrame
  have d :=
    (LocalDiffeoAt.smoothAt ((diskEmbedding g).preservesOrientation.regular x)).pullFrame_comp
    (LocalDiffeoAt.smoothAt (positive_plate.regular _)) a.pointFrame
  erw [e, show (extendScale g.toHomothety).f ∘ Subtype.val = Subtype.val ∘
      (diskEmbedding g).f from rfl,
    ← d, Boundary.back_pointFrame, Boundary.back_pointFrame, restrictMouth_eq]

lemma restrictMouth_line {x} (m : ‖normalCoords x‖ < 1) :
    (stripEmbedding g).read a.line =ᶠ[𝓝 x] (restrictMouth g a).line := by
  filter_upwards [continuous_normalCoords.norm.continuousAt (gt_mem_nhds m)] with y n
  refine ((rescaleTransverse_smooth _ _).pullFrame_comp (smoothAt_normalCoords _)
      a.pointFrame).trans ?_
  rw [show normalCoords ∘ rescaleTransverse g.toHomothety = (extendScale g.toHomothety).f ∘
      normalCoords
    from funext (rescaleTransverse_yz _)]
  exact (((smoothAt_normalCoords _).pullFrame_comp (extendScale_smooth _ _)
        a.pointFrame).symm).trans
    (pullFrame_mono (restrictMouth_foot g a n))

end

abbrev restrictPort (g : CylinderReparam.Interval) (q : Ends) : Ends :=
  ⟨restrictMouth g q.l, restrictMouth g q.r⟩

lemma restrictPort_side (g : CylinderReparam.Interval) (q : Ends) (s) :
    (restrictPort g q).side s = restrictMouth g (q.side s) := by cases s <;> rfl

namespace CylinderSplits

variable (g : OrderedPair) (a : Disk.Barrel.Boundary)

def EndpointsInSlots (g : OrderedPair) (a : Disk.Barrel.Boundary) : Prop :=
  ∀ x ∈ a.config.sites, x.val ∈ slotCores g

private lemma vacant (r : EndpointsInSlots g a) {x : Manifold.Collars.DiskPoint}
    (m : x.val ∉ slotCores g) :
    a.config.w x = 0 :=
  by_contra fun n => m (r x ((spot_support a.config).subset n))

variable {g a}

lemma EndpointsInSlots.unique {b : Disk.Barrel.Boundary} (r : EndpointsInSlots g a)
    (s : EndpointsInSlots g b)
    (e : ∀ i, restrictMouth (stackingIntervals g i) a = restrictMouth (stackingIntervals g i) b) : a = b := by
  apply mouth_ext
  funext x
  by_cases m : x.val ∈ slotCores g
  · obtain ⟨i, t⟩ := mem_iUnion.mp m
    obtain ⟨y, rfl⟩ := (range g i x).mpr t
    apply (LocalDiffeoAt.cancel ((place g i).preservesOrientation.regular y)).mp
    erw [← restrictMouth_eq, ← restrictMouth_eq, e]
  · exact (vacant _ _ r m).trans (vacant _ _ s m).symm

variable {b : Bool → Disk.Barrel.Boundary}

lemma EndpointsInSlots.endpoints_eq (r : EndpointsInSlots g a)
    (e : ∀ i, restrictMouth (stackingIntervals g i) a = b i) :
    List.ofFn a.point =
      List.ofFn ((place g false).f ∘ (b false).point) ++
      List.ofFn ((place g true).f ∘ (b true).point) := by
  let s := fun x y => SignedDisk.yc x < SignedDisk.yc y
  have : Std.Antisymm s := ⟨fun _ _ h g => False.elim (lt_asymm h g)⟩
  have : Std.Irrefl s := ⟨fun _ => lt_irrefl _⟩
  have k (i) :
      (List.ofFn ((place g i).f ∘ (b i).point)).Pairwise s := by
    rw [List.pairwise_ofFn]
    intro j l h
    unfold s
    simp only [comp_apply, place, diskEmbedding_y]
    exact (stackingIntervals g i).mono ((b i).y_strict h)
  apply List.Pairwise.eq_of_mem_iff (r := s)
    (List.pairwise_ofFn.mpr a.y_strict)
    (List.pairwise_append.mpr ⟨k _, k _, by
      simp only [List.mem_ofFn]
      rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
      exact order g (diskEmbedding_core ..) (diskEmbedding_core ..)⟩)
  intro x
  rw [List.mem_append, List.mem_ofFn, List.mem_ofFn, List.mem_ofFn,
    ← show x ∈ a.config.sites ↔ (∃ i, a.point i = x) from a.ord.hits x]
  have p i y : y ∈ (b i).config.sites ↔ (place g i).f y ∈ a.config.sites :=
    e i ▸ restrictMouth_sites ..
  constructor
  · intro m
    obtain ⟨i, h⟩ := mem_iUnion.mp (r _ m)
    obtain ⟨y, rfl⟩ := (range g i x).mpr h
    obtain ⟨j, rfl⟩ := ((b i).ord.hits y).mp ((p i y).mpr m)
    cases i
    · exact .inl ⟨j, rfl⟩
    · exact .inr ⟨j, rfl⟩
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact (p false _).mp ((b false).point_site j)
    · exact (p true _).mp ((b true).point_site j)

lemma EndpointsInSlots.seals (r : EndpointsInSlots g a)
    (e : ∀ i, restrictMouth (stackingIntervals g i) a = b i)
    (s : Bool) {α : Type} (f : Solid → α) :
    List.ofFn (fun j => f (a.endpoint s j)) =
      List.ofFn (fun j => f ((slotEmbedding g false).f ((b false).endpoint s j))) ++
      List.ofFn (fun j => f ((slotEmbedding g true).f ((b true).endpoint s j))) := by
  let k :=
    fun x : Manifold.Collars.DiskPoint => (((if s then 1 else -1 : ℝ), SignedDisk.yc x), (0 : ℝ))
  have h := congrArg (List.map (f ∘ k)) (r.endpoints_eq e)
  rw [List.map_append, List.map_ofFn, List.map_ofFn, List.map_ofFn] at h
  have w i : (f ∘ k) ∘ ((place g i).f ∘ (b i).point) =
      fun j => f ((slotEmbedding g i).f ((b i).endpoint s j)) :=
    funext fun _ => congrArg f (Prod.ext (Prod.ext rfl (diskEmbedding_y ..)) (mul_zero _).symm)
  rw [w, w] at h
  exact h

structure SplitsBoundary (g : OrderedPair) (p : Bool → Ends) (q : Ends) : Prop where
  endpointsInSlots (s) : EndpointsInSlots g (q.side s)
  read (i) : restrictPort (stackingIntervals g i) q = p i

namespace SplitsBoundary

variable {p : Bool → Ends} {q : Ends}

lemma side_eq (h : SplitsBoundary g p q) (s i) :
    restrictMouth (stackingIntervals g i) (q.side s) = (p i).side s := by
  rw [← restrictPort_side, h.read]

lemma unique {z} (h : SplitsBoundary g p q) (k : SplitsBoundary g p z) : q = z :=
  port_ext
    ((h.endpointsInSlots false).unique (k.endpointsInSlots false) (fun _ => (h.side_eq ..).trans
          (k.side_eq ..).symm))
    ((h.endpointsInSlots true).unique (k.endpointsInSlots true) (fun _ => (h.side_eq ..).trans
          (k.side_eq ..).symm))

end SplitsBoundary
end CylinderSplits
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
