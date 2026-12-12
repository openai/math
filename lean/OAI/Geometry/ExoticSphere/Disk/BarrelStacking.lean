import OAI.Geometry.ExoticSphere.Disk.BarrelInsertion
import OAI.Geometry.Skein.Cylinder.BasicOperations

/-!
Cutting a stacked tangle at the joining height recovers its two factors.
-/

/-! ## X stacking in barrel coordinates -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve
open Skein.EnhancedSewing Skein.PhasedTangle Barrel
open Skein.Cylinder Skein.CylinderReparam

variable (l m r : Barrel.Boundary)

abbrev bands : Bool → Ends := Bool.rec ⟨l, m⟩ ⟨m, r⟩

abbrev stackingIntervals (g : OrderedPair) : Bool → CylinderReparam.Interval := Cylinder.both g.l g.r

private abbrev rails (i : Bool) : Cylinder.Boundary .bare Manifold.Collars.planeDisk :=
  .bare (bands l m r i).l.config (bands l m r i).r.config

private lemma pile (g : OrderedPair) :
    OrderedStack (rails l m r) (.bare l.config r.config) [false, true] (stackingIntervals g) := by
  rw [show rails l m r = Cylinder.both (rails l m r false) (rails l m r true) by
    funext b; cases b <;> rfl]
  exact OrderedStack.join (a := rails l m r false) (b := rails l m r true) rfl g

def stacking (g : OrderedPair) : Insertion (ports (bands l m r)) (Ends.mk l r).sig :=
  (pile l m r g).op

lemma stacking_aim (g : OrderedPair) (i) :
    ((stacking l m r g).placements i).f = Prod.map id (stackingIntervals g i).bandMap := rfl

lemma stacking_family {k : ℕ} {P : OpenManifold k} {s : Set P.X} {g : P.X → OrderedPair}
    (h : OrderedPair.Family P s g) : InsertionFamilyOn P s (fun p => stacking l m r (g p)) :=
  OrderedStack.op_family (fun p => pile l m r (g p))
    (fun _ => ⟨.const _, .const _⟩) ⟨.const _, .const _⟩
    (fun | false => h.l | true => h.r)

lemma stacking_slide (g h : OrderedPair) :
    InsertionFamily R (s := unitInterval) (fun t => stacking l m r (g.slide h t.val)) :=
  (stacking_family l m r (g.slide_family h)).family

lemma stacking_gap (g : OrderedPair) {x : Manifold.Collars.DiskPoint × Band}
    (u : g.l.hi ≤ x.2.val) (v : x.2.val ≤ g.r.lo) (a) :
    ((stacking l m r g).insertRaw a).w x = cut m.line x := by
  rw [cut, m.line_back]
  exact (pile l m r g).gap_raw (s := [false]) (t := [true]) rfl (p := unphasedBoundary m.config)
    ⟨rfl, rfl⟩ (by simpa only [List.mem_singleton, forall_eq, stackingIntervals, Cylinder.both] using u)
      (by simpa only [List.mem_singleton, forall_eq, stackingIntervals, Cylinder.both] using v) a

lemma stacking_left (g : OrderedPair) {x : Manifold.Collars.DiskPoint × Band} (u : x.2.val ≤ g.l.lo)
    (a) :
    ((stacking l m r g).insertRaw a).w x = cut l.line x := by
  rw [cut, l.line_back]
  refine (pile l m r g).gap_raw (s := []) (t := [false, true]) rfl (p := unphasedBoundary l.config)
    rfl (by simp) ?_ a
  rintro (_|_) _
  · exact u
  · exact (u.trans g.l.lo_lt_hi.le).trans g.le

lemma stacking_right (g : OrderedPair) {x : Manifold.Collars.DiskPoint × Band}
    (u : g.r.hi ≤ x.2.val) (a) :
    ((stacking l m r g).insertRaw a).w x = cut r.line x := by
  rw [cut, r.line_back]
  refine (pile l m r g).gap_raw (s := [false, true]) (t := []) rfl (p := unphasedBoundary r.config)
    ⟨rfl, rfl, rfl⟩ ?_ (by simp) a
  rintro (_|_) _
  · exact g.le.trans (g.r.lo_lt_hi.le.trans u)
  · exact u

lemma stacking_half_across (a : ∀ i, Undecorated (ports (bands l m r) i)) :
    Stacked (p := l.config) (q := m.config) (r := r.config)
      (a false) (a true) ((stacking l m r .half).insertRaw a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← half_l_endpoint]
    exact (stacking l m r .half).pull_insertRaw a false
  · rw [← half_r_endpoint]
    exact (stacking l m r .half).pull_insertRaw a true
  · intro y
    rw [stacking_gap, cut, m.line_back]
    · rfl
    · change OrderedPair.half.l.f 1 ≤ 0
      rw [OrderedPair.half_l]; norm_num
    change 0 ≤ OrderedPair.half.r.f (-1)
    rw [OrderedPair.half_r]; norm_num

lemma stacking_half (T : TangleOperations) :
    stacking l m r .half =
    binaryAt (fun i => (bands l m r i).site) (T.stack l.config m.config r.config)
    (C := (Ends.mk l r).site) := by
  obtain ⟨L, R, G⟩ := T.stack_eq l.config m.config r.config
  apply Insertion.unphased_ext
  · rintro (_|_)
    · exact (congrArg (Prod.map id) half_l_endpoint).trans L.symm
    · exact (congrArg (Prod.map id) half_r_endpoint).trans R.symm
  exact funext fun a => pushEndpoint_unique (stacking_half_across l m r a) (G ..)

open LittleDisks

/-- A slot in solid coordinates. -/
def rescaleMap (g : Homothety ℝ) (x : Solid) : Solid :=
  ((g.f (axisCoord x), x.1.2), x.2)

section
variable (g : Homothety ℝ)

lemma rescaleMap_mul (h) (x) : rescaleMap (g*h) x = rescaleMap g (rescaleMap h x) := by
  simp only [rescaleMap, axisCoord, Homothety.mul_f]

lemma rescaleMap_inv (x) : rescaleMap g (rescaleMap g⁻¹ x) = x := by
  simp only [rescaleMap, axisCoord, Homothety.f_inv]

lemma inv_rescaleMap (x) : rescaleMap g⁻¹ (rescaleMap g x) = x := by
  simpa only [inv_inv] using rescaleMap_inv g⁻¹ x

private lemma positive_reparam :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation g.f :=
  Manifold.Orientation.positive_real (contDiff_const.add (contDiff_const.mul contDiff_id))
    (fun y => by change 0 < deriv (fun x => g.c + g.r * x) y; simpa using g.pos)

lemma pos_rescaleMap :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation (rescaleMap g) := by
  exact positive_axisCoord.of_comp_left splitCoords.injective
    (positive_axisCoord.comp ((Manifold.Orientation.PreservesOrientation.identity _).prod (positive_reparam g)))

lemma smoothAt_rescaleMap (x) : SmoothAt ambientSpace ambientSpace (rescaleMap g) x :=
  LocalDiffeoAt.smoothAt ((pos_rescaleMap g).regular _)

lemma rescaleMap_line (m : Barrel.Boundary) :
    pullFrame ambientSpace (rescaleMap g) m.line (B := ambientSpace) = m.line :=
  funext fun x => (smoothAt_rescaleMap g x).pullFrame_comp (smoothAt_normalCoords _) m.pointFrame

lemma rescaleMap_vertical (x) :
    derivAt ambientSpace ambientSpace (rescaleMap g) x vertical = vertical := by
  apply splitCoords.injective
  apply Prod.ext
  · have hy :=
      DFunLike.congr_fun ((smoothAt_normalCoords _).d_comp (smoothAt_rescaleMap g x)) vertical
    erw [show normalCoords ∘ rescaleMap g = normalCoords from rfl, d_normalCoords,
      ContinuousLinearMap.comp_apply, d_normalCoords] at hy
    exact hy.symm
  · have hx := DFunLike.congr_fun ((smoothAt_axisCoord _).d_comp (smoothAt_rescaleMap g x)) vertical
    have sg : SmoothAt R R g.f (axisCoord x) :=
      LocalDiffeoAt.smoothAt ((positive_reparam g).regular _)
    erw [show axisCoord ∘ rescaleMap g = g.f ∘ axisCoord from rfl, sg.d_comp (smoothAt_axisCoord x),
      ContinuousLinearMap.comp_apply, d_axisCoord,
      ContinuousLinearMap.comp_apply, d_axisCoord, show axisCoord vertical = 0 by rfl, map_zero] at hx
    exact hx.symm

end

abbrev rescale (g : CylinderReparam.Interval) : Inset where
  f := rescaleMap g.toHomothety
  pos _ _ := (pos_rescaleMap _).pointwise _
  inj := (LeftInverse.injective (inv_rescaleMap g.toHomothety)).injOn

section

variable (g : CylinderReparam.Interval)

lemma planar_rescale : (Barrel.rescale g).Planar :=
  fun x _ hx => ⟨hx, 1, zero_lt_one, (rescaleMap_vertical _ x).trans (one_smul ℝ _).symm⟩

lemma rescale_line (m : Barrel.Boundary) : (Barrel.rescale g).read m.line = m.line :=
  rescaleMap_line g.toHomothety m

lemma area_rescale : (Barrel.rescale g).area = barrel ∩ (axisCoord ⁻¹' Icc g.lo g.hi) := by
  rw [← g.closedBall_real]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have m : g.f (axisCoord x) ∈ g.closedBall := (g.closedBall_f _).mpr hx.1
    exact ⟨⟨g.fits_closedBall m, hx.2⟩, m⟩
  · rintro x ⟨hx, m⟩
    refine ⟨rescaleMap g.toHomothety⁻¹ x, ⟨?_, hx.2⟩, rescaleMap_inv _ x⟩
    change ‖g.toHomothety⁻¹.f (axisCoord x)‖ ≤ 1
    rwa [← g.closedBall_f, Homothety.f_inv]

lemma slot_rescale : (Barrel.rescale g).slot = bore ∩ (axisCoord ⁻¹' Ioo g.lo g.hi) := by
  rw [← g.openBall_real]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have m : g.f (axisCoord x) ∈ g.openBall := (g.openBall_f _).mpr hx.1
    exact ⟨⟨g.fits_openBall m, hx.2⟩, m⟩
  · rintro x ⟨hx, m⟩
    refine ⟨rescaleMap g.toHomothety⁻¹ x, ⟨?_, hx.2⟩, rescaleMap_inv _ x⟩
    change ‖g.toHomothety⁻¹.f (axisCoord x)‖ < 1
    rwa [← g.openBall_f, Homothety.f_inv]

lemma maps_rescale : MapsTo (Barrel.rescale g).f barrel barrel :=
  (mapsTo_image ..).mono_right ((area_rescale g).subset.trans inter_subset_left)

lemma inside_rescale : MapsTo (Barrel.rescale g).f bore bore :=
  (mapsTo_image ..).mono_right ((slot_rescale g).subset.trans inter_subset_left)

end

lemma stacking_chamberCoords (g : OrderedPair) (i x) :
    chamberCoords (((stacking l m r g).placements i).f x) = (Barrel.rescale (stackingIntervals g i)).f
      (chamberCoords x) := rfl

lemma stacking_read (g : OrderedPair) (i) (w : BarrelFrame) :
    pullFrame (Inner Manifold.Collars.planeCylinder) ((stacking l m r g).placements i).f (cut w)
      (B := Inner Manifold.Collars.planeCylinder) =
      cut ((Barrel.rescale (stackingIntervals g i)).read w) :=
  funext fun x =>
    ((LocalDiffeoAt.smoothAt (((stacking l m r g).placements i).preservesOrientation.regular
            x)).pullFrame_comp (here_chamberCoords _).smoothAt w).trans
      (((here_chamberCoords x).smoothAt).pullFrame_comp
        ((Barrel.rescale (stackingIntervals g i)).regular (chamberCoords_barrel x)).smoothAt w).symm

lemma stacking_range (g : OrderedPair) (i x) :
    x ∈ range ((stacking l m r g).placements i).f ↔
      axisCoord (chamberCoords x) ∈ Ioo (stackingIntervals g i).lo (stackingIntervals g i).hi := by
  have e :
      x ∈ range ((stacking l m r g).placements i).f ↔ chamberCoords x ∈
        (Barrel.rescale (stackingIntervals g i)).slot := by
    unfold Chart.slot
    rw [← range_chamberCoords, ← range_comp]
    change _ ↔ chamberCoords x ∈ range (chamberCoords ∘ ((stacking l m r g).placements i).f)
    rw [range_comp]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨y, h, e⟩; exact injective_chamberCoords e ▸ h⟩
  rw [e, slot_rescale, mem_inter_iff, and_iff_right (chamberCoords_mem x)]
  rfl

/-- Through on the spacing seams and tails. -/
structure Stacking (g : OrderedPair) (w : BarrelFrame) : Prop where
  left : ∀ x ∈ bore, axisCoord x ≤ g.l.lo → w x = l.line x
  right : ∀ x ∈ bore, g.r.hi ≤ axisCoord x → w x = r.line x
  gap : ∀ x ∈ bore, axisCoord x ∈ Icc g.l.hi g.r.lo → w x = m.line x

lemma stacking_stacking (g : OrderedPair) {w : BarrelFrame} {a}
    (h : ((stacking l m r g).insertRaw a).w = cut w) : Stacking l m r g w := by
  constructor
  all_goals rw [← range_chamberCoords]; rintro _ ⟨x, rfl⟩ hx; apply (here_chamberCoords x).cancel.mp
  · exact (congrFun h.symm x).trans (stacking_left _ _ _ _ hx _)
  · exact (congrFun h.symm x).trans (stacking_right _ _ _ _ hx _)
  · exact (congrFun h.symm x).trans (stacking_gap _ _ _ _ hx.1 hx.2 _)

lemma stacking_paste_iff (g : OrderedPair) (w : BarrelFrame) (a) :
    ((stacking l m r g).insertRaw a).w = cut w ↔
      Stacking l m r g w ∧ ∀ i, cut ((Barrel.rescale (stackingIntervals g i)).read w) = (a i).w := by
  constructor
  · intro h
    refine ⟨stacking_stacking _ _ _ _ h, fun i => ?_⟩
    rw [← stacking_read l m r, ← h]
    exact (stacking l m r g).pull_insertRaw a i
  rintro ⟨h, f⟩
  funext x
  by_cases slot : ∃ i, x ∈ range ((stacking l m r g).placements i).f
  · obtain ⟨i, y, rfl⟩ := slot
    exact (LocalDiffeoAt.cancel (((stacking l m r g).placements i).preservesOrientation.regular
          y)).mp (congrFun
      (((stacking l m r g).pull_insertRaw a i).trans
        ((stacking_read _ _ _ _ _ _).trans (f i)).symm) y)
  simp only [not_exists] at slot
  have noL : axisCoord (chamberCoords x) ∉ Ioo g.l.lo g.l.hi :=
    (stacking_range _ _ _ _ _ x).not.mp (slot false)
  have noR : axisCoord (chamberCoords x) ∉ Ioo g.r.lo g.r.hi :=
    (stacking_range _ _ _ _ _ x).not.mp (slot true)
  rcases le_or_gt (axisCoord (chamberCoords x)) g.l.lo with u|u
  · exact (stacking_left l m r g (x := x) u a).trans
      (pullFrame_mono (h.left _ (chamberCoords_mem x) u).symm)
  rcases le_or_gt g.r.hi (axisCoord (chamberCoords x)) with v|v
  · exact (stacking_right l m r g (x := x) v a).trans
      (pullFrame_mono (h.right _ (chamberCoords_mem x) v).symm)
  have t : axisCoord (chamberCoords x) ∈ Icc g.l.hi g.r.lo :=
    ⟨le_of_not_gt fun p => noL ⟨u, p⟩, le_of_not_gt fun p => noR ⟨p, v⟩⟩
  exact (stacking_gap l m r g (x := x) t.1 t.2 a).trans
    (pullFrame_mono (h.gap _ (chamberCoords_mem x) t).symm)

def splitAt (c : Band) : OrderedPair where
  l := LittleDisk.interval le_rfl c.property.2.le c.property.1
  r := LittleDisk.interval c.property.1.le le_rfl c.property.2
  le := by rw [LittleDisk.hi_interval, LittleDisk.lo_interval]

lemma splitAt_l_lo (c : Band) : (splitAt c).l.lo = -1 :=
  LittleDisk.lo_interval le_rfl c.property.2.le c.property.1

lemma splitAt_l_hi (c : Band) : (splitAt c).l.hi = c.val :=
  LittleDisk.hi_interval le_rfl c.property.2.le c.property.1

lemma splitAt_r_lo (c : Band) : (splitAt c).r.lo = c.val :=
  LittleDisk.lo_interval c.property.1.le le_rfl c.property.2

lemma splitAt_r_hi (c : Band) : (splitAt c).r.hi = 1 :=
  LittleDisk.hi_interval c.property.1.le le_rfl c.property.2

lemma stacking_splitAt (c : Band) (w : BarrelFrame) : Stacking l m r (splitAt c) w ↔
    ∀ x ∈ bore, axisCoord x = c.val → w x = m.line x := by
  constructor
  · intro h x hx e
    exact h.gap x hx (by rw [splitAt_l_hi, splitAt_r_lo, e]; exact ⟨le_rfl, le_rfl⟩)
  intro h
  constructor
  · rw [splitAt_l_lo]
    exact fun x hx k => False.elim ((abs_lt.mp hx.1).1.not_ge k)
  · rw [splitAt_r_hi]
    exact fun x hx k => False.elim ((abs_lt.mp hx.1).2.not_ge k)
  · rw [splitAt_l_hi, splitAt_r_lo]
    exact fun x hx k => h x hx (le_antisymm k.2 k.1)

lemma stacking_act (g : OrderedPair) {w : BarrelFrame} (j : Barrel.Tangle ⟨l, r⟩ w)
    (h : Stacking l m r g w)
    {v : Bool → BarrelFrame} (k : ∀ i, Barrel.Tangle (bands l m r i) (v i))
    (f : ∀ i, EqOn ((Barrel.rescale (stackingIntervals g i)).read w) (v i) bore) :
    (stacking l m r g).insert (fun i => (k i).actual) = j.actual :=
  DecoratedTangle.unphased_ext (((stacking l m r g).underlying_insert _).trans (tangle_ext
    ((stacking_paste_iff ..).mpr ⟨h, fun i => cut_eq_iff.mpr (f i)⟩)))

variable {J : Bool → Type} [∀ i, Finite (J i)]
variable {K : Type} [Finite K] {p : K → Ends} {s : ∀ i, J i → K}
variable {c : K → Inset} {w : BarrelFrame} {d : ∀ i, J i → Inset} {v : Bool → BarrelFrame}

lemma Configuration.stacking_subst (g : OrderedPair) (h : Barrel.Configuration p ⟨l, r⟩ c w)
    (hs : InputPartition s)
    (k : ∀ i, Barrel.Configuration (p ∘ s i) (bands l m r i) (d i) (v i))
    (rim : Stacking l m r g w)
    (street : ∀ i, EqOn ((Barrel.rescale (stackingIntervals g i)).read w) (v i) (bore ∩ exterior (d i)))
    (pos : ∀ i j, EqOn ((Barrel.rescale (stackingIntervals g i)).f ∘ (d i j).f) (c (s i j)).f bore) :
    (stacking l m r g).subst (ports p) hs (fun i => (k i).op) = h.op := by
  apply h.operation_unique
  · intro j x
    obtain ⟨i, j, rfl⟩ := hs.cover j
    rw [Insertion.placements_subst]
    change chamberCoords (((stacking l m r g).placements i).f (((k i).op.placements j).f x)) = _
    rw [stacking_chamberCoords, (k i).projection_commutes]
    exact pos i j (chamberCoords_mem x)
  refine DecoratedTangle.unphased_ext ((Insertion.underlying_insert ..).trans (tangle_ext ?_))
  refine (stacking_paste_iff l m r g w
    (fun i => (k i).op.insertRaw (fun j => (h.tangle (s i j)).actual.tangle))).mpr ⟨rim, fun i => ?_⟩
  refine ((k i).frame_eq_cut _ (street i) ?_).symm
  intro j
  refine cut_eq_iff.mpr ?_
  intro x hx
  exact (((d i j).regular (bore_subset hx)).smoothAt.pullFrame_comp (smoothAt_rescaleMap _ _)
      w).trans
    (pullFrame_congr w (eventually_of_mem (open_bore.mem_nhds hx) (fun _ m => pos i j m))).eq_of_nhds

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere
