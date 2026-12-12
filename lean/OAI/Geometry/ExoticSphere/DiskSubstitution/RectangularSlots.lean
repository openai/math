import OAI.Geometry.ExoticSphere.DiskSubstitution.CylinderSplitting

/-!
A cut removes the empty side of a binary layout and preserves the remaining rectangular slot.
-/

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

namespace SlotPartition
variable {J : Type}

abbrev Members (J : Type) : Bool → Bool → Type :=
  Bool.rec (Bool.rec J Empty) (Bool.rec Empty J)

abbrev loc (J : Type) (i j : Bool) : Members J i j → J :=
  match i,j with
  | false, false => id
  | true, true => id
  | true, false => Empty.elim
  | false, true => Empty.elim

lemma finite [Finite J] (i j) : Finite (Members J i j) := by
  cases i <;> cases j <;> unfold Members <;> dsimp <;> infer_instance

lemma empty {i j} (n : i ≠ j) : IsEmpty (Members J i j) := by
  cases i <;> cases j
  · exact (n rfl).elim
  · exact inferInstanceAs (IsEmpty Empty)
  · exact inferInstanceAs (IsEmpty Empty)
  · exact (n rfl).elim

lemma index_eq {i j} (_k : Members J i j) : i = j :=
  by_contra fun n => (empty n).false _k

lemma split (J : Type) (i) : InputPartition (loc J i) := by
  constructor
  · rintro ⟨j, x⟩ ⟨k, y⟩ e
    cases index_eq x
    cases index_eq y
    cases i <;> exact congrArg (Sigma.mk _) e
  · intro x
    cases i
    · exact ⟨⟨false, x⟩, rfl⟩
    · exact ⟨⟨true, x⟩, rfl⟩

variable {p : Bool → Ends} {b : J → Ends} {q : Ends}
variable {c : Bool → Inset} {e d : J → Inset}
variable {w : BarrelFrame} {i : Bool}

structure Into (c : Inset) (e d : J → Inset) : Prop where
  maps (k) : MapsTo (e k).f barrel barrel
  inside (k) : MapsTo (e k).f bore bore
  merge (k) : c.f ∘ (e k).f = (d k).f

variable (g : Into (c i) e d)

include g

lemma nestedCharts :
    NestedCharts (loc J i) c (fun j => e ∘ loc J i j) d where
  split := split ..
  maps _ _ := g.maps _
  inside _ _ := g.inside _
  germ j k := by
    cases index_eq k
    exact Filter.Eventually.of_forall (congrFun (g.merge _))

variable (h : SlotDiagram p q c w)

include h

variable (z : SlotDiagram b q d w)

include z

lemma crop : SlotDiagram b (p i) e ((c i).read w) := by
  cases i
  · exact (nestedCharts g).inner h z false
  · exact (nestedCharts g).inner h z true

variable [Finite J] {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
variable {a : Prop}

lemma trim (m : ∀ j, PreservesPlane (c j)) (ph : z.Planar a)
    (u : h.EvaluationRule Q P 0) (k : Q.FlatRule) :
    ∃ t : SlotDiagram b (p i) e ((c i).read w),
      t.Planar a ∧ (t.HasEvaluation Q P a → z.HasEvaluation Q P a) := by
  have : ∀ j, Finite (Members J i j) := finite i
  have t := nestedCharts g
  have r := fun j => t.inner_planar h z ph j (m j)
  refine ⟨crop g h z, ?_, fun y => t.hasEvaluation h z (u.hasEvaluation _) ?_⟩
  · cases i
    · exact r false
    · exact r true
  · intro j
    by_cases n : i = j
    · subst j; cases i <;> exact y
    have := empty (J := J) n
    exact SlotDiagram.flat _ k (r j)

end SlotPartition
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

lemma inset_ext {f g : Inset} (e : f.f = g.f) : f = g := by
  cases f; cases g; cases e; rfl

def rect (u v : CylinderReparam.Interval) : Inset where
  f := (Disk.Barrel.rescale u).f ∘ (stripEmbedding v).f
  pos _ _ := ((rescaleTransverse_pos _).comp (pos_rescaleMap _)).pointwise _
  inj _ x _ y h := (stripEmbedding v).inj x y ((Disk.Barrel.rescale u).inj (stripEmbedding_maps v x) (stripEmbedding_maps v y) h)

variable (u v : CylinderReparam.Interval)

lemma rect_comm : (rect u v).f = (stripEmbedding v).f ∘ (Disk.Barrel.rescale u).f := rfl

lemma rect_maps : MapsTo (rect u v).f barrel barrel :=
  (maps_rescale u).comp (stripEmbedding_maps v)

lemma rect_inside : MapsTo (rect u v).f bore bore :=
  (inside_rescale u).comp (stripEmbedding_inside v)

lemma rect_axle (x) : axisCoord ((rect u v).f x) = u.f (axisCoord x) := rfl

lemma rect_yz (x) :
    normalCoords ((rect u v).f x) = (diskOfInterval v).f (normalCoords x) :=
  rescaleTransverse_yz ..

lemma rect_axle_mem {x} (m : x ∈ (rect u v).area) :
    axisCoord x ∈ Icc u.lo u.hi := by
  obtain ⟨y, b, rfl⟩ := m
  rw [rect_axle, ← Homothety.closedBall_real, Homothety.closedBall_f]
  exact b.1

lemma press_one : Disk.Barrel.rescale 1 = SlotDiagram.whole :=
  inset_ext (funext fun _ => Prod.ext (Prod.ext (LittleDisk.one_f (E := ℝ) _) rfl) rfl)

lemma stripEmbedding_one : stripEmbedding 1 = SlotDiagram.whole :=
  inset_ext (funext rescaleTransverse_one)

lemma rect_press : rect u 1 = Disk.Barrel.rescale u := by
  apply inset_ext
  rw [rect_comm, stripEmbedding_one]; rfl

lemma rect_one : rect 1 1 = SlotDiagram.whole := (rect_press _).trans press_one

lemma press_rect (g : CylinderReparam.Interval) :
    (Disk.Barrel.rescale g).f ∘ (rect u v).f = (rect (g*u) v).f :=
  funext fun x => (rescaleMap_mul _ _ ((stripEmbedding v).f x)).symm

lemma stripEmbedding_rect (g : CylinderReparam.Interval) :
    (stripEmbedding g).f ∘ (rect u v).f = (rect u (g*v)).f :=
  funext fun x => (rescaleTransverse_mul _ _ ((Disk.Barrel.rescale u).f x)).symm

def Small (g : CylinderReparam.Interval) := -1 < g.lo ∧ g.hi < 1

variable {u v}

lemma small_iff : Small u ↔ ‖u.c‖ + u.r < 1 := by
  rw [Small, Homothety.lo_eq, Homothety.hi_eq, Real.norm_eq_abs,
    ← lt_sub_iff_add_lt, ← lt_sub_iff_add_lt, abs_lt]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma interval_factor {a b : CylinderReparam.Interval} (l : a.lo ≤ b.lo) (r : b.hi ≤ a.hi) :
    ∃ g, b = a * g :=
  a.factor b (by rw [Homothety.closedBall_real, Homothety.closedBall_real]; exact Icc_subset_Icc l r)

lemma interval_factor_small {a b : CylinderReparam.Interval} (l : a.lo < b.lo) (r : b.hi < a.hi) :
    ∃ g, b = a * g ∧ Small g := by
  obtain ⟨g, rfl⟩ := interval_factor l.le r.le
  rw [LittleDisk.lo_mul] at l
  rw [LittleDisk.hi_mul] at r
  exact ⟨_, rfl, a.mono.lt_iff_lt.mp l, a.mono.lt_iff_lt.mp r⟩

namespace SlotPartition

variable {J : Type}

lemma x_into (s : CylinderReparam.Interval) (u v : CylinderReparam.Interval) :
    Into (Disk.Barrel.rescale s) (fun _ : J => rect u v) (fun _ => rect (s*u) v) :=
  ⟨fun _ => rect_maps .., fun _ => rect_inside .., fun _ => press_rect ..⟩

lemma y_into (s : CylinderReparam.Interval) (u v : CylinderReparam.Interval) :
    Into (stripEmbedding s) (fun _ : J => rect u v) (fun _ => rect u (s*v)) :=
  ⟨fun _ => rect_maps .., fun _ => rect_inside .., fun _ => stripEmbedding_rect ..⟩

end SlotPartition

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

/-! When its y-scale is full, use through-cut at each slot face. -/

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

variable {w : BarrelFrame} {q : Ends}

lemma Slice.unique {t} {a b : Disk.Barrel.Boundary} (h : Slice w t a) (k : Slice w t b)
    (m : |t| ≤ 1) :
    a = b := by
  apply mouth_ext
  funext p
  let x : Solid := ((t, SignedDisk.yc p), verticalCoord p)
  have e : normalCoords x = p.val := zip2_eta _
  have r : x ∈ barrel := ⟨m, e.symm ▸ (plate_iff.mp p.property).le⟩
  have l := ((h x r rfl).symm.trans (k x r rfl)).eq_of_nhds
  apply DFunLike.ext
  intro (v : Skein.Euclidean 2)
  have g := DFunLike.congr_fun l ((0, v 0), v 1)
  erw [Boundary.line_apply, Boundary.line_apply, e, Boundary.pointFrame_val,
      Boundary.pointFrame_val,
    show normalCoords ((0, v 0), v 1) = v from zip2_eta _] at g
  exact g

lemma port_unique {p} (h : BoundaryGerm p w) (k : BoundaryGerm q w) : p = q :=
  port_ext ((faces_iff.mpr h).left.unique (faces_iff.mpr k).left (by norm_num))
    ((faces_iff.mpr h).right.unique (faces_iff.mpr k).right (by norm_num))

lemma slice_of_press {t} {a} (u : CylinderReparam.Interval)
    (h : Slice ((Disk.Barrel.rescale u).read w) t a) (m : |t| ≤ 1) :
    Slice w (u.f t) a := by
  intro x b e
  let f := rescaleMap u.toHomothety⁻¹
  have r : axisCoord (f x) = t := by
    change u.toHomothety⁻¹.f (axisCoord x) = _
    rw [e, Homothety.inv_cancel]
  have c : f x ∈ barrel := ⟨r.symm ▸ m, b.2⟩
  have d := h _ c r
  rw [← rescale_line u a] at d
  have ct : ContinuousAt f x := (smoothAt_rescaleMap _ x).continuous
  filter_upwards [ct.eventually d] with y g
  rw [← rescaleMap_inv u.toHomothety y]
  exact (LocalDiffeoAt.cancel ((pos_rescaleMap _).regular (f y))).mp g

namespace SingleSlot
variable {J : Type} [Finite J] {p : J → Ends}
variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
variable {T : TangleOperations} {Y : SignedDisk.Juxtaposition T} (L : Q.CompositionLaws P Y)
variable {a : Prop} {u v : CylinderReparam.Interval}

include L

lemma x (t : Band) (i : Bool)
    (z : SlotDiagram p q (fun _ => rect (stackingIntervals (Disk.Barrel.splitAt t) i * u) v) w)
    (ph : z.Planar a) {m} (s : Slice w t.val m) :
    ∃ k : SlotDiagram p (bands q.l m q.r i) (fun _ => rect u v)
        ((DiskSubstitution.splitAt t i).read w),
      k.Planar a ∧ (k.HasEvaluation Q P a → z.HasEvaluation Q P a) :=
  let h := Interval.cut z.toTangle s
  SlotPartition.trim (i := i) (SlotPartition.x_into ..) h z (fun _ => preservesPlane_press _) ph
    (Interval.evaluationRule h L.stitch) L.flat

/-- Trim away a y-cylinder. -/
lemma y (g : OrderedPair) (i : Bool)
    (z : SlotDiagram p q (fun _ => rect u (stackingIntervals g i * v)) w)
    (ph : z.Planar a) (r : CylinderSplits.SupportedInSlots g w) :
    ∃ k : SlotDiagram p (CylinderSplits.reads g q i) (fun _ => rect u v)
        ((slotEmbedding g i).read w),
      k.Planar a ∧ (k.HasEvaluation Q P a → z.HasEvaluation Q P a) :=
  let h := r.cut z.toTangle
  SlotPartition.trim (i := i) (SlotPartition.y_into ..) h z
    (fun _ => stripEmbedding_preservesPlane _) ph
    (CylinderSplits.evaluationRule h (r.splitsBoundary z.toTangle) r L.horizontal) L.flat

variable [Subsingleton J] (j : J)
include j

omit L in
lemma one (z : SlotDiagram p q (fun _ => rect 1 1) w) :
    z.HasEvaluation Q P a := by
  revert z
  rw [rect_one]
  intro z
  have e := z.hems j
  change BoundaryGerm _ _ at e
  rw [SlotDiagram.whole_read] at e
  have s := port_unique e z.boundaryGerm
  subst q
  exact SlotDiagram.EvaluationRule.hasEvaluation (SlotDiagram.evaluationRule_one j z) a

lemma x_left (l : u.lo = -1) (z : SlotDiagram p q (fun _ => rect u 1) w)
    (ph : z.Planar a) : z.HasEvaluation Q P a := by
  rcases lt_or_eq_of_le u.hi_le_one with r|r
  · obtain ⟨t, e⟩ : ∃ t, u = stackingIntervals (Disk.Barrel.splitAt t) false * 1 := by
      let t : Band := ⟨_, l.symm.trans_lt u.lo_lt_hi, r⟩
      refine ⟨t, ?_⟩
      rw [mul_one]
      exact LittleDisk.ext (Homothety.ext_real (l.trans (splitAt_l_lo t).symm)
        (splitAt_l_hi t).symm)
    subst u
    have h := z.hems j
    rw [mul_one, rect_press] at h
    have s : Slice w t.val (p j).r :=
      (splitAt_l_hi t) ▸ slice_of_press _ ((faces_iff.mpr h).right) (by norm_num)
    obtain ⟨k, _, g⟩ := x L t false z ph s
    exact g (one j k)
  · obtain rfl : u = 1 :=
      LittleDisk.ext (Homothety.ext_real (l.trans LittleDisk.one_lo.symm) (r.trans LittleDisk.one_hi.symm))
    exact one j z

lemma x_full (z : SlotDiagram p q (fun _ => rect u 1) w)
    (ph : z.Planar a) : z.HasEvaluation Q P a := by
  rcases u.neg_one_le_lo.lt_or_eq with l|l
  · obtain ⟨t, r⟩ : ∃ t : Band, t.val = u.lo :=
      ⟨⟨_, l, u.lo_lt_hi.trans_le u.hi_le_one⟩, rfl⟩
    have h := z.hems j
    rw [rect_press] at h
    have s : Slice w t.val (p j).l :=
      r.symm ▸ slice_of_press u ((faces_iff.mpr h).left) (by norm_num)
    obtain ⟨d, e⟩ :=
      interval_factor ((splitAt_r_lo t).trans r).le (u.hi_le_one.trans (splitAt_r_hi t).ge)
    subst u
    have lo : d.lo = -1 :=
      (Disk.Barrel.splitAt t).r.inj (((Disk.Barrel.splitAt t).r.lo_mul d).symm.trans
        (r.symm.trans (splitAt_r_lo t).symm))
    obtain ⟨k, p, g⟩ := x L t true z ph s
    exact g (x_left L j lo k p)
  · exact x_left L j l.symm z ph

end SingleSlot

def Vacant (w : BarrelFrame) (y : ℝ) : Prop :=
  ∀ x ∈ barrel, normalCoords x = low y → x ∉ TangleCategory.support w

lemma Vacant.stripEmbedding {y : ℝ} (g : CylinderReparam.Interval) (h : Vacant w (g.f y)) :
    Vacant ((stripEmbedding g).read w) y := by
  intro x b e k
  exact h _ (stripEmbedding_maps g b) ((rescaleTransverse_yz ..).trans (by rw [e, extendScale_low]))
    (((DiskSubstitution.stripEmbedding g).regular b).supp_iff.mp k)

namespace SingleSlot
variable {J : Type} [Finite J] {p : J → Ends}
variable {F : TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
variable {T : TangleOperations} {Y : SignedDisk.Juxtaposition T} (L : Q.CompositionLaws P Y)
variable {a : Prop} {u v : CylinderReparam.Interval}

open CylinderSplits

omit [Finite J] in
lemma inhabited (t : Band) (i : Bool)
    (z : SlotDiagram p q (fun _ => rect u (stackingIntervals (Disk.Barrel.splitAt t) i * v)) w)
    (ph : z.Planar a) (n : Vacant w t.val) :
    SupportedInSlots (Disk.Barrel.splitAt t) w := by
  intro x b k
  by_cases m : x ∈ (rect u (stackingIntervals (Disk.Barrel.splitAt t) i * v)).slot
  · obtain ⟨y, r, rfl⟩ := m
    rw [← stripEmbedding_rect]
    exact mem_iUnion.mpr ⟨i, (stripEmbedding_core _ _).mpr ((rect_inside _ _ r).2)⟩
  have lev := (ph.planarAt _ ⟨⟨b, k⟩, exterior_iff.mpr fun _ => m⟩).level
  let y := x.1.2
  have e : normalCoords x = low y := congrArg zip2 (Prod.ext rfl lev)
  have l : |y| < 1 := by
    rw [← norm_low, ← e]
    exact b.2.lt_of_ne fun r => k
      (((faces_iff.mpr z.boundaryGerm).side x b r).eq_of_nhds)
  have hy : y ≠ t.val := fun h => n x b (e.trans (congrArg low h)) k
  rw [e, slotCores, mem_iUnion]
  rcases hy.lt_or_gt with d|d
  · refine ⟨false, (extendScale_core_low (Disk.Barrel.splitAt t).l.toHomothety _).mpr ?_⟩
    rw [Homothety.openBall_real, splitAt_l_lo, splitAt_l_hi]
    exact ⟨(abs_lt.mp l).1, d⟩
  · refine ⟨true, (extendScale_core_low (Disk.Barrel.splitAt t).r.toHomothety _).mpr ?_⟩
    rw [Homothety.openBall_real, splitAt_r_lo, splitAt_r_hi]
    exact ⟨d, (abs_lt.mp l).2⟩

variable [Subsingleton J] (j : J)
include j L

lemma y_left (l : v.lo = -1)
    (z : SlotDiagram p q (fun _ => rect u v) w)
    (ph : z.Planar a) (n : Vacant w v.hi) :
    z.HasEvaluation Q P a := by
  rcases lt_or_eq_of_le v.hi_le_one with r|r
  · obtain ⟨t, e⟩ : ∃ t, v = stackingIntervals (Disk.Barrel.splitAt t) false * 1 := by
      let t : Band := ⟨_, l.symm.trans_lt v.lo_lt_hi, r⟩
      refine ⟨t, ?_⟩
      rw [mul_one]
      exact LittleDisk.ext (Homothety.ext_real (l.trans (splitAt_l_lo t).symm)
        (splitAt_l_hi t).symm)
    subst v
    erw [mul_one, splitAt_l_hi] at n
    obtain ⟨k, s, g⟩ := y L _ false z ph (inhabited t false z ph n)
    exact g (x_full L j k s)
  · obtain rfl : v = 1 :=
      LittleDisk.ext (Homothety.ext_real (l.trans LittleDisk.one_lo.symm) (r.trans LittleDisk.one_hi.symm))
    exact x_full L j z ph

lemma fenced (z : SlotDiagram p q (fun _ => rect u v) w)
    (ph : z.Planar a) (n : Vacant w v.lo) (n' : Vacant w v.hi) :
    z.HasEvaluation Q P a := by
  rcases v.neg_one_le_lo.lt_or_eq with l|l
  · obtain ⟨t, r⟩ : ∃ t : Band, t.val = v.lo :=
      ⟨⟨_, l, v.lo_lt_hi.trans_le v.hi_le_one⟩, rfl⟩
    rw [← r] at n
    obtain ⟨d, e⟩ :=
      interval_factor ((splitAt_r_lo t).trans r).le (v.hi_le_one.trans (splitAt_r_hi t).ge)
    subst v
    have lo : d.lo = -1 :=
      (Disk.Barrel.splitAt t).r.inj (((Disk.Barrel.splitAt t).r.lo_mul d).symm.trans
        (r.symm.trans (splitAt_r_lo t).symm))
    rw [LittleDisk.hi_mul] at n'
    obtain ⟨k, s, g⟩ := y L _ true z ph (inhabited t true z ph n)
    exact g (y_left L j lo k s (n'.stripEmbedding (Disk.Barrel.splitAt t).r))
  · exact y_left L j l.symm z ph n'

end SingleSlot
end DiskSubstitution

end

end OAI.Geometry.ExoticSphere
