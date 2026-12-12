import OAI.Geometry.Skein.Cylinder.LabeledStacks
import OAI.Geometry.Skein.Cylinder.OrderedInputs

/-!
Interpolation deforms a choice of heights to the standard choice without changing the underlying
unspaced operation.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open _root_.CategoryTheory CylinderReparam
open CouponArray (Separation Height away)

variable {P Q : Topology.Prism} {h : PhaseMode} {m : Mode}
variable {ι : Type} {Y : Manifold.Collars.OrientedManifold 2}
  {X : ι → Manifold.Collars.OrientedManifold 2}

lemma PhaseLogPiecewiseSmooth.level {K : P → LogField Y} (hk : PhaseLogPiecewiseSmooth h m P K)
    (s : P ⟶ Topology.Prism.interval) :
    PhaseLogPiecewiseSmooth h m P (fun p => (show ℝ from (s p).val) • K p) :=
  (hk.and ((plotFilter_reindex (Topology.Prism.piecewiseLinear s)).eventually
        (ct_plotFilter _))).mono
    fun _ h => h.1.scale (continuous_subtype_val.comp_continuousOn h.2)

def interpolate (s : P ⟶ Topology.Prism.interval) (a b : Height P) : Height P where
  get p := Interval.slide (a.get p) (b.get p) (s p).val
  pp := by
    apply (interval_plotFilter P.cell).mpr
    have t : ∀ᶠ w in plotFilter Topology.Prism.interval.s, ∀ x ∈ w.s,
        SmoothGermWithin w.P (vec ℝ) (Subtype.val ∘ w.r) w.s x :=
      plotFilter_iff.mpr (.of_forall fun _ _ h => h.smooth)
    filter_upwards [height_plotFilter a, height_plotFilter b,
        (plotFilter_reindex (Topology.Prism.piecewiseLinear s)).eventually t]
      with w ha hb ht
    exact Interval.slide_family ha hb ht (fun _ _ => (s _).prop)

lemma interpolate_away (s : P ⟶ Topology.Prism.interval) {a b c d : Height P}
    (h : away a c) (k : away b d) : away (interpolate s a b) (interpolate s c d) :=
  fun p => Interval.slide_le (h p) (k p) _

lemma interpolate_zero (a b : Height P) : interpolate (Topology.Prism.const _ 0) a b = a :=
  CouponArray.PlacementFamily.ext fun _ => Interval.slide_zero ..

lemma interpolate_one (a b : Height P) : interpolate (Topology.Prism.const _ 1) a b = b :=
  CouponArray.PlacementFamily.ext fun _ => Interval.slide_one ..

lemma ordered_exists (l : List ι) (h : l.Nodup) :
    ∃ f : ι → Interval, l.Pairwise fun i j => away (f i) (f j) := by
  classical
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons i l ih =>
    obtain ⟨n, h⟩ := List.nodup_cons.mp h
    obtain ⟨f, hf⟩ := ih h
    let a := OrderedPair.half.l
    let b := OrderedPair.half.r
    let g := update (fun j => b * f j) i a
    have k (j) (hj : j ∈ l) : g j = b * f j := update_of_ne (ne_of_mem_of_not_mem hj n) ..
    refine ⟨g, List.pairwise_cons.mpr ⟨fun j hj => ?_, ?_⟩⟩
    · rw [k j hj, show g i = a from update_self ..]
      simpa only [mul_one] using Separation.away_before 1 (f j)
        (show away a b from OrderedPair.half.le)
    · exact hf.imp_of_mem (fun {j j'} hj hj' h => by
        rw [k j hj, k j' hj']
        exact Separation.away_after _ h)

open Classical in
def ordered (l : List ι) : ι → Interval :=
  if h : l.Nodup then (ordered_exists l h).choose else 1

lemma ordered_ok (l : List ι) (h : l.Nodup) :
    l.Pairwise fun i j => away (ordered l i) (ordered l j) := by
  simp only [ordered, dite_eq_left h]
  exact (ordered_exists l h).choose_spec

abbrev orderGap (P : Topology.Prism) (l : List ι) (i : ι) :=
  CouponArray.PlacementFamily.stationary P (ordered l i)

lemma orderGaps (P : Topology.Prism) {α : Type} {l : List α} {f : α → ι}
    (h : (l.map f).Nodup) :
    l.Pairwise fun a b => away (orderGap P (l.map f) (f a)) (orderGap P (l.map f) (f b)) :=
  (List.pairwise_map.mp (ordered_ok _ h)).imp (fun H _ => H)

def cutoff (t : ℝ) := CylinderReparam.cutoff (t + 1 / 2)

lemma cutoff_left {t : ℝ} (ht : t < -1 + 1 / 2) : Cylinder.cutoff t = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

lemma cutoff_right {t : ℝ} (ht : 1 - 1 / 2 < t) : Cylinder.cutoff t = 1 := by
  rw [Cylinder.cutoff, CylinderReparam.cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

def LogField.standardLog (K : LogField Y) : LogField Y :=
  fun y t => Cylinder.cutoff t * K y 1

lemma LogField.standardLog_endPhase (K : LogField Y) (y) : K.standardLog y 1 = K y 1 := by
  rw [standardLog, cutoff_right (by norm_num), one_mul]

lemma PhaseLogFamily.standardLog {k : ℕ} {B : OpenManifold k} {s : Set B.X}
    {K : B.X → LogField Y} (hk : PhaseLogFamily h m B s K) :
    PhaseLogFamily h .spaced B s (fun x => (K x).standardLog) where
  ct := by
    refine ContinuousOn.mul ?_ (hk.time (continuous_const (y := 1)))
    unfold Cylinder.cutoff CylinderReparam.cutoff; fun_prop
  small := hk.small.mono fun _ hy x hx t => by rw [LogField.standardLog,hy x hx,mul_zero]
  collar := ⟨1/2,by norm_num,fun x _ y t => by
    simp only [LogField.standardLog]
    exact ⟨fun ht => by rw [cutoff_left ht,cutoff_left (by norm_num)],
      fun ht => by rw [cutoff_right ht,cutoff_right (by norm_num)]⟩⟩
  spaced _ x _ y := by rw [LogField.standardLog,cutoff_left (by norm_num),zero_mul]
  unspaced e := by cases e
  bare e x hx y t := by rw [LogField.standardLog,hk.bare e x hx,mul_zero]

lemma PhaseLogPiecewiseSmooth.standardLog {K : P → LogField Y}
    (hk : PhaseLogPiecewiseSmooth h m P K) :
    PhaseLogPiecewiseSmooth h .spaced P (fun p => (K p).standardLog) :=
  hk.mono (fun _ h => h.standardLog)

namespace Composition

def replaceHeight (g : InputRect P X Y → Height P) (w : InputRect P X Y) : InputRect P X Y :=
  ⟨w.i, w.box.placementPrism, g w⟩

variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}

def retime (t : Composition m a b) (g : InputRect P X Y → Height P)
    (hg : t.tiles.Pairwise (fun u v => away (g u) (g v)))
    {L : P → LogField Y} (hL : PhaseLogPiecewiseSmooth h .spaced P L)
    (he : ∀ p y, L p y 1 = t.phaseLog p y 1) :
    Composition .spaced a b where
  tiles := t.tiles.map (replaceHeight g)
  phaseLog := L
  fit := {
    distinct := by rw [InputRect.order,List.map_map]; exact t.fit.distinct
    spaced _ := List.pairwise_map.mpr hg
    unspaced e := by cases e }
  composableAlong := (ComposableAlong.map_iff ..).mpr t.composableAlong
  valid := hL
  phase_eq p y := by rw [InputRect.phases,List.map_map,he]; exact t.phase_eq ..

lemma erase_retime (t : Composition m a b) (g : InputRect P X Y → Height P)
    (hg) {L : P → LogField Y} (hL : PhaseLogPiecewiseSmooth h .spaced P L) (he) :
    (t.retime g hg hL he).erase = t.erase :=
  ext List.map_map (funext fun p => funext fun y => funext fun _ => he p y)

lemma erased (t : Composition .unspaced a b) : t.erase = t :=
  ext ((List.map_congr_left (g := id) fun w hw => congrArg (InputRect.mk w.i)
    (show w.box.erase = w.box from RectPrism.ext rfl (t.fit.unspaced rfl w hw).symm)).trans (List.map_id _))
    (funext fun _ => funext fun _ => funext fun _ => (t.valid.unspaced ..).symm)

/-- Section from lead mode. -/
def standardHeight (t : Composition .unspaced a b) : Composition .spaced a b :=
  t.retime (fun w => orderGap P t.order w.i) (orderGaps _ t.fit.distinct)
    t.valid.standardLog (fun _ _ => LogField.standardLog_endPhase ..)

lemma erase_standardHeight (t : Composition .unspaced a b) : t.standardHeight.erase = t :=
  (t.erase_retime ..).trans t.erased

variable (t : Composition .spaced a b)

def interpolateHeight (s : P ⟶ Topology.Prism.interval) : Composition .spaced a b :=
  t.retime (fun w => interpolate s w.box.height (orderGap P t.order w.i))
    (((t.fit.spaced rfl).and (orderGaps _ t.fit.distinct)).imp
      (fun h => interpolate_away s h.1 h.2))
    (t.valid.add ((t.valid.standardLog.sub t.valid).level s))
    (by intro p y; simp [LogField.standardLog_endPhase])

lemma erase_interpolateHeight (s : P ⟶ Topology.Prism.interval) :
    (t.interpolateHeight s).erase = t.erase := t.erase_retime ..

lemma interpolateHeight_zero : t.interpolateHeight (Topology.Prism.const P 0) = t := by
  apply ext
  · refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    exact fun w _ => congrArg (InputRect.mk w.i) (RectPrism.ext rfl (interpolate_zero ..))
  · funext p
    change _ + (0 : ℝ) • (_ : LogField Y) = _
    rw [zero_smul, add_zero]

lemma interpolateHeight_one :
    t.interpolateHeight (Topology.Prism.const P 1) = t.erase.standardHeight := by
  apply ext
  · simp only [standardHeight, retime, order_erase]
    simp only [erase, List.map_map]
    exact List.map_congr_left fun w _ => congrArg (InputRect.mk w.i)
      (RectPrism.ext rfl (interpolate_one ..))
  · funext p
    change _ + (1 : ℝ) • ((t.phaseLog p).standardLog - _) = (t.phaseLog p).standardLog
    rw [one_smul, add_sub_cancel]

lemma pull_interpolateHeight (r : Q ⟶ P) (s : P ⟶ Topology.Prism.interval) :
    (t.interpolateHeight s).pull r = (t.pull r).interpolateHeight (r ≫ s) := by
  refine ext ?_ rfl
  simp only [interpolateHeight, retime, order_pull]
  simp only [pull, List.map_map]
  rfl

end Composition

open OAI.CategoryTheory.DG

namespace IndexedBoundary
universe u
variable {I : Type u}

def deformation (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2) :
    TermContraction (forgetHeights h .spaced S) where
  colors _ a := ⟨⟨a.i, a.x⟩, rfl⟩
  terms _ _ _ t := ⟨(read t).standardHeight, (read t).erase_standardHeight⟩
  homotopy t := (read t).interpolateHeight
  pull r _ _ t := (read t).pull_interpolateHeight r.unop
  image t := (read t).erase_interpolateHeight
  zero t := (read t).interpolateHeight_zero
  one t u e := ((read t).interpolateHeight_one.trans (congrArg Composition.standardHeight e)).trans (read u).interpolateHeight_one.symm

end IndexedBoundary

namespace LabeledBoundary
namespace HeightHomotopy
variable {a b : ∀ i, SurfacePoints h (X i)} {p q : SurfacePoints h Y}
variable {H : Type} [Monoid H] [Separation H]

def retime (t : LabeledBoundary.Composition H a b p q) (g : LabeledBoundary.InputRect H X Y →
      Height P)
    (hg : t.tiles.Pairwise (fun u v => away (g u) (g v))) :
    LabeledBoundary.Composition (Height P) a b p q where
  tiles := t.tiles.map (fun w : LabeledBoundary.InputRect H X Y => ⟨w.i, w.f, g w⟩)
  distinct := by rw [List.map_map]; exact t.distinct
  pairwiseSeparated := List.pairwise_map.mpr hg
  composableAlong := (ComposableAlong.map_iff ..).mpr t.composableAlong

def standardHeight (P : Topology.Prism) (t : LabeledBoundary.Composition TrivialHeight a b p q) :
    LabeledBoundary.Composition (Height P) a b p q :=
  retime t (fun w => orderGap P t.order w.i) (orderGaps _ t.distinct)

lemma erase_standardHeight (P : Topology.Prism) (t : LabeledBoundary.Composition TrivialHeight a b p
      q) :
    (standardHeight P t).erase = t := by
  apply LabeledBoundary.Composition.ext
  simp only [standardHeight, retime, LabeledBoundary.Composition.erase, Composition.map,
      List.map_map]
  refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
  exact fun w _ => congrArg (InputRect.mk w.i w.f) (Subsingleton.elim (1 : TrivialHeight) w.height)

variable (t : LabeledBoundary.Composition (Height P) a b p q)

def interpolateHeight (s : P ⟶ Topology.Prism.interval) :
    LabeledBoundary.Composition (Height P) a b p q :=
  retime t (fun w => interpolate s w.height (orderGap P t.order w.i))
    ((t.pairwiseSeparated.and (orderGaps _ t.distinct)).imp (fun h => interpolate_away s h.1 h.2))

lemma erase_interpolateHeight (s : P ⟶ Topology.Prism.interval) :
    (interpolateHeight t s).erase = t.erase :=
  LabeledBoundary.Composition.ext List.map_map

lemma interpolateHeight_zero : interpolateHeight t (Topology.Prism.const _ 0) = t :=
  LabeledBoundary.Composition.ext (Eq.trans (List.map_congr_left fun w _ =>
    congrArg (InputRect.mk w.i w.f) (interpolate_zero ..)) (List.map_id _))

lemma interpolateHeight_one :
    interpolateHeight t (Topology.Prism.const _ 1) = standardHeight P t.erase := by
  apply LabeledBoundary.Composition.ext
  simp only [standardHeight, retime, LabeledBoundary.Composition.erase, Composition.order_map]
  simp only [Composition.map, List.map_map]
  exact List.map_congr_left fun w _ => congrArg (InputRect.mk w.i w.f) (interpolate_one ..)

lemma pull_interpolateHeight (r : Q ⟶ P) (s : P ⟶ Topology.Prism.interval) :
    (interpolateHeight t s).pull r = interpolateHeight (t.pull r) (r ≫ s) := by
  apply LabeledBoundary.Composition.ext
  simp only [interpolateHeight, retime, LabeledBoundary.Composition.pull, Composition.order_map]
  simp only [Composition.map, List.map_map]
  rfl

end HeightHomotopy

universe u
variable {I : Type u}

open HeightHomotopy in
def deformation (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2) :
    TermContraction (forgetHeights h S) where
  colors _ a := ⟨⟨a.i, a.s, a.t⟩, rfl⟩
  terms p _ _ t := ⟨standardHeight p.unop (read t), erase_standardHeight _ (read t)⟩
  homotopy t := interpolateHeight (read t)
  pull r _ _ t := pull_interpolateHeight (read t) r.unop
  image t := erase_interpolateHeight (read t)
  zero t := interpolateHeight_zero (read t)
  one t u e := ((interpolateHeight_one (read t)).trans (congrArg (standardHeight _) e)).trans (interpolateHeight_one (read u)).symm

end LabeledBoundary

end

end OAI.Geometry.Skein.Cylinder
