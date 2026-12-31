module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Harvest
public import OAI.NumberTheory.Langlands.PrimePhaseSpace
import OAI.NumberTheory.Langlands.PhaseUnfold
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Unfolded ribbons

At a prime, `window` restricts the phase-pair law to the event of a leg
in the indicated pitch/color ribbon, with a single factor of inverse log
prime. Its mass equals the area of the ribbon if narrow.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory
open scoped ENNReal

open Set TimeGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Lightbox (R : Spectrum ι) where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [second : SecondCountableTopology G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  [topGroup : IsTopologicalGroup G]
  p : Nat.Primes
  phi : G
  tr : G →ₜ* R.G
  onto : Function.Surjective tr

namespace Lightbox

attribute [instance] group top compact t2 second meas borel topGroup

variable {R : Spectrum ι} (C : Lightbox R)

abbrev Time := TimeGroup C.G
abbrev Arm := Phase C.G C.p
abbrev Face := PhasePair C.G C.p

abbrev blur := TimeGroup.map C.tr

abbrev leg := phaseLeg (p := C.p) C.phi

abbrev coord (b : Bool) (x : C.Face) := if b then x.2 else x.1
abbrev path (b : Bool) (x : ℤ × C.Face) := (C.leg x.1 x.2, C.coord b x.2)
abbrev span : ℝ := logPrime C.p

abbrev sideLaw := phaseMeasure C.G C.p
abbrev rootLaw := legMeasure C.G C.p
abbrev clock := kappa C.G

lemma span_pos : 0 < C.span := logPrime_pos _

lemma projection_core (b) :
    MeasurePreserving (C.path b) (Measure.count.prod C.rootLaw)
      (C.clock.prod C.sideLaw) := measurePreserving_phaseRun ..

def axis : Measure C.Arm :=
  ENNReal.ofReal C.span⁻¹ • C.sideLaw

instance : IsProbabilityMeasure C.axis := by
  constructor
  simp only [axis,sideLaw,Measure.smul_apply,phaseMeasure_univ,smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr C.span_pos.le),span,
    inv_mul_cancel₀ (logPrime_pos _).ne', ENNReal.ofReal_one]

def front : Measure C.Face := C.axis.prod C.axis

instance : IsProbabilityMeasure C.front := by unfold front; infer_instance

lemma axis_scale : ENNReal.ofReal C.span • C.axis = C.sideLaw := by
  rw [axis,smul_smul,← ENNReal.ofReal_mul C.span_pos.le,mul_inv_cancel₀ C.span_pos.ne']; simp

lemma front_scale : ENNReal.ofReal (C.span^2) • C.front = C.rootLaw := by
  rw [front,rootLaw,legMeasure]
  change _ = C.sideLaw.prod C.sideLaw
  rw [sq,ENNReal.ofReal_mul C.span_pos.le]
  symm
  apply Measure.prod_eq
  intro s t _ _
  rw [← C.axis_scale]
  simp [mul_mul_mul_comm]

variable (r : Ribbon R)

def times : Set C.Time := C.blur ⁻¹' r.band

lemma meas_times : MeasurableSet (C.times r) :=
  r.meas.preimage C.blur.continuous.measurable

def event : Set C.Face := ⋃ n, C.leg n ⁻¹' C.times r

lemma meas_event : MeasurableSet (C.event r) :=
  MeasurableSet.iUnion (fun _ => (C.meas_times r).preimage (continuous_phaseLeg ..).measurable)

open scoped Classical in
def slip (x : C.Face) : ℤ :=
  if h : x ∈ C.event r then (mem_iUnion.mp h).choose else 0

def pose (x : C.Face) : C.Time := C.leg (C.slip r x) x

lemma pose_mem {x} (hx : x ∈ C.event r) : C.pose r x ∈ C.times r := by
  rw [pose,slip,dite_eq_left hx]
  exact (mem_iUnion.mp hx).choose_spec

def clockSlot : Measure C.Time := C.clock.restrict (C.times r)

lemma clockSlot_univ : C.clockSlot r univ = ENNReal.ofReal r.area := by
  simp only [clockSlot, Measure.restrict_apply_univ]
  exact ((kappa_preserving C.tr C.onto).measure_preimage
    r.meas.nullMeasurableSet).trans r.measure_band

instance : IsFiniteMeasure (C.clockSlot r) :=
  ⟨by rw [C.clockSlot_univ]; simp⟩

def window : Measure C.Face := ENNReal.ofReal C.span⁻¹ • C.rootLaw.restrict (C.event r)

lemma window_scale : ENNReal.ofReal C.span • C.window r = C.rootLaw.restrict (C.event r) := by
  rw [window,smul_smul,← ENNReal.ofReal_mul C.span_pos.le,mul_inv_cancel₀ C.span_pos.ne']; simp

instance : IsFiniteMeasure (C.window r) :=
  ⟨by
    rw [window,Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

lemma window_mem : ∀ᵐ x ∂C.window r, x ∈ C.event r := by
  simp [ae_iff,window,Measure.restrict_apply' (C.meas_event r),← compl_ofPred]

lemma event_swap : Prod.swap ⁻¹' C.event r.mirror = C.event r := by
  ext x
  simp only [event,mem_preimage,mem_iUnion]
  rw [neg_surjective.exists]
  simp only [leg,phaseLeg_swap,times,mem_preimage,map_inv,Ribbon.mem_mirror]

lemma window_swap : MeasurePreserving Prod.swap (C.window r) (C.window r.mirror) := by
  have p : MeasurePreserving Prod.swap C.rootLaw C.rootLaw := Measure.measurePreserving_swap
  rw [window,window, ← C.event_swap r]
  exact (p.restrict_preimage (C.meas_event _)).smul_measure _

variable {r} (h : r.width < C.span)
include h

lemma slip_eq {x n} (m : C.leg n x ∈ C.times r) : C.slip r x = n :=
  phaseLeg_unique C.p C.phi x h
    (Ioo_subset_Icc_self (C.pose_mem r (mem_iUnion.mpr ⟨n,m⟩)).1)
    (Ioo_subset_Icc_self m.1)

lemma pose_eq {x n} (m : C.leg n x ∈ C.times r) : C.pose r x = C.leg n x := by
  rw [pose,C.slip_eq h m]

lemma meas_slip : Measurable (C.slip r) := by
  intro t _
  rw [← Set.biUnion_of_singleton t,preimage_iUnion]
  refine MeasurableSet.iUnion fun n => ?_
  rw [preimage_iUnion]
  refine MeasurableSet.iUnion fun _ => ?_
  have : C.slip r ⁻¹' {n} = C.leg n ⁻¹' C.times r ∪
      (C.event r)ᶜ ∩ ((fun _ => (0 : ℤ)) ⁻¹' {n}) := by
    ext x
    change (C.slip r x = n) ↔ (_ ∨ _)
    constructor
    · rintro rfl
      by_cases hx : x ∈ C.event r
      · exact .inl (C.pose_mem _ hx)
      · exact .inr ⟨hx, show 0 = _ from by rw [slip,dite_eq_right hx]⟩
    · rintro (a | ⟨b,c⟩)
      · exact C.slip_eq h a
      · rw [slip,dite_eq_right b]; exact c
  rw [this]
  exact ((C.meas_times r).preimage (continuous_phaseLeg ..).measurable).union
    ((C.meas_event r).compl.inter ((measurableSet_singleton _).preimage measurable_const))

lemma pose_preimage_on (s : Set C.Time) :
    C.pose r ⁻¹' s ∩ C.event r = ⋃ n, C.leg n ⁻¹' (s ∩ C.times r) := by
  ext x
  rw [mem_iUnion]
  refine ⟨fun e => ⟨_,e.1,C.pose_mem r e.2⟩,?_⟩
  rintro ⟨n,e,m⟩
  exact ⟨show C.pose r x ∈ s by rw [C.pose_eq h m]; exact e,mem_iUnion.mpr ⟨n,m⟩⟩

lemma meas_pose : Measurable (C.pose r) := by
  intro s hs
  have k : C.pose r ⁻¹' s ∩ (C.event r)ᶜ = C.leg 0 ⁻¹' s ∩ (C.event r)ᶜ := by
    ext x
    by_cases m : x ∈ C.event r <;> simp [pose,slip,m]
  rw [← inter_union_compl (C.pose r ⁻¹' s) (C.event r), k, C.pose_preimage_on h]
  exact (MeasurableSet.iUnion fun _ => (hs.inter (C.meas_times r)).preimage
    (continuous_phaseLeg ..).measurable).union
    ((hs.preimage (continuous_phaseLeg ..).measurable).inter (C.meas_event r).compl)

omit h in
lemma meas_coord (b : Bool) : Measurable (C.coord b) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd

lemma window_rect (b : Bool) {s : Set C.Time} {t : Set C.Arm}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    C.window r (C.coord b ⁻¹' t ∩ C.pose r ⁻¹' s) =
      C.axis t * C.clockSlot r s := by
  let d (n : ℤ) := C.coord b ⁻¹' t ∩ C.leg n ⁻¹' (s ∩ C.times r)
  have md n : MeasurableSet (d n) := (ht.preimage (C.meas_coord b)).inter
    ((hs.inter (C.meas_times r)).preimage (continuous_phaseLeg ..).measurable)
  have pd : Pairwise (Function.onFun Disjoint d) := fun _ _ ne =>
    Set.disjoint_left.mpr fun _ a b => ne ((C.slip_eq h a.2.2).symm.trans (C.slip_eq h b.2.2))
  have path := C.projection_core b
  let u := (s ∩ C.times r) ×ˢ t
  have mu : MeasurableSet u := (hs.inter (C.meas_times r)).prod ht
  have hu := path.measure_preimage mu.nullMeasurableSet
  rw [Measure.prod_apply (mu.preimage path.measurable),lintegral_count, Measure.prod_prod] at hu
  have sum : ∑' n, C.rootLaw (d n) = C.clock (s ∩ C.times r) * C.sideLaw t := by
    refine (tsum_congr ?_).trans hu
    intro n
    congr 1
    ext
    exact and_comm
  rw [window,Measure.smul_apply,Measure.restrict_apply' (C.meas_event r),
    inter_assoc,C.pose_preimage_on h,inter_iUnion,measure_iUnion pd md,sum,
    axis,Measure.smul_apply,clockSlot,Measure.restrict_apply hs,smul_eq_mul,smul_eq_mul]
  ring

lemma window_pose : MeasurePreserving (C.pose r) (C.window r) (C.clockSlot r) := by
  refine ⟨C.meas_pose h, ?_⟩
  ext s hs
  rw [Measure.map_apply (C.meas_pose h) hs]
  simpa using C.window_rect h false hs MeasurableSet.univ

lemma window_univ : C.window r univ = ENNReal.ofReal r.area :=
  ((C.window_pose h).measure_preimage MeasurableSet.univ.nullMeasurableSet).trans
    (C.clockSlot_univ r)

lemma window_coord (b : Bool) : MeasurePreserving (C.coord b) (C.window r)
    (ENNReal.ofReal r.area • C.axis) := by
  refine ⟨C.meas_coord b,?_⟩
  ext s hs
  rw [Measure.map_apply (C.meas_coord b) hs, Measure.smul_apply, smul_eq_mul,mul_comm]
  simpa only [preimage_univ, inter_univ, C.clockSlot_univ]
    using C.window_rect h b MeasurableSet.univ hs

variable (r)
omit h

lemma front_coord (b : Bool) : MeasurePreserving (C.coord b) C.front C.axis := by
  cases b
  · exact measurePreserving_fst
  · exact measurePreserving_snd

lemma front_swap : MeasurePreserving Prod.swap C.front C.front := Measure.measurePreserving_swap

lemma slip_small (lo : -C.span ≤ r.lo) (hi : r.hi ≤ C.span)
    {x} (hx : x ∈ C.event r) : C.slip r x ∈ Icc (-1) 1 := by
  obtain ⟨a,b⟩ := (C.pose_mem r hx).1
  obtain ⟨x1,x2⟩ := x.1.prop
  obtain ⟨y1,y2⟩ := x.2.prop
  have e : (C.blur (C.pose r x)).1.toAdd =
      x.1.val.1.toAdd + C.slip r x * C.span - x.2.val.1.toAdd := phaseLeg_time ..
  have p : -2 < (C.slip r x:ℝ) := (mul_lt_mul_iff_left₀ C.span_pos).mp (by
    unfold span at *
    linarith)
  have q : (C.slip r x:ℝ) < 2 := (mul_lt_mul_iff_left₀ C.span_pos).mp (by
    unfold span at *
    linarith)
  norm_cast at p q
  exact ⟨by omega,by omega⟩

variable {r}

lemma event_sub {s} (h : s.band ⊆ r.band) : C.event s ⊆ C.event r :=
  iUnion_mono fun _ => preimage_mono (preimage_mono h)

include h
lemma events_disjoint {b d : Ribbon R} (gb : b.band ⊆ r.band) (gd : d.band ⊆ r.band)
    (dj : Disjoint b.band d.band) : Disjoint (C.event b) (C.event d) := by
  apply Set.disjoint_left.mpr
  intro x hb hd
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  obtain ⟨j,hj⟩ := mem_iUnion.mp hd
  obtain rfl : i = j := (C.slip_eq h (gb hi)).symm.trans (C.slip_eq h (gd hj))
  exact Set.disjoint_left.mp dj hi hj

end Lightbox
end OAI.NumberTheory.Langlands.BlochKato.SR
