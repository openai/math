module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Lift
public import OAI.NumberTheory.Langlands.BlochKato.SR.Note
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky

/-!

# Lightboxes at a venue

Unrestricted (front) window for the gap transfer and compact-ribbon
window for gap transfer and assays. The window measures (used to
normalize ray assays) here have mass equal to the area of the ribbon.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

/-- Rays: front (the product sampler) or a ribbon. -/
abbrev Screen.Camera (T : Screen B S) := Option (Ribbon T.music)

def negative (f : T.Camera) : T.Camera := f.map Ribbon.mirror

def area : T.Camera → ℝ
  | none => 1
  | some r => r.area

theorem area_pos (f : T.Camera) : 0 < area f := by cases f; exact zero_lt_one; exact Ribbon.area_pos _

private lemma boxfin {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} (C : Lightbox R) :
    IsProbabilityMeasure C.axis ∧ IsProbabilityMeasure C.front ∧ IsFiniteMeasure C.front ∧
    ∀ r, IsFiniteMeasure (C.window r) := by
  exact ⟨inferInstance,inferInstance,inferInstance,fun _ => inferInstance⟩

namespace Venue
variable (A : Venue T)

/-- Local phase data of a word. -/
abbrev light (i : T.I) : Lightbox T.music where
  G := T.Gr i
  p := A.p
  phi := B.C.phi (T.k i) A.p
  tr := B.C.tr (T.k i)
  onto := B.C.tr_surjective (T.k i)

abbrev Arm (i : T.I) := (A.light i).Arm
abbrev Face (i : T.I) := (A.light i).Face
abbrev axisLaw (i : T.I) := (A.light i).axis

def fits : T.Camera → Prop
  | none => True
  | some r => ∀ i, r.Fits (A.light i)

def window : T.Camera → Window A
  | none => ⟨fun _ => Set.univ, fun _ _ => 0, logPrime A.p ^ 2⟩
  | some r => ⟨fun i => (A.light i).event r, fun i => (A.light i).slip r,
      logPrime A.p * r.area⟩

def factor : T.Camera → ℝ
  | none => logPrime A.p ^ 2
  | some _ => logPrime A.p

def rayLaw : T.Camera → ∀ i, Measure (A.Face i)
  | none, i => (A.light i).front
  | some r, i => (A.light i).window r

theorem factor_pos (f) : 0 < A.factor f := by
  cases f
  · exact pow_pos (logPrime_pos _) 2
  · exact logPrime_pos _

theorem camera_mass (f) : (A.window f).mass = A.factor f * area f := by
  cases f <;> simp [window, factor, area]

theorem factor_law (f i) : ENNReal.ofReal (A.factor f) • A.rayLaw f i =
    (legMeasure ..).restrict ((A.window f).event i) := by
  cases f
  · rw [window, Measure.restrict_univ]
    exact (A.light i).front_scale
  · exact (A.light i).window_scale _

instance (i) : IsProbabilityMeasure (A.axisLaw i) := (boxfin (A.light i)).1

instance (f i) : IsFiniteMeasure (A.rayLaw f i) := by
  cases f
  · exact (boxfin (A.light i)).2.2.1
  · rename_i r
    exact (boxfin (A.light i)).2.2.2 r

theorem fits_neg {f} (h : A.fits f) : A.fits (negative f) := by
  cases f; exact h; exact fun i => (h i).mirror

theorem fold {f} (h : A.fits f) (i) : A.rayLaw f i Set.univ = ENNReal.ofReal (area f) := by
  cases f
  · rw [area, ENNReal.ofReal_one]; exact (boxfin (A.light i)).2.1.measure_univ
  · exact (A.light i).window_univ (h i).width

theorem valid {f} (h : A.fits f) : (A.window f).Valid where
  event i := by cases f; exact MeasurableSet.univ; exact (A.light i).meas_event _
  idx i := by cases f; exact measurable_const; exact (A.light i).meas_slip (h i).width
  pos := by rw [camera_mass]; exact mul_pos (A.factor_pos _) (area_pos _)
  mass i := by
    rw [Measure.real, ← Measure.restrict_apply_univ, ← factor_law,
      Measure.smul_apply, A.fold h, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (A.factor_pos _).le, ENNReal.toReal_ofReal (area_pos _).le,
      camera_mass]

theorem wing {f} (h : A.fits f) (i b) :
    MeasurePreserving ((A.light i).coord b) (A.rayLaw f i)
      (ENNReal.ofReal (area f) • A.axisLaw i) := by
  cases f
  · rw [area, ENNReal.ofReal_one, one_smul]; exact (A.light i).front_coord b
  · exact (A.light i).window_coord (h i).width b

theorem swap (f i) : MeasurePreserving Prod.swap (A.rayLaw f i) (A.rayLaw (negative f) i) := by
  cases f; exact (A.light i).front_swap; exact (A.light i).window_swap _

/-- Ribbon ray law, in units of pitch. -/
abbrev film (r : Ribbon T.music) := A.rayLaw (some r)

abbrev mount (r : Ribbon T.music) := (A.window (some r)).event
abbrev pose (r : Ribbon T.music) := (A.window (some r)).leg

variable {r : Ribbon T.music}

theorem film_leg (h : A.fits (some r)) (i) :
    MeasurePreserving (A.pose r i) (A.film r i) ((A.light i).clockSlot r) :=
  (A.light i).window_pose (h i).width

theorem film_univ (h : A.fits (some r)) (i) : (A.film r i).real Set.univ = r.area := by
  rw [Measure.real,A.fold h,area,ENNReal.toReal_ofReal r.area_pos.le]

theorem film_factor (r i) : ENNReal.ofReal (logPrime A.p) • A.film r i =
    (legMeasure ..).restrict (A.mount r i) := A.factor_law (some r) i

theorem film_mem (r i) : ∀ᵐ z ∂A.film r i, z ∈ A.mount r i :=
  (A.light i).window_mem r

theorem pose_mem (r i) {z} (m : z ∈ A.mount r i) : T.blur i (A.pose r i z) ∈ r.band :=
  (A.light i).pose_mem r m

/-- Other legs cannot hit even the wider belt. -/
theorem isolation {b : Ribbon T.music} (h : A.fits (some b)) (sub : r.band ⊆ b.band)
    {i z} (m : z ∈ A.mount r i) {n}
    (k : n ≠ (A.window (some r)).idx i z) :
    T.blur i (T.leg i n z) ∉ b.band :=
  fun hn => k (((A.light i).slip_eq (h i).width hn).symm.trans
    ((A.light i).slip_eq (h i).width (sub (A.pose_mem r i m))))

theorem shrink {b : Ribbon T.music} (h : A.fits (some b)) (sub : r.band ⊆ b.band) :
    A.fits (some r) := by
  have i : Set.Ioo r.lo r.hi ⊆ Set.Ioo b.lo b.hi :=
    fun x hx => (sub (a := (Multiplicative.ofAdd x,r.hue)) ⟨hx,rfl⟩).1
  obtain ⟨l,u⟩ := (Set.Ioo_subset_Ioo_iff r.lt).mp i
  exact fun j => ⟨(h j).lo.trans l, u.trans (h j).hi,
    lt_of_le_of_lt (sub_le_sub u l) (h j).width⟩

end Venue

namespace Sky
variable (Y : Sky T)

theorem fits (y : Y.Stable) (f : T.Camera) :
    ∀ᶠ p in Y.U.f, (Y.A p).toVenue.fits f := by
  cases f
  · exact Eventually.of_forall fun _ => trivial
  rename_i r
  have l : Tendsto (fun p => logPrime (Y.A p).p) Y.U.f atTop :=
    y.P.congr' (Eventually.of_forall fun p => (y.arena p).prime)
  filter_upwards [l.eventually (eventually_ge_atTop (-r.lo)), l.eventually (eventually_ge_atTop r.hi),
    l.eventually (eventually_gt_atTop r.width)] with p lo hi w
  exact fun _ => ⟨neg_le.mp lo,hi,w⟩

end Sky

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!

# Core window of an assay

The disjoint family of slot events and its union. We work in pitch
units (areas). Also the mirrored event for a vertical gap query.

-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable (A : Venue T)

variable {v : Bool} {t : ℝ}

variable (h : Harvest T.music v t)

theorem Harvest.belt_sub (j) : (h.pod j).core.band ⊆ h.belt.band :=
  (h.pod j).nest.sub.trans (h.sub _)

namespace Venue

abbrev HasRoom := A.fits (some h.belt)

abbrev slot (j) := A.mount (h.pod j).core
abbrev slotLaw (j) := A.film (h.pod j).core

def field (i : T.I) := ⋃ j, A.slot h j i

def fieldLaw (i : T.I) := ∑ j, A.slotLaw h j i

def fieldMirror : Window A where
  event i := Prod.swap ⁻¹' A.field h i
  idx := fun _ _ => 0
  mass := logPrime A.p * h.yield

lemma slot_meas (j i) : MeasurableSet (A.slot h j i) :=
  (A.light i).meas_event _

lemma field_meas (i) : MeasurableSet (A.field h i) :=
  MeasurableSet.iUnion fun j => A.slot_meas h j i

namespace HasRoom
variable {h A} (r : A.HasRoom h)
include r

theorem fits_core (j) : A.fits (some (h.pod j).core) :=
  A.shrink r (h.belt_sub j)

theorem fits_coat (j) : A.fits (some (h.pod j).coat) :=
  A.shrink r (h.sub j)

theorem slots (i) : Pairwise (Function.onFun Disjoint (fun j => A.slot h j i)) :=
  fun _ _ ne => (A.light i).events_disjoint (r i).width (h.belt_sub _) (h.belt_sub _)
    ((h.apart ne).mono (h.pod _).nest.sub (h.pod _).nest.sub)

/-- Measure restriction in terms of the mounded slot laws. -/
theorem restrict (i) :
    (legMeasure ..).restrict (A.field h i) =
      ENNReal.ofReal (logPrime A.p) • A.fieldLaw h i := by
  rw [fieldLaw, Finset.smul_sum]
  have e := Measure.restrict_iUnion (μ := legMeasure ..) (r.slots i) (fun j => A.slot_meas h j i)
  rw [field,e]
  simp_rw [slotLaw,A.film_factor]
  exact Measure.sum_fintype _

theorem total (i) : A.fieldLaw h i Set.univ = ENNReal.ofReal h.yield := by
  rw [fieldLaw, Measure.finsetSum_apply, Harvest.yield,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => (h.pod _).core.area_pos.le)]
  exact Finset.sum_congr rfl (fun j _ => A.fold (r.fits_core j) i)

theorem mass (i) :
    (legMeasure ..).real (A.field h i) = logPrime A.p * h.yield := by
  rw [Measure.real,←Measure.restrict_apply_univ,r.restrict,
    Measure.smul_apply,r.total,smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (logPrime_pos A.p).le,ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun _ _ => (h.pod _).core.area_pos.le

theorem mirror (hy : 0 < h.yield) : (A.fieldMirror h).Valid where
  event i := (A.field_meas h i).preimage measurable_swap
  idx _ := measurable_const
  pos := mul_pos (logPrime_pos _) hy
  mass i := by
    have p : MeasurePreserving Prod.swap (legMeasure (T.Gr i) A.p)
        (legMeasure (T.Gr i) A.p) := Measure.measurePreserving_swap
    change (legMeasure ..).real (Prod.swap ⁻¹' A.field h i) = _
    rw [Measure.real,p.measure_preimage (A.field_meas _ _).nullMeasurableSet]
    exact r.mass i

/-- For use in mirror echo bounds. -/
theorem mirror_law (i) :
    MeasurePreserving Prod.swap ((legMeasure ..).restrict ((A.fieldMirror h).event i))
      (ENNReal.ofReal (logPrime A.p) • A.fieldLaw h i) := by
  rw [← r.restrict]
  exact Measure.measurePreserving_swap.restrict_preimage (A.field_meas _ _)

/-- On a slot event, a leg at any index with position in any coat must be the unique leg
and the coat must be the slot's own. -/
theorem through {j i z} (hz : z ∈ A.slot h j i) {n k}
    (active : (h.pod k).f (T.blur i (T.leg i n z)) ≠ 0) :
    n = (A.window (some (h.pod j).core)).idx i z ∧ k = j := by
  have m := (h.pod k).supp _ active
  obtain rfl : n = (A.window (some (h.pod j).core)).idx i z := not_ne_iff.mp fun ne =>
    A.isolation r (h.belt_sub j) hz ne (h.sub k m)
  refine ⟨rfl, not_ne_iff.mp fun ne => Set.disjoint_left.mp (h.apart ne) m ?_⟩
  exact (h.pod j).nest.sub (A.pose_mem _ _ hz)


/-- Active integration. The usual example is an observable on the event
assembled using different formulae for each slot. -/
theorem field_integral {i} (g : A.Face i → ℝ) (g' : h.I → A.Face i → ℝ)
    (ht : ∀ j, Integrable (g' j) (A.slotLaw h j i))
    (hm : ∀ j z, z ∈ A.slot h j i → g z = g' j z) :
    IntegrableOn g (A.field h i) (legMeasure ..) ∧
    ∫ z in A.field h i, g z ∂legMeasure .. =
      logPrime A.p * ∑ j, ∫ z, g' j z ∂A.slotLaw h j i := by
  have e j : g =ᵐ[A.slotLaw h j i] g' j := (A.film_mem _ i).mono (fun z => hm j z)
  have s (j) (_ : j ∈ Finset.univ) := (ht j).congr (e j).symm
  rw [IntegrableOn,r.restrict, integral_smul_measure, ENNReal.toReal_ofReal (logPrime_pos _).le,
    smul_eq_mul, fieldLaw, integral_finsetSum_measure s]
  refine ⟨(integrable_finsetSum_measure.mpr s).smul_measure (by simp),?_⟩
  congr 1
  exact Finset.sum_congr rfl (fun j _ => integral_congr_ae (e j))

theorem wingLaw (i b) :
    MeasurePreserving ((A.light i).coord b) (A.fieldLaw h i)
      (ENNReal.ofReal h.yield • A.axisLaw i) := by
  refine ⟨(A.light i).meas_coord b,?_⟩
  ext s sm
  rw [fieldLaw, Measure.map_apply ((A.light i).meas_coord b) sm, Measure.finsetSum_apply,
    Harvest.yield, ENNReal.ofReal_sum_of_nonneg (fun _ _ => (h.pod _).core.area_pos.le),
    Finset.sum_smul, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl (fun j _ => (A.wing (r.fits_core j) i b).measure_preimage
    sm.nullMeasurableSet)

end HasRoom
end Venue
end OAI.NumberTheory.Langlands.BlochKato.SR
