module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory
open scoped ENNReal

namespace BSD.P3
open P2

variable {p : Nat.Primes}

def Phase.period (p : Nat.Primes) : ℝ := Real.log p

lemma Phase.period_pos (p : Nat.Primes) : 0 < period p :=
  Real.log_pos (by exact_mod_cast p.2.one_lt)
namespace WeilGroup
open Phase (period period_pos)

/-- The right action on the absolute time axis uses the chosen prolongation
and arithmetic Frobenius. -/
def deck : WeilGroup p →ₜ* TimeAxis where
  toFun w := ⟨w.deg * period p, (ratPlace p).loc (gal w)⟩
  map_one' := TimeType.ext (by simp) (by simp)
  map_mul' _ _ := TimeType.ext (by simp [add_mul]) (by simp)
  continuous_toFun := TimeType.continuous_mk
    ((continuous_of_discreteTopology.comp continuous_deg).mul continuous_const)
    ((ratPlace p).loc.continuous.comp gal.continuous)

@[simp] lemma deck_t (w : WeilGroup p) : (deck w).t = w.deg * period p := rfl

@[simp] lemma deck_g (w : WeilGroup p) :
    (deck w).g = (ratPlace p).loc (gal w) := rfl

lemma proper_deck : IsProperMap (deck (p := p)) := by
  apply isProperMap_of_comp_of_t2 (f := deck) deck.continuous (TimeType.continuous_t.div_const (period p))
  have e : (fun z : TimeAxis ↦ z.t / period p) ∘ deck (p := p) = Int.cast ∘ deg := by
    ext w; simp [(period_pos p).ne']
  rw [e]
  exact Int.isClosedEmbedding_coe_real.isProperMap.comp proper_deg

end WeilGroup

def imageWeil (p : Nat.Primes) : Subgroup TimeAxis :=
  (WeilGroup.deck (p := p)).toMonoidHom.range

instance : IsClosed (imageWeil p : Set TimeAxis) :=
  WeilGroup.proper_deck.isClosedMap.isClosed_range

/-- Absolute phase space. -/
def Phase (p : Nat.Primes) := TimeAxis ⧸ imageWeil p
deriving Inhabited, TopologicalSpace, T2Space, SecondCountableTopology,
  MeasurableSpace, MulAction TimeAxis, ContinuousSMul TimeAxis

instance : BorelSpace (Phase p) := by
  have : PolishSpace GQ := by
    let := TopologicalSpace.metrizableSpaceMetric GQ
    infer_instance
  have : PolishSpace TimeAxis := TimeType.homeo.isClosedEmbedding.polishSpace
  exact inferInstanceAs (BorelSpace (TimeAxis ⧸ imageWeil p))

namespace Phase

def of (p : Nat.Primes) : TimeAxis → Phase p := QuotientGroup.mk

theorem isOpenQuotientMap_of : IsOpenQuotientMap (of p) :=
  QuotientGroup.isOpenQuotientMap_mk

@[fun_prop] theorem continuous_of : Continuous (of p) :=
  isOpenQuotientMap_of.continuous

@[fun_prop] theorem measurable_of : Measurable (of p) :=
  continuous_of.measurable

theorem of_surjective : Function.Surjective (of p) := QuotientGroup.mk_surjective

open WeilGroup

@[simp] lemma smul_of (x y : TimeAxis) : x • of p y = of p (x * y) := rfl

lemma of_eq {x y : TimeAxis} :
    of p x = of p y ↔ ∃ w : WeilGroup p, y = x * deck w := by
  refine QuotientGroup.eq.trans ?_
  change (∃ w : WeilGroup p, deck w = x⁻¹ * y) ↔ _
  exact exists_congr fun _ ↦ eq_inv_mul_iff_mul_eq.trans eq_comm

@[simp] lemma of_mul_deck (x : TimeAxis) (w : WeilGroup p) :
    of p (x * deck w) = of p x :=
  (of_eq.mpr ⟨w, rfl⟩).symm

lemma exists_of_mem (q : Phase p) (a : ℝ) :
    ∃ x : TimeAxis, x.t ∈ Ico a (a + period p) ∧ of p x = q := by
  obtain ⟨x, rfl⟩ := of_surjective q
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (period_pos p) x.t a
  exact ⟨_, by simpa using hn, of_mul_deck x (frob p ^ n)⟩

lemma deg_eq_zero_of_mem {x : TimeAxis} {w : WeilGroup p} {a : ℝ}
    (hx : x.t ∈ Ico a (a + period p))
    (hy : (x * deck w).t ∈ Ico a (a + period p)) :
    w.deg = 0 :=
  (existsUnique_add_zsmul_mem_Ico (period_pos p) x.t a).unique
    (by simpa using hy) (by simpa using hx)

lemma of_eq_on {x y : TimeAxis} {a : ℝ}
    (hx : x.t ∈ Ico a (a + period p)) (hy : y.t ∈ Ico a (a + period p)) :
    of p x = of p y ↔ x.t = y.t ∧ x.g⁻¹ * y.g ∈ (ratPlace p).inertia := by
  rw [of_eq]
  constructor
  · rintro ⟨w, rfl⟩
    have h := deg_eq_zero_of_mem hx hy
    exact ⟨by simp [h], _, gal_mem w h, by simp⟩
  · rintro ⟨ht, i, hi, hg⟩
    refine ⟨ofInertia ⟨i, hi⟩, TimeType.ext (by simp [ht]) ?_⟩
    change (ratPlace p).loc i = _ at hg
    simp [hg]

instance : CompactSpace (Phase p) where
  isCompact_univ := by
    let f (x : ℝ × GQ) := of p ⟨x.1, x.2⟩
    have e : univ = f '' (Icc 0 (period p) ×ˢ univ) := by
      refine Subset.antisymm (fun q _ ↦ ?_) (subset_univ _)
      obtain ⟨⟨t,g⟩, h, rfl⟩ := exists_of_mem q 0
      rw [zero_add] at h
      exact ⟨(t,g), ⟨Ico_subset_Icc_self h, trivial⟩, rfl⟩
    rw [e]
    exact (isCompact_Icc.prod isCompact_univ).image
      (continuous_of.comp TimeType.homeo.symm.continuous)

instance : PolishSpace (Phase p) := by
  let := TopologicalSpace.metrizableSpaceMetric (Phase p)
  infer_instance

/-- Descend from the axis. -/
def lift {α : Sort*} (f : TimeAxis → α)
    (h : ∀ x (w : WeilGroup p), f (x * deck w) = f x) :
    Phase p → α :=
  Quotient.lift f (by
    intro x y hxy
    obtain ⟨w, rfl⟩ := (of_eq (p := p)).mp (Quotient.sound hxy)
    exact (h x w).symm)

@[simp] lemma lift_of {α : Sort*} (f : TimeAxis → α) (h) (x : TimeAxis) :
    lift f h (of p x) = f x := rfl

lemma continuous_iff {α : Type*} [TopologicalSpace α] {f : Phase p → α} :
    Continuous f ↔ Continuous (f ∘ of p) :=
  isOpenQuotientMap_of.isQuotientMap.continuous_iff

lemma measurable_iff {α : Type*} [MeasurableSpace α] {f : Phase p → α} :
    Measurable f ↔ Measurable (f ∘ of p) := Iff.rfl

/-- Time reading in a window with specified start. -/
def timeFrom (a : ℝ) : Phase p → ℝ :=
  lift (fun x ↦ toIcoMod (period_pos p) a x.t)
    (fun _ _ ↦ by simp)

@[fun_prop] theorem measurable_timeFrom (a : ℝ) :
    Measurable (timeFrom (p := p) a) := by
  rw [measurable_iff]
  change Measurable (fun x : TimeAxis ↦ toIcoMod (period_pos p) a x.t)
  simp only [toIcoMod, toIcoDiv_eq_floor, zsmul_eq_mul]
  have := (TimeType.continuous_t (G := GQ)).measurable
  exact this.sub (((measurable_of_countable (Int.cast (R := ℝ))).comp
    (Int.floor_mono.measurable.comp ((this.sub_const a).div_const _))).mul_const _)

lemma timeFrom_mem (a : ℝ) (q : Phase p) :
    timeFrom a q ∈ Ico a (a + period p) := by
  obtain ⟨x, rfl⟩ := of_surjective q
  exact toIcoMod_mem_Ico _ _ _

lemma timeFrom_of (a : ℝ) (x : TimeAxis) :
    timeFrom a (of p x) = toIcoMod (period_pos p) a x.t := rfl

lemma timeFrom_of_eq {a : ℝ} {x : TimeAxis} (h : x.t ∈ Ico a (a + period p)) :
    timeFrom a (of p x) = x.t :=
  (toIcoMod_eq_self _).mpr h

/-- Time reading in the standard window. -/
def time : Phase p → ℝ := timeFrom 0

@[fun_prop] theorem measurable_time : Measurable (time (p := p)) :=
  measurable_timeFrom _

lemma time_mem (q : Phase p) : q.time ∈ Ico 0 (period p) := by
  simpa [time] using timeFrom_mem 0 q

lemma time_of (x : TimeAxis) : time (of p x) = toIcoMod (period_pos p) 0 x.t := rfl

lemma time_of_eq {x : TimeAxis} (h : x.t ∈ Ico 0 (period p)) : time (of p x) = x.t :=
  timeFrom_of_eq (by simpa)

def uniform (p : Nat.Primes) (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (period p))⁻¹ • volume.restrict (Ico a (a + period p))

instance (a : ℝ) : IsProbabilityMeasure (uniform p a) where
  measure_univ := by
    simp [uniform, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (period_pos p)).ne' ENNReal.ofReal_ne_top]

instance (a : ℝ) : NullSingletonClass (uniform p a) := by
  constructor
  intro t
  rw [uniform, Measure.smul_apply, measure_singleton, smul_zero]

theorem ae_uniform (a : ℝ) :
    ∀ᵐ t ∂uniform p a, t ∈ Ico a (a + period p) := by
  rw [ae_iff]
  change uniform p a (Ico a (a + period p))ᶜ = 0
  simp [uniform]

def chart (p : Nat.Primes) : ℝ × GQ → Phase p :=
  of p ∘ TimeType.homeo.symm

lemma chart_apply (x : ℝ × GQ) : chart p x = of p ⟨x.1, x.2⟩ := rfl

@[fun_prop] lemma continuous_chart : Continuous (chart p) :=
  continuous_of.comp TimeType.homeo.symm.continuous

@[fun_prop] lemma measurable_chart : Measurable (chart p) := continuous_chart.measurable

instance : MeasureSpace (Phase p) where
  volume := Measure.map (chart p) ((uniform p 0).prod (TimeType.haarProb GQ))

abbrev probability (p : Nat.Primes) : Measure (Phase p) := volume

lemma measurePreserving_chart :
    MeasurePreserving (chart p) ((uniform p 0).prod (TimeType.haarProb GQ)) volume :=
  ⟨measurable_chart, rfl⟩

instance : IsProbabilityMeasure (volume : Measure (Phase p)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_chart.aemeasurable).mpr inferInstance

theorem measurePreserving_time :
    MeasurePreserving (time (p := p)) volume (uniform p 0) := by
  refine ⟨measurable_time, ?_⟩
  rw [← measurePreserving_chart.map_eq, Measure.map_map measurable_time measurable_chart]
  refine (Measure.map_congr ?_).trans measurePreserving_fst.map_eq
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_uniform (p := p) 0)]
    with x hx
  exact timeFrom_of_eq hx

instance : NullSingletonClass (volume : Measure (Phase p)) := by
  constructor
  intro q
  refine measure_mono_null (t := time ⁻¹' {q.time}) (singleton_subset_iff.mpr rfl) ?_
  rw [measurePreserving_time.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact measure_singleton _

end Phase
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
