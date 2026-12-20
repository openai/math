module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs
public import OAI.NumberTheory.HeckeWeil.AR.Flags
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A relation between events and cuts in an interval of a rank lattice,
respecting the lattice operations on both sides and lengths inside the
interval. Need not respect complement (and neither projection need be surjective).

Used with finite measures μ; the overall factor `scale` for the chart is
allowed to be 0. -/
structure Prechart (L : Type*) [RankLat L] (μ : Measure Ω) where
  lo : L
  hi : L
  scale : ℝ
  scale_nonneg : 0 ≤ scale
  Has : Set Ω → L → Prop
  empty : Has ∅ lo
  univ : Has Set.univ hi
  nullMeasurable {e x} : Has e x → NullMeasurableSet e μ
  len_eq {e x} : Has e x → len x = len lo + scale * μ.real e
  has_union {e x f y} : Has e x → Has f y → Has (e ∪ f) (x ⊔ y)
  has_inter {e x f y} : Has e x → Has f y → Has (e ∩ f) (x ⊓ y)

/-- A prechart closed under passage to limits, in particular nonempty countable
unions/intersections and a.e. modification. See `Prechart.extend`. -/
structure EventChart (L : Type*) [RankLat L] (μ : Measure Ω) extends Prechart L μ where
  closed {e : ℕ → Set Ω} {x : ℕ → L} {f y} :
    (∀ n, Has (e n) (x n)) →
    (∀ᵐ r ∂μ, ∀ᶠ n in atTop, r ∈ e n ↔ r ∈ f) →
    Tendsto x atTop (𝓝 y) → Has f y

variable {L : Type*} [RankLat L] {μ : Measure Ω}

/-- Event represented on a chart. -/
def Prechart.HasEvent (C : Prechart L μ) (e : Set Ω) : Prop :=
  ∃ x, C.Has e x

namespace Prechart.Has

variable {C : Prechart L μ} {e f : Set Ω} {x y : L}

lemma hasEvent (h : C.Has e x) : C.HasEvent e := ⟨x, h⟩

lemma nullMeasurable (h : C.Has e x) : NullMeasurableSet e μ := C.nullMeasurable h

lemma len_eq (h : C.Has e x) : len x = len C.lo + C.scale * μ.real e := C.len_eq h

lemma union (h : C.Has e x) (g : C.Has f y) : C.Has (e ∪ f) (x ⊔ y) :=
  C.has_union h g

lemma inter (h : C.Has e x) (g : C.Has f y) : C.Has (e ∩ f) (x ⊓ y) :=
  C.has_inter h g

lemma le (h : C.Has e x) (g : C.Has f y)
    (hef : ∀ᵐ r ∂μ, r ∈ e → r ∈ f) : x ≤ y := by
  have ae : (e ∩ f : Set Ω) =ᵐ[μ] e := by
    filter_upwards [hef] with r hr
    exact propext ⟨And.left, fun a => ⟨a, hr a⟩⟩
  rcases (inf_le_left (a := x) (b := y)).eq_or_lt with hxy | hxy
  · exact inf_eq_left.mp hxy
  · refine (strictMono_len hxy).ne ?_ |>.elim
    rw [(h.inter g).len_eq, h.len_eq, measureReal_congr ae]

lemma eq (h : C.Has e x) (g : C.Has f y)
    (hef : ∀ᵐ r ∂μ, r ∈ e ↔ r ∈ f) : x = y :=
  le_antisymm (h.le g (hef.mono fun _ hh => hh.mp)) (g.le h (hef.mono fun _ hh => hh.mpr))

lemma unique (h : C.Has e x) (g : C.Has e y) : x = y :=
  h.eq g (Eventually.of_forall fun _ => Iff.rfl)

lemma lo_le (h : C.Has e x) : C.lo ≤ x :=
  C.empty.le h (Eventually.of_forall fun _ => False.elim)

lemma le_hi (h : C.Has e x) : x ≤ C.hi :=
  h.le C.univ (Eventually.of_forall fun _ _ => trivial)

lemma congr {D : EventChart L μ} (h : D.Has e x)
    (hef : ∀ᵐ r ∂μ, r ∈ e ↔ r ∈ f) : D.Has f x :=
  D.closed (fun _ => h) (hef.mono fun _ h => Eventually.of_forall fun _ => h) tendsto_const_nhds

end Prechart.Has

/-- Read a bounded nonnegative score on a chart as a flag, scoring 0 outside the patch.
The operations of the flag cone can then be done on representatives; in particular this
presents joint coordinates on a patch. Here we use charts starting at bottom. -/
structure EventChart.Score {X : Type*} [Flags X]
    (C : EventChart (Obj X) μ) (z : Ω → ℝ) (f : X) : Prop where
  lo_bot : C.lo = ⊥
  ae_nonneg : ∀ᵐ r ∂μ, 0 ≤ z r
  bounded : ∃ b, ∀ᵐ r ∂μ, z r ≤ b
  nonneg : 0 ≤ f
  has_cut {t : ℝ} : 0 < t → C.Has {r | t ≤ z r} (cut f t)

/-- Coordinates: absolute offset `x`, age `u`, axis ages `y`. -/
abbrev Age (ι : Type*) := ℝ × ℝ × (ι → ℝ)

namespace Age

variable {ι : Type*}

abbrev x (r : Age ι) := r.1
abbrev u (r : Age ι) := r.2.1
abbrev y (r : Age ι) := r.2.2

/-- An age rectangle (half-open). Typical use: all axis lengths positive. -/
def rectangle (B : Box) (a : ι → ℝ) : Set (Age ι) :=
  {r | r.x ∈ B.oc ∧ r.u ∈ Ioc 0 B.h ∧ ∀ i, r.y i ∈ Ioc 0 (a i)}

lemma mem_rectangle {B : Box} {a : ι → ℝ} {r : Age ι} :
    r ∈ rectangle B a ↔ r.x ∈ B.oc ∧ r.u ∈ Ioc 0 B.h ∧ ∀ i, r.y i ∈ Ioc 0 (a i) :=
  Iff.rfl

/-- Uniform probability on `(0,a]` (for a positive). -/
def uniform (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (a⁻¹) • volume.restrict (Ioc 0 a)

instance (a : ℝ) : IsFiniteMeasure (uniform a) := by
  constructor
  rw [uniform, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)

variable [Fintype ι]

/-- Measure on ages, of total mass `B.mass` when all `a i` are positive. -/
def law (B : Box) (a : ι → ℝ) : Measure (Age ι) :=
  (volume.restrict B.oc).prod <|
    (volume.restrict (Ioc 0 B.h)).prod (Measure.pi fun i => uniform (a i))

instance (B : Box) (a : ι → ℝ) : IsFiniteMeasure (law B a) := by
  unfold law Band.oc
  infer_instance

/-- Strict support event. -/
def simplex (t : ℝ) (β : ι → ℝ) : Set (Age ι) :=
  {r | r.u + ∑ i, β i * r.y i < t}

/-- Raw simplex score (positive part). -/
def score (t : ℝ) (β : ι → ℝ) (r : Age ι) : ℝ :=
  max (t - r.u - ∑ i, β i * r.y i) 0

/-- Simplex score in unit coordinates. -/
def normScore (h : ℝ) (a c : ι → ℝ) (r : Age ι) : ℝ :=
  max (1 - r.u / h - ∑ i, c i * (r.y i / a i)) 0

lemma uniform_one : uniform 1 = volume.restrict (Ioc 0 (1 : ℝ)) := by
  simp [uniform]

lemma uniform_univ {a : ℝ} (ha : 0 < a) : uniform a univ = 1 := by
  rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  simp [ha.ne']

lemma law_univ (B : Box) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    law B a univ = ENNReal.ofReal B.mass := by
  rw [law, Band.oc, ← univ_prod_univ, Measure.prod_prod,
      ← @univ_prod_univ ℝ (ι → ℝ), Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Ioc, Real.volume_Ioc, Measure.pi_univ]
  simp_rw [uniform_univ (ha _)]
  rw [Finset.prod_const_one, mul_one, sub_zero, mul_comm,
      ← ENNReal.ofReal_mul B.h_nonneg]
  rfl

lemma law_real_univ (B : Box) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (law B a).real univ = B.mass := by
  rw [Measure.real, law_univ B ha, ENNReal.toReal_ofReal B.mass_nonneg]

lemma ae_mem_uniform (a : ℝ) : ∀ᵐ t ∂uniform a, t ∈ Ioc 0 a :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

lemma ae_rectangle (B : Box) (a : ι → ℝ) : ∀ᵐ r ∂law B a, r ∈ rectangle B a := by
  have hy : ∀ᵐ y ∂Measure.pi (fun i => uniform (a i)), ∀ i, y i ∈ Ioc 0 (a i) := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_mem_uniform (a i))
  unfold law Band.oc
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae <|
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae hy))

lemma measurableSet_rectangle (B : Box) (a : ι → ℝ) : MeasurableSet (rectangle B a) := by
  simp only [rectangle, ofPred_and, ofPred_forall]
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurable_snd.fst measurableSet_Ioc).inter
      (.iInter fun i => ((measurable_pi_apply i).comp measurable_snd.snd) measurableSet_Ioc))

lemma measurableSet_simplex (t : ℝ) (β : ι → ℝ) : MeasurableSet (simplex t β) := by
  unfold simplex Age.u Age.y
  exact measurableSet_lt (by fun_prop) measurable_const

lemma continuous_score (t : ℝ) (β : ι → ℝ) : Continuous (score t β) := by
  unfold score Age.u Age.y
  fun_prop

lemma continuous_normScore (h : ℝ) (a c : ι → ℝ) : Continuous (normScore h a c) := by
  unfold normScore Age.u Age.y
  fun_prop

lemma score_nonneg (t : ℝ) (β : ι → ℝ) (r : Age ι) : 0 ≤ score t β r :=
  le_max_right _ _

lemma normScore_nonneg (h : ℝ) (a c : ι → ℝ) (r : Age ι) : 0 ≤ normScore h a c r :=
  le_max_right _ _

lemma score_le {B : Box} {a β : ι → ℝ} {t : ℝ} {r : Age ι}
    (ht : 0 ≤ t) (hβ : ∀ i, 0 ≤ β i) (hr : r ∈ rectangle B a) : score t β r ≤ t :=
  max_le ((sub_le_self _ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hβ i) (hr.2.2 i).1.le)).trans (sub_le_self _ hr.2.1.1.le)) ht

lemma normScore_le_one {B : Box} {a c : ι → ℝ} {h : ℝ} {r : Age ι}
    (hh : 0 ≤ h) (hc : ∀ i, 0 ≤ c i) (hr : r ∈ rectangle B a) : normScore h a c r ≤ 1 := by
  refine max_le ((sub_le_self _ (Finset.sum_nonneg fun i _ => ?_)).trans
    (sub_le_self _ (div_nonneg hr.2.1.1.le hh))) zero_le_one
  obtain ⟨hy, hya⟩ := hr.2.2 i
  exact mul_nonneg (hc i) (div_nonneg hy.le (hy.le.trans hya))

lemma lt_score_iff {t s : ℝ} {β : ι → ℝ} {r : Age ι} (hs : 0 ≤ s) :
    s < score t β r ↔ r ∈ simplex (t - s) β := by
  simp only [score, simplex, lt_max_iff, not_lt_of_ge hs, or_false, mem_ofPred]
  constructor <;> intro h <;> linarith

end Age
end OAI.NumberTheory.BSD.RADCOM
end
end
