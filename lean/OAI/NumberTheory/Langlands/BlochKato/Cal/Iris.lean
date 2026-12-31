module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Slot
public import OAI.Analysis.Langlands.Age.Pitch

/-!
# Aperture measures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Analysis.Langlands
open Surface _root_.MeasureTheory TimeGroup Filter Set
open scoped ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Normalization (by mass). -/
def frame (μ : Measure Ω) := (μ univ)⁻¹ • μ

lemma frame_ac (μ : Measure Ω) : frame μ ≪ μ := by
  intro s hs
  simp [frame,hs]

lemma frame_prob {x : ℝ} (h : μ univ = ENNReal.ofReal x) (hx : 0 < x) :
    IsProbabilityMeasure (frame μ) :=
  ⟨by rw [frame,Measure.smul_apply,smul_eq_mul,h];
      exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top⟩

lemma integral_frame (f : Ω → ℝ) :
    ∫ z, f z ∂frame μ = (∫ z, f z ∂μ) / μ.real univ := by
  rw [frame,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

lemma integral_frame_le {f : Ω → ℝ} {w x : ℝ}
    (h : μ univ = ENNReal.ofReal x) (hx : 0 < x) (b : ∫ z, f z ∂μ ≤ w * x) :
    ∫ z, f z ∂frame μ ≤ w := by
  rwa [integral_frame,Measure.real,h,ENNReal.toReal_ofReal hx.le,div_le_iff₀ hx]

lemma frame_smul {x : ℝ} (hx : 0 < x) : frame (ENNReal.ofReal x • μ) = frame μ := by
  rw [frame,Measure.smul_apply,smul_eq_mul,mul_comm,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr (by positivity)),smul_smul,mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,mul_one,frame]

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (i : Bool) (f : Age G)

def stroke (z : TimeGroup G) := (if i then Age.u z else 1) * f z

lemma stroke_nn {f : Age G} (hf : 0 ≤ f) (z : TimeGroup G) : 0 ≤ stroke i f z :=
  mul_nonneg (by split; exact (Real.exp_pos _).le; exact zero_le_one) (Age.le_iff.mp hf z)

lemma stroke_meas : Measurable (stroke i f) :=
  (by cases i; exact measurable_const; exact Age.continuous_u.measurable :
   Measurable (fun z : TimeGroup G => if i then Age.u z else 1)).mul f.measurable

lemma stroke_int : Integrable (stroke i f) (kappa G) := by
  cases i
  · unfold stroke
    simpa using f.integrable
  · exact f.integrable_u

lemma integral_stroke : ∫ z, stroke i f z ∂kappa G = moment f i := by
  cases i
  · simp [stroke]; rfl
  · rfl

lemma moment_nn {f : Age G} (hf : 0 ≤ f) : 0 ≤ moment f i := by
  rw [←integral_stroke]
  exact integral_nonneg (stroke_nn i hf)

/-- Angular aperture measure. -/
def iris := (kappa G).withDensity fun z => ENNReal.ofReal (stroke i f z)

lemma iris_ac : iris i f ≪ kappa G := withDensity_absolutelyContinuous ..

lemma iris_ae : ∀ᵐ z ∂iris i f, 0 < f z := by
  apply (ae_withDensity_iff (stroke_meas i f).ennreal_ofReal).mpr
  refine .of_forall fun z hz => pos_of_mul_pos_right (a := (if i then Age.u z else 1)) ?_ ?_
  · exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hz)
  · split; exact (Real.exp_pos _).le; exact zero_le_one

variable {f}

lemma iris_mass (hf : 0 ≤ f) : iris i f univ = ENNReal.ofReal (moment f i) := by
  rw [iris,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,←integral_stroke,
    ofReal_integral_eq_lintegral_ofReal (stroke_int i f) (.of_forall (stroke_nn i hf))]

lemma integral_iris (hf : 0 ≤ f) (c : TimeGroup G → ℝ) :
    ∫ z, c z ∂iris i f = ∫ z, stroke i f z * c z ∂kappa G := by
  rw [iris,integral_withDensity_eq_integral_toReal_smul (stroke_meas i f).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stroke_nn i hf _), smul_eq_mul]

lemma iris_restrict {s} (hs : MeasurableSet s) {g : Age G}
    (h : ⇑g = s.indicator f) :
    iris i g = (iris i f).restrict s := by
  rw [iris,iris,restrict_withDensity hs,←withDensity_indicator hs]
  congr 1
  funext z
  by_cases a : z ∈ s <;> simp [a,stroke,h]

lemma iris_smul (f : Age G) {c : ℝ} (hc : 0 ≤ c) :
    iris i (c • f) = ENNReal.ofReal c • iris i f := by
  rw [iris,iris,←withDensity_smul _ (stroke_meas i f).ennreal_ofReal]
  congr 1
  funext z
  cases i <;> simp [stroke,mul_left_comm _ c,ENNReal.ofReal_mul hc]

lemma iris_add {g : Age G} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    iris i (f + g) = iris i f + iris i g := by
  rw [iris,iris,iris,←withDensity_add_left (stroke_meas i f).ennreal_ofReal]
  congr 1
  funext z
  rw [Pi.add_apply,←ENNReal.ofReal_add (stroke_nn i hf z) (stroke_nn i hg z)]
  simp [stroke,mul_add]

lemma iris_patch {s} (hs : MeasurableSet s) (h : stroke i f = s.indicator (fun _ => 1)) :
    iris i f = (kappa G).restrict s := by
  have d : (fun z => ENNReal.ofReal (stroke i f z)) = s.indicator (fun _ => 1) := by
    funext z
    by_cases a : z ∈ s <;> simp [h,a]
  rw [iris,d,withDensity_indicator hs,withDensity_const,one_smul]

/-- Pitch localization window. -/
def stripe (G : Type) (a b : ℝ) : Set (TimeGroup G) := {z | z.1.toAdd ∈ Ioc a b}

variable (G)

lemma stripe_meas (a b : ℝ) : MeasurableSet (stripe G a b) :=
  Age.pitch_preserving.measurable measurableSet_Ioc

lemma stripe_mass (a b : ℝ) :
    (kappa G).restrict (stripe G a b) univ = ENNReal.ofReal (b-a) := by
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact (Age.pitch_preserving.measure_preimage measurableSet_Ioc.nullMeasurableSet).trans
    Real.volume_Ioc

lemma stripe_profile {a b : ℝ} (hab : a < b) (hw : b - a < 1/10)
    {t : ℝ} (ht : 0 < t) :
    ∃ f : Age G, 0 ≤ f ∧ Short f ∧ (∀ z, f z ≤ t) ∧ moment f false = t*(b-a) ∧
      frame (iris false f) = frame ((kappa G).restrict (stripe G a b)) := by
  let g : Age G := Age.box (1/2) a b
  have gn : 0 ≤ g := Age.box_nonneg _ _ _
  have iris_g : iris false g = (kappa G).restrict (stripe G a b) := by
    apply iris_patch _ (stripe_meas ..)
    funext z
    simp [stroke,g,Age.box_apply,stripe,Set.indicator]
  have mass : moment g false = b-a :=
    (ENNReal.ofReal_eq_ofReal_iff (moment_nn false gn) (sub_nonneg.mpr hab.le)).mp
      (by rw [←iris_mass _ gn, iris_g, stripe_mass])
  refine ⟨t • g, smul_nonneg ht.le gn, ⟨a,b,hw,?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    simp [g, Age.box_apply, mt (@Ioc_subset_Icc_self ℝ _ a b z.1.toAdd) hz]
  · intro z
    simp [g,Age.box_apply]
    split <;> simp [ht.le]
  · simp only [map_smul,Pi.smul_apply,mass,smul_eq_mul]
  · rw [iris_smul _ _ ht.le,iris_g,frame_smul ht]


end OAI.NumberTheory.Langlands.BlochKato.Cal
