module

public import OAI.NumberTheory.Langlands.FiniteRS.Measure
public import OAI.NumberTheory.Langlands.MatrixHaar

/-! # Quotient measures from additive entries -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands
open _root_.MeasureTheory Filter MGL
open scoped Topology NNReal ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]
  {n : ℕ}

def jac (g : MGL n K) : ℝ≥0 := (detNorm g).toNNReal ^ n

def plus (μ : Measure (MGL n K)) :=
  μ.withDensity (fun g => (jac g : ℝ≥0∞))

abbrev mat (ψ : AddCharacter K) {a b : ℕ} := matMeasure (Fin a) (Fin b) ψ.haar
abbrev vec (ψ : AddCharacter K) {n : ℕ} := Measure.pi (fun _ : Fin n => ψ.haar)

instance (μ : Measure (MGL n K)) [SigmaFinite μ] : SigmaFinite (plus μ) := by
  unfold plus
  infer_instance

lemma jac_meas : Measurable (jac (K:=K) (n:=n)) :=
  by unfold jac; have := continuous_detNorm (n:=n) (R:=K); fun_prop

omit [MeasurableSpace K] [BorelSpace K] in
lemma jac_unip (u : unip n K) (g : MGL n K) : jac (u.val*g) = jac g := by
  have h : detNorm u.val = 1 := by
    change uvol (det u.val) = _
    rw [det_of_mem_unip u.prop, map_one]
  rw [jac, map_mul, h, one_mul, jac]

omit [MeasurableSpace K] [BorelSpace K] in
lemma jac_smul (g : MGL n K) (z : ℂ) : jac g • z = nu n g * z := by
  rw [jac, NNReal.smul_def, Complex.real_smul, NNReal.coe_pow,
    Real.coe_toNNReal _ (detNorm_pos g).le, Complex.ofReal_pow, nu_apply, Complex.cpow_natCast]

lemma integral_plus (μ : Measure (MGL n K)) (f : MGL n K → ℂ) :
    ∫ g, f g ∂plus μ = ∫ g, nu n g * f g ∂μ := by
  rw [plus, integral_withDensity_eq_integral_smul jac_meas]
  simp only [jac_smul]

lemma integrable_plus (μ : Measure (MGL n K)) (f : MGL n K → ℂ) :
    Integrable f (plus μ) ↔ Integrable (fun g => nu n g * f g) μ := by
  rw [plus, integrable_withDensity_iff_integrable_smul₀ jac_meas.aemeasurable]
  simp only [jac_smul]

omit [MeasurableSpace K] [BorelSpace K] in
scoped instance : SecondCountableTopology (unip n K) :=
  inferInstanceAs (SecondCountableTopology ↥(unip n K : Set (MGL n K)))

variable (ψ : AddCharacter K)

abbrev dN := unipHaar n ψ.haar

abbrev dG : Measure (MGL n K) := matrixHaar n ψ.haar

lemma preserving_entries :
    MeasurePreserving Units.val (plus (dG (n:=n) ψ)) (mat ψ) := by
  have e (g : MGL n K) : (jac g : ℝ≥0∞) = ENNReal.ofReal (detNorm g ^ n) := by
    rw [jac, ENNReal.coe_pow, ENNReal.ofReal_pow (detNorm_pos g).le]; rfl
  simp only [plus, dG, e, matrixHaar_withDensity]
  exact preserving_matPull ..

abbrev dQ : Measure (MGL n K) := qHaar (unip n K).subtype (dN ψ) (dG ψ)

lemma dQ_measure : IsMeasure (dQ (n:=n) ψ) := isMeasure_qHaar ..

lemma dQ_isQ : IsQHaar (unip n K).subtype (dN ψ) (dG ψ) (dQ ψ) :=
  isQHaar_qHaar isClosed_unip.isClosedEmbedding_subtypeVal _ _

lemma plus_isQ : IsQHaar (unip n K).subtype (dN ψ) (plus (dG ψ)) (plus (dQ ψ)) := by
  constructor
  intro f hf
  have hj : Measurable (fun g : MGL n K => (jac g : ℝ≥0∞)) := jac_meas.coe_nnreal_ennreal
  rw [plus, lintegral_withDensity_eq_lintegral_mul _ hj hf,
    (dQ_isQ ψ).lintegral (hj.mul hf), plus,
    lintegral_withDensity_eq_lintegral_mul _ hj]
  · refine lintegral_congr fun g => ?_
    simp only [Pi.mul_apply, Subgroup.coe_subtype, jac_unip]
    exact lintegral_const_mul _ (hf.comp (measurable_subtype_coe.mul_const g))
  · exact (hf.comp ((measurable_subtype_coe.comp measurable_snd).mul
      measurable_fst)).lintegral_prod_right'

lemma lintegral_entries (f : Matrix (Fin n) (Fin n) K → ℝ≥0∞) :
    ∫⁻ A, f A ∂mat ψ = ∫⁻ g, f g.val ∂plus (dG ψ) :=
  ((preserving_entries ψ).lintegral_comp_emb measurableEmbedding_matrix_val f).symm

scoped instance (n : ℕ) [IsEmpty (Blocks.ones n).Upper] :
    IsProbabilityMeasure (dN (n:=n) ψ) := by
  have e := ((Blocks.ones n).measurePreserving_unipotentEquiv ψ.haar).measure_preimage
    (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  constructor
  simpa [Measure.pi_univ] using e

instance : IsProbabilityMeasure (plus (dQ (n:=0) ψ)) := by
  have e := lintegral_entries (n:=0) ψ (fun _ => 1)
  rw [(plus_isQ ψ).lintegral measurable_const] at e
  let : IsEmpty (Blocks.ones 0).Upper := ⟨fun p => Fin.elim0 p.val.1⟩
  have m : mat ψ (Set.univ : Set (Matrix (Fin 0) (Fin 0) K)) = 1 := by
    change Measure.pi _ Set.univ = _
    simp
  constructor
  simpa [m] using e.symm
end OAI.NumberTheory.Langlands.FiniteRS
