module

public import OAI.NumberTheory.Langlands.FiniteRS.CrossCore
public import OAI.NumberTheory.Langlands.FiniteRS.PivotMatrix
public import OAI.NumberTheory.Langlands.FiniteRS.Entries
public import OAI.NumberTheory.Langlands.FiniteRS.SB
import OAI.NumberTheory.Langlands.BinaryLower
import OAI.NumberTheory.Langlands.MGL.CatMeasure
import OAI.NumberTheory.Langlands.MGL.SimpleBin

/-! # Chart matching a crossing to a pivot -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open MGL Matrix

abbrev Mat (K : Type) (a b : ℕ) := Matrix (Fin a) (Fin b) K

variable {K : Type} [NontriviallyNormedField K] {m d n : ℕ} (h : m+d+m=n)
  (g : MGL m K) (A : Mat K m d) (P : Mat K m m) (T : Mat K d m)

/-- Columns at the center of the chart. -/
def core : Mat K m (m+d) :=
  hcat (Nat.add_comm d m) A (-(g⁻¹).val)

def chartX : Mat K m (m+d) :=
  hcat (Nat.add_comm d m) A (P + (A * T - (g⁻¹).val))

def chartY : Mat K (m+d) m :=
  vcat (Nat.add_comm d m) (-(T * g.val)) g.val

def chartH : MGL (m+d) K :=
  rad₂ d m (Nat.add_comm d m) (-T) * pivot g A


lemma chart_factor :
    ∃ u ∈ (Blocks.bin (m+d) m h).lowerUnipotent K,
      cross h (chartY g T) * rad₂ _ _ (rev h) (chartX g A P T) =
        u * (block₂ _ _ h (chartH g A T, -g⁻¹) *
          rad₂ _ _ h (vcat rfl P T)) := by
  let k := Nat.add_comm d m
  refine ⟨_, swap₂_conj_mem_lowerUnipotent (rev h)
    (rad₂_mem_unipotent _ (hcat k 0 (g⁻¹).val)), ?_⟩
  rw [inv_swap₂ K (rev h)]
  apply ext_mulVec_cat h; intro w z
  obtain ⟨x,y,rfl⟩ := cat_surj (a := m) (b := d) rfl w
  let q := x + chartX g A P T *ᵥ cat k y z
  have eq : g.val *ᵥ ((x + P *ᵥ z) + A *ᵥ (y + T *ᵥ z)) = z + g.val *ᵥ q := by
    simp only [q, chartX, hcat_mulVec, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub,
      mulVec_mulVec, Units.mul_inv, one_mulVec]
    abel
  simp only [cross, Units.val_mul, ← mulVec_mulVec]
  conv_lhs => rw [cat_assoc rfl h k (rev h)]
  simp only [rad₂_mulVec_cat, swap₂_mulVec_cat, chartY, vcat_mulVec, cat_add, block₂_mulVec_cat,
    chartH, Units.val_mul, ← mulVec_mulVec, pivot_mv, eq, hcat_mulVec, zero_mulVec,
    neg_mulVec, zero_add, Units.val_neg]

  rw [mulVec_add T z, show y + T *ᵥ z + -(T *ᵥ z + T *ᵥ (g.val *ᵥ q)) =
    y + -(T *ᵥ (g.val *ᵥ q)) by abel]
  rw [mulVec_add (g⁻¹).val z, mulVec_mulVec _ (g⁻¹).val, Units.inv_mul, one_mulVec, neg_add_cancel_left]

def padP (d : ℕ) (P : Mat K m m) : Mat K m (m+d) :=
  hcat (Nat.add_comm d m) 0 P

lemma chartX_eq :
    chartX g A P T =
      core g A * (rad₂ d m (Nat.add_comm d m) T).val + padP d P := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : Fin _ → K) = x
  obtain ⟨y,z,rfl⟩ := cat_surj (Nat.add_comm d m) x
  simp only [chartX, core, padP, hcat_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec,
    rad₂_mulVec_cat, zero_mulVec, neg_mulVec, mulVec_add]
  abel

lemma core_right (t : MGL m K) :
    core (g * t⁻¹) (t.val * A) = t.val * core g A := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : Fin _ → K) = x
  obtain ⟨y,z,rfl⟩ := cat_surj (Nat.add_comm d m) x
  simp only [core, _root_.mul_inv_rev, inv_inv, Units.val_mul, hcat_mulVec, neg_mulVec,
    ← mulVec_mulVec, mulVec_add, mulVec_neg]


lemma chartX_simple (hm : 0 < m) :
    simpleSum (rad₂ _ _ (rev h) (chartX g A P T)) =
      simpleSum (rad₂ _ _ (rev h) (padP d P)) - eLast m K ⬝ᵥ columnTest g A := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let k := Nat.add_comm d (m+1)
  rw [eLast_succ, single_dotProduct, one_mul]
  by_cases hd : d = 0
  · subst d
    rw [simpleSum_rad₂ _ _ (Fin.last m) (catR k 0) rfl rfl,
      simpleSum_rad₂ _ _ (Fin.last m) (catR k 0) rfl rfl]
    have e : A * T = 0 := by ext; simp [mul_apply]
    rw [columnTest, ite_eq_left rfl, mulVec_fstVec K _ 0 rfl, chartX, hcat_right, padP, hcat_right, e]
    simp [sub_eq_add_neg]
  · let j : Fin d := ⟨0, by omega⟩
    rw [simpleSum_rad₂ _ _ (Fin.last m) (catL k j) rfl rfl,
      simpleSum_rad₂ _ _ (Fin.last m) (catL k j) rfl rfl,
      columnTest, ite_eq_right hd, Pi.neg_apply, mulVec_fstVec K _ j rfl,
      chartX, hcat_left, padP, hcat_left, Matrix.zero_apply, sub_neg_eq_add, zero_add]


lemma continuous_core : Continuous (fun p : MGL m K × Mat K m d => core p.1 p.2) :=
  (hcatHomeo (Nat.add_comm d m) _ K).continuous.comp
    (continuous_snd.prodMk (Units.continuous_val.comp continuous_fst.inv).neg)

lemma continuous_padP : Continuous (fun P : Mat K m m => padP d P) :=
  (hcatHomeo (Nat.add_comm d m) _ K).continuous.comp (continuous_const.prodMk continuous_id)


/-! ## Integration in chart coordinates -/

open _root_.MeasureTheory
open scoped NNReal ENNReal

abbrev Space (K : Type) [NontriviallyNormedField K] (m d : ℕ) := Mat K m d × MGL m K

variable [LocalFld K] [MeasurableSpace K] [BorelSpace K] (ψ : AddCharacter K)

abbrev chartDomain (m d : ℕ) :
    Measure (Space K m d × (Mat K m m × Mat K d m)) :=
  ((mat ψ).prod (dG ψ)).prod ((mat ψ).prod (mat ψ))

def chartMap (x : Space K m d × (Mat K m m × Mat K d m)) :=
  (chartX x.1.2 x.1.1 x.2.1 x.2.2, chartY x.1.2 x.2.2)

def weight (d : ℕ) (g : MGL m K) : ℝ≥0 := (detNorm g).toNNReal ^ (m+d)

lemma weight_meas : Measurable (weight d (m:=m) (K:=K)) :=
  continuous_detNorm.measurable.real_toNNReal.pow_const _

omit [MeasurableSpace K] [BorelSpace K] in
lemma weight_smul (z : ℂ) : weight d g • z = nu ((m+d : ℕ) : ℂ) g * z := by
  rw [weight, NNReal.smul_def, Complex.real_smul, NNReal.coe_pow,
    Real.coe_toNNReal _ (detNorm_pos g).le, Complex.ofReal_pow, nu_apply, Complex.cpow_natCast]


variable [Jacobian K]

private lemma chartY_integral (f : Mat K (m+d) m → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ Y, f Y ∂mat ψ =
      ∫⁻ g, (weight d g : ℝ≥0∞) * ∫⁻ T, f (chartY g T) ∂mat ψ ∂dG ψ := by
  let k := Nat.add_comm d m
  have mp := measurePreserving_vcat k (Fin m) ψ.haar
  have hm := hf.comp mp.measurable
  dsimp only [Function.comp_def] at hm
  rw [← mp.lintegral_comp hf, lintegral_prod_symm _ hm.aemeasurable,
    lintegral_entries ψ, plus, lintegral_withDensity_eq_lintegral_mul _
      jac_meas.coe_nnreal_ennreal ?_]
  swap
  · exact hm.lintegral_prod_left'.comp measurableEmbedding_matrix_val.measurable
  refine lintegral_congr fun g => ?_
  let φ (D : Mat K d m) := f (vcat k D g.val)
  have mφ : Measurable φ := hm.comp (measurable_id.prodMk measurable_const)
  change (jac g : ℝ≥0∞) * (∫⁻ D, φ D ∂mat ψ) =
    _ * (∫⁻ T, φ (-(T * g.val)) ∂mat ψ)
  have mneg : Measurable (fun D => φ (-D)) := mφ.comp measurable_id.neg
  let := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (mat ψ (a:=d) (b:=m))
  rw [(Jacobian.right g (mat ψ)).lintegral_comp mneg,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, lintegral_neg_eq_self, ← mul_assoc]
  congr 1
  rw [← ENNReal.coe_mul, weight, pow_add, leftFactor, mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (Real.toNNReal_pos.mpr (detNorm_pos g)).ne', one_pow, mul_one]
  rfl


omit [Jacobian K] in
lemma chartMap_meas : Measurable (chartMap (K:=K) (m:=m) (d:=d)) := by
  let k := Nat.add_comm d m
  have mval : Measurable (Units.val : MGL m K → _) := measurableEmbedding_matrix_val.measurable
  unfold chartMap chartX chartY
  refine ((hcatHomeo k _ K).measurable.comp (measurable_fst.fst.prodMk ?_)).prodMk
    ((vcatHomeo k _ K).measurable.comp (Measurable.prodMk ?_ (mval.comp measurable_fst.snd)))
  all_goals apply Continuous.measurable; fun_prop

private lemma chart_integral (f : Mat K m (m+d) × Mat K (m+d) m → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ z, f z ∂((mat ψ).prod (mat ψ)) =
      ∫⁻ x, (weight d x.1.2 : ℝ≥0∞) * f (chartMap x) ∂chartDomain ψ m d := by
  let k := Nat.add_comm d m
  have hc := measurePreserving_hcat k (Fin m) ψ.haar
  have hm : Measurable (fun x => (weight d x.1.2 : ℝ≥0∞) * f (chartMap x)) :=
    ((weight_meas (K:=K) (m:=m) (d:=d)).coe_nnreal_ennreal.comp
    measurable_fst.snd).mul (hf.comp chartMap_meas)
  have hleft := (hf.lintegral_prod_right' (ν := mat ψ)).comp hc.measurable
  dsimp only [Function.comp_def] at hleft
  rw [lintegral_prod _ hf.aemeasurable, ← hc.lintegral_comp hf.lintegral_prod_right',
    lintegral_prod _ hleft.aemeasurable, lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun A => ?_
  have hA : Measurable (fun p : Mat K m m × Mat K (m+d) m => f (hcat k A p.1,p.2)) :=
    hf.comp ((hc.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hA.aemeasurable, chartY_integral ψ _ hA.lintegral_prod_left']
  refine lintegral_congr fun g => ?_
  have hg : Measurable (fun p => f (chartMap ((A,g),p))) :=
    hf.comp (chartMap_meas.comp (measurable_const.prodMk measurable_id))
  dsimp only
  rw [lintegral_const_mul _ hg, lintegral_prod_symm _ hg.aemeasurable]
  congr 1
  refine lintegral_congr fun T => ?_
  exact (lintegral_add_right_eq_self (fun B => f (hcat k A B,chartY g T))
    (A * T - (g⁻¹).val)).symm


abbrev chartBase (m d : ℕ) : Measure (Space K m d) :=
  (mat ψ).prod (dG ψ)

/-- Transfer an absolutely convergent integral to chart coordinates. -/
lemma chart_transfer {f : Mat K m (m+d) × Mat K (m+d) m → ℂ}
    (hf : Integrable f ((mat ψ).prod (mat ψ)))
    (F : Space K m d → ℂ) (φ : Mat K m m × Mat K d m → ℂ)
    (hφ : ∫ p, φ p ∂((mat ψ).prod (mat ψ)) = 1)
    (h : ∀ x : Space K m d, ∀ p,
      nu ((m+d : ℕ) : ℂ) x.2 * f (chartMap (x,p)) = F x * φ p) :
    Integrable F (chartBase ψ m d) ∧
    ∫ x, F x ∂chartBase ψ m d = ∫ z, f z ∂((mat ψ).prod (mat ψ)) := by
  let w (x : Space K m d × (Mat K m m × Mat K d m)) := weight d x.1.2
  have mw : Measurable w := weight_meas.comp measurable_fst.snd
  have mp : MeasurePreserving chartMap ((chartDomain ψ m d).withDensity (fun x => (w x : ℝ≥0∞)))
      ((mat ψ).prod (mat ψ)) := by
    refine ⟨chartMap_meas,(Measure.ext_iff_lintegral _).mpr fun g hg => ?_⟩
    rw [lintegral_map hg chartMap_meas, chart_integral ψ g hg]
    exact lintegral_withDensity_eq_lintegral_mul _ mw.coe_nnreal_ennreal (hg.comp chartMap_meas)
  have i := (integrable_withDensity_iff_integrable_smul₀ mw.aemeasurable).mp
    ((mp.integrable_comp hf.1).mpr hf)
  have e : F = fun x => ∫ p, w (x,p) • f (chartMap (x,p)) ∂((mat ψ).prod (mat ψ)) := by
    funext x
    simp_rw [w,weight_smul,h]
    rw [integral_const_mul,hφ,mul_one]
  rw [e]
  refine ⟨i.integral_prod_left, (integral_prod _ i).symm.trans ?_⟩
  rw [← mp.map_eq, integral_map chartMap_meas.aemeasurable (by rw [mp.map_eq]; exact hf.1),
    integral_withDensity_eq_integral_smul mw]
  rfl

end OAI.NumberTheory.Langlands.FiniteRS
