module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian

/-!
# Symplectic density

Unsigned Pfaffian relative to a volume normalization. Defined in terms of the ordinary
determinant, so works for any bilinear form. The key formula here defines it intrinsically:
density times volume of a parallelepiped is the square root of the absolute determinant
of the form on its spanning vectors, when their number equals dimension.

Used in comparing symplectic section volumes (Papers I and III).
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Module MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ : Type} [Fintype ι]

/-! ## Elementary algebra -/

def alg (Ω : Bil E) : LinearMap.BilinForm ℝ E :=
  (ContinuousLinearMap.coeLM ℝ).comp Ω.toLinearMap

def gram (Ω : Bil E) (v : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Ω (v i) (v j)

lemma gram_basis [DecidableEq ι] (Ω : Bil E) (b : Basis ι ℝ E) :
    gram Ω b = LinearMap.BilinForm.toMatrix b (alg Ω) :=
  Matrix.ext fun _ _ => Eq.symm (LinearMap.BilinForm.toMatrix_apply ..)

lemma det_gram_map [DecidableEq ι] (Ω : Bil E) (A : E →ₗ[ℝ] E) (b : Basis ι ℝ E) :
    (gram Ω (A ∘ b)).det = (gram Ω b).det * A.det ^ 2 := by
  have h : gram Ω (A ∘ b) = LinearMap.BilinForm.toMatrix b ((alg Ω).comp A A) :=
    Matrix.ext fun _ _ => Eq.symm (LinearMap.BilinForm.toMatrix_apply ..)
  rw [h, LinearMap.BilinForm.toMatrix_comp b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, gram_basis, mul_comm A.det, mul_assoc, sq]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] in
omit [Fintype ι] in
lemma gram_prod (Ω : Bil E) (σ : Bil F) (b : Basis ι ℝ E) (c : Basis κ ℝ F) :
    gram (prodForm Ω σ) (b.prod c) =
      Matrix.fromBlocks (gram Ω b) 0 0 (gram σ c) := by
  ext (i|i) (j|j) <;> simp [gram, prodForm_apply]

lemma gram_pair [DecidableEq ι] (B : Bil E) (b : Basis ι ℝ E) :
    |(gram (ofPairing B) (b.prod b)).det| = |(gram B b).det| ^ 2 := by
  have h : (gram (ofPairing B) (b.prod b)).submatrix (Equiv.refl _) (Equiv.sumComm ι ι) =
      Matrix.fromBlocks (gram B b) 0 0 (-(gram B b).transpose) := by
    ext (i|i) (j|j) <;> simp [gram, ofPairing_apply]
  rw [← Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) (Equiv.sumComm ι ι), h,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Matrix.det_transpose, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, sq]

/-! ## Product spanning family -/

def blocks (ι : Type) [DecidableEq ι] (v : κ → E) :
    κ × ι → (ι → E) :=
  fun ki i => if i = ki.2 then v ki.1 else 0

lemma gram_blocks [DecidableEq ι] (v : κ → E) (Ω : ι → Bil E) :
    gram (piForm Ω) (blocks ι v) =
      Matrix.blockDiagonal (fun i => gram (Ω i) v) := by
  ext ⟨k,i⟩ ⟨l,j⟩
  rw [Matrix.blockDiagonal_apply]
  change (piForm Ω) _ _ = _
  rw [piForm_apply, Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [blocks, h, gram]
  · intro a _ h
    simp [blocks, h]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable [Fintype κ] in
lemma blocks_body [DecidableEq ι] (v : κ → E) :
    parallelepiped (blocks ι v) = Set.univ.pi (fun _ => parallelepiped v) := by
  have eval (t : κ × ι → ℝ) (i : ι) :
      (∑ ki, t ki • blocks ι v ki) i = ∑ k, t (k,i) • v k := by
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp [blocks, smul_ite]
  ext x
  rw [mem_parallelepiped_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩ i -
    exact (mem_parallelepiped_iff ..).mpr
      ⟨fun k => t (k,i), ⟨fun k => ht.1 _, fun k => ht.2 _⟩, eval t i⟩
  · intro h
    have hx (i : ι) := (mem_parallelepiped_iff v (x i)).mp (h i trivial)
    choose t ht he using hx
    refine ⟨fun ki => t ki.2 ki.1, ⟨fun ki => (ht _).1 _, fun ki => (ht _).2 _⟩, funext fun i => ?_⟩
    rw [eval]
    exact he i

/-! ## Volumes -/

variable [MeasureSpace E]
def box (v : ι → E) : ℝ := volume.real (parallelepiped v)

variable [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma box_pos (b : Basis ι ℝ E) : 0 < box b :=
  ENNReal.toReal_pos
    (((isOpen_interior.measure_pos volume b.parallelepiped.interior_nonempty).trans_le
      (measure_mono interior_subset)).ne')
    b.parallelepiped.isCompact.measure_lt_top.ne

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [FiniteDimensional ℝ F] [Measure.IsAddHaarMeasure (volume : Measure F)] [Fintype κ] in
lemma box_prod (b : Basis ι ℝ E) (c : Basis κ ℝ F) :
    box (b.prod c) = box b * box c := by
  change (volume.prod volume).real ((b.prod c).parallelepiped : Set (E × F)) = _
  rw [Basis.prod_parallelepiped]
  exact (congrArg ENNReal.toReal (Measure.prod_prod _ _)).trans ENNReal.toReal_mul

/-! ## Density -/

variable [FiniteDimensional ℝ E]

/-- Symplectic density relative to the normalization `volume`. -/
public def density (Ω : Bil E) : ℝ :=
  let b := finBasis ℝ E
  Real.sqrt |(Matrix.of (fun i j => Ω (b i) (b j))).det| /
    volume.real (parallelepiped b)

public theorem density_nonneg (Ω : Bil E) : 0 ≤ density Ω := by
  exact div_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

public theorem continuous_density : Continuous (density : Bil E → ℝ) := by
  unfold density
  refine Continuous.div_const (Continuous.sqrt (Continuous.abs (Continuous.matrix_det ?_))) _
  exact continuous_matrix fun _ _ =>
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const

public theorem density_smul (n : ℕ) (hd : finrank ℝ E = n * 2) (Ω : Bil E) (c : ℝ) :
    density (c • Ω) = |c| ^ n * density Ω := by
  let b := finBasis ℝ E
  change Real.sqrt |(gram (c • Ω) b).det| / box b =
    _ * (Real.sqrt |(gram Ω b).det| / box b)
  have h : |c ^ finrank ℝ E| = (|c| ^ n)^2 := by rw [hd, abs_pow, pow_mul]
  rw [show gram (c • Ω) b = c • gram Ω b from rfl, Matrix.det_smul,
    Fintype.card_fin, abs_mul, h, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (abs_nonneg c) _), mul_div_assoc]

variable [Measure.IsAddHaarMeasure (volume : Measure E)]

public theorem density_pos {Ω : Bil E} :
    0 < density Ω ↔ Function.Injective Ω := by
  let b := finBasis ℝ E
  change 0 < Real.sqrt |(gram Ω b).det| / box b ↔ _
  rw [div_pos_iff_of_pos_right (box_pos b), Real.sqrt_pos, abs_pos, gram_basis,
    ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact ⟨fun h _ _ e => h (congrArg ContinuousLinearMap.toLinearMap e),
    fun h _ _ e => h (ContinuousLinearMap.coe_injective e)⟩

public theorem IsSymp.density_pos {Ω : Bil E} (h : IsSymp Ω) : 0 < density Ω :=
  Symp.density_pos.mpr h.injective

variable [Fintype κ] in
lemma box_blocks [DecidableEq ι] (v : κ → E) :
    box (blocks ι v) = ∏ _ : ι, box v := by
  unfold box Measure.real
  rw [blocks_body, volume_pi, Measure.pi_pi, ENNReal.toReal_prod]

variable [BorelSpace E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [FiniteDimensional ℝ F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)] in
lemma box_map (hd : finrank ℝ E = finrank ℝ F) (A : E →L[ℝ] F) (v : ι → E) :
    box (A ∘ v) = jac A * box v := by
  unfold box Measure.real
  have h : A '' parallelepiped v = parallelepiped (A ∘ v) :=
    image_parallelepiped A.toLinearMap v
  rw [← h, volume_image_linear hd.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (jac_nonneg _)]

lemma density_fin (Ω : Bil E) (v : Fin (finrank ℝ E) → E) :
    density Ω * box v = Real.sqrt |(gram Ω v).det| := by
  let b := finBasis ℝ E
  obtain ⟨A, rfl⟩ : ∃ A : E →L[ℝ] E, v = A ∘ b :=
    ⟨(b.constr ℝ v).toContinuousLinearMap, funext fun i => (b.constr_basis ℝ v i).symm⟩
  have h : (gram Ω (A ∘ b)).det = (gram Ω b).det * A.det ^ 2 :=
    det_gram_map Ω A.toLinearMap b
  have g : density Ω * box b = Real.sqrt |(gram Ω b).det| :=
    div_mul_cancel₀ _ (box_pos b).ne'
  rw [box_map rfl, jac_eq_abs_det, mul_comm |A.det|, ← mul_assoc, g,
    h, abs_mul, abs_of_nonneg (sq_nonneg A.det), Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq_eq_abs]

public theorem density_mul_volume [DecidableEq ι] (hd : Fintype.card ι = finrank ℝ E)
    (Ω : Bil E) (v : ι → E) :
    density Ω * volume.real (parallelepiped v) =
      Real.sqrt |(Matrix.of (fun i j => Ω (v i) (v j))).det| := by
  let e := (Fintype.equivFinOfCardEq hd).symm
  have hb : box (v ∘ e) = box v := congrArg volume.real (parallelepiped_comp_equiv v e)
  have hm : (gram Ω (v ∘ e)).det = (gram Ω v).det :=
    Matrix.det_submatrix_equiv_self e (gram Ω v)
  have h := density_fin Ω (v ∘ e)
  rw [hb, hm] at h
  exact h

public theorem density_eq [DecidableEq ι] (Ω : Bil E) (b : Basis ι ℝ E) :
    density Ω = Real.sqrt |(Matrix.of (fun i j => Ω (b i) (b j))).det| /
      volume.real (parallelepiped b) := by
  exact (eq_div_iff (box_pos b).ne').mpr
    (density_mul_volume (finrank_eq_card_basis b).symm Ω b)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [FiniteDimensional ℝ F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

public theorem density_pull (hd : finrank ℝ E = finrank ℝ F)
    (σ : Bil F) (A : E →L[ℝ] F) :
    density (pull σ A) = density σ * jac A := by
  let b := finBasis ℝ E
  apply mul_right_cancel₀ (box_pos b).ne'
  rw [mul_assoc, ← box_map hd]
  unfold box
  rw [density_mul_volume (Fintype.card_fin _),
    density_mul_volume ((Fintype.card_fin _).trans hd)]
  rfl

public theorem Preserves.density_eq {Ω : Bil E} {σ : Bil F} {A : E →L[ℝ] F}
    (h : Preserves Ω σ A) (hd : finrank ℝ E = finrank ℝ F) :
    density Ω = density σ * jac A :=
  h.pull_eq ▸ density_pull hd σ A

public theorem density_prodForm (Ω : Bil E) (σ : Bil F) :
    density (prodForm Ω σ) = density Ω * density σ := by
  let b := finBasis ℝ E
  let c := finBasis ℝ F
  rw [density_eq _ (b.prod c)]
  change Real.sqrt |(gram _ (b.prod c)).det| / box (b.prod c) = _
  rw [gram_prod, Matrix.det_fromBlocks_zero₂₁, abs_mul, Real.sqrt_mul (abs_nonneg _),
    box_prod, ← div_mul_div_comm]
  rfl

end

public theorem density_ofPairing (B : Bil E) :
    density (ofPairing B) = density B ^ 2 := by
  let b := finBasis ℝ E
  rw [density_eq _ (b.prod b)]
  change Real.sqrt |(gram _ (b.prod b)).det| / box (b.prod b) =
    (Real.sqrt |(gram B b).det| / box b)^2
  rw [gram_pair, box_prod, div_pow, Real.sqrt_sq (abs_nonneg _),
    Real.sq_sqrt (abs_nonneg _), sq]

public theorem density_inner (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] :
    density (innerSL ℝ : Bil H) = 1 := by
  let b := stdOrthonormalBasis ℝ H
  have hm : gram (innerSL ℝ) b = 1 :=
    Matrix.ext fun i j => (orthonormal_iff_ite.mp b.orthonormal i j).trans
      Matrix.one_apply.symm
  rw [density_eq _ b.toBasis]
  change Real.sqrt |(gram (innerSL ℝ) b).det| / volume.real (parallelepiped b) = _
  rw [hm, Matrix.det_one, abs_one, Real.sqrt_one, Measure.real,
    b.volume_parallelepiped, ENNReal.toReal_one, div_one]

public theorem density_canon (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] :
    density (canon H) = 1 := by
  rw [canon, density_ofPairing, density_inner, one_pow]

public theorem density_piForm (Ω : ι → Bil E) :
    density (piForm Ω) = ∏ i, density (Ω i) := by
  classical
  let b := finBasis ℝ E
  have hd : Fintype.card (Fin (finrank ℝ E) × ι) = finrank ℝ (ι → E) := by
    simp [finrank_pi_fintype, mul_comm]
  apply mul_right_cancel₀ (show (∏ _ : ι, box b) ≠ 0 from
    (Finset.prod_pos (fun _ _ => box_pos b)).ne')
  rw [← Finset.prod_mul_distrib, ← box_blocks]
  unfold box
  rw [density_mul_volume hd]
  change Real.sqrt |(gram (piForm Ω) (blocks ι b)).det| = _
  rw [gram_blocks, Matrix.det_blockDiagonal, Finset.abs_prod,
    Real.sqrt_prod _ (fun _ _ => abs_nonneg _)]
  exact Finset.prod_congr rfl fun i _ => (density_fin (Ω i) b).symm

end OAI.MathematicalPhysics.NewtonianGravity.Symp
