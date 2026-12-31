module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseProofParseval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build.BaseProofAlgebra

/-!
# Basic multiplier estimates and symmetry actions

Frequency matrices of multiplication by physical fields: exact L² application
and composition formulas even with L² multipliers; MBd via Parseval for L∞
multipliers. Temporal fiber blocks and t-character shifts. Symmetries:
mirror and antipode involutions, reality, time translations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix

open Micro Filter Set MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {X K I J L : Type} [MeasurableSpace X]

namespace Modes
variable (w : Modes X K)

/-! ## Matrix-valued integrability and bounds -/

section
variable [Fintype I] [Fintype J] {μ : Measure X} {F : X → Matrix J I ℂ}
  {p q r : ENNReal}

theorem matrix_mem_iff :
    MemLp F p μ ↔ ∀ j i, MemLp (fun x => F x j i) p μ := by
  change MemLp (fun x j i => F x j i) p μ ↔ _
  exact ⟨fun h j i => (h.eval j).eval i, fun h => .of_eval fun j => .of_eval (h j)⟩

theorem matrix_int_iff :
    Integrable F μ ↔ ∀ j i, Integrable (fun x => F x j i) μ := by
  simpa only [← memLp_one_iff_integrable] using matrix_mem_iff

theorem transp_mem (h : MemLp F p μ) : MemLp (fun x => (F x)ᴴ) p μ :=
  matrix_mem_iff.mpr fun i j => (matrix_mem_iff.mp h j i).star

theorem scalar_mem {f : X → ℂ} (h : MemLp f p μ) :
    MemLp (fun x => scalarMat (I := I) (f x)) p μ :=
  matrix_mem_iff.mpr fun _ _ => h.mul_const _

theorem scalar_int {f : X → ℂ} (h : Integrable f μ) :
    Integrable (fun x => scalarMat (I := I) (f x)) μ :=
  memLp_one_iff_integrable.mp (scalar_mem (memLp_one_iff_integrable.mpr h))

theorem mulVec_mem {v : X → Arr I} (h : MemLp F p μ) (g : MemLp v q μ) [p.HolderTriple q r] :
    MemLp (fun x => F x *ᵥ v x) r μ :=
  .of_eval fun j => memLp_finsetSum _ fun i _ => (matrix_mem_iff.mp h j i).mul (g.eval i)

theorem scalar_mulVec (a : ℂ) (v : Arr I) : scalarMat a *ᵥ v = a • v := by
  classical
  simp [scalarMat_eq, Matrix.smul_mulVec]

omit [Fintype J] in
theorem mulVec_unit (M : Matrix J I ℂ) (i) (j) : (M *ᵥ unit i) j = M j i := by
  classical
  simp [Matrix.mulVec, dotProduct, unit_apply]

theorem op_bound {M : Matrix J I ℂ} {A : ℝ} (h : ‖M‖ ≤ A) (v : Arr I) :
    ∑ j, ‖(M *ᵥ v) j‖ ^ 2 ≤ (dimCost I J * A) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have hrow (j) : ‖(M *ᵥ v) j‖ ≤ ∑ i, A * ‖v i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (M.norm_entry_le_entrywise_sup_norm.trans h) (norm_nonneg _))
  calc
    _ ≤ ∑ _ : J, (∑ _ : I, A ^ 2) * ∑ i, ‖v i‖ ^ 2 := Finset.sum_le_sum fun j _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hrow j) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq ..)
    _ = _ := by simp [dimCost, mul_pow]; ring

theorem norm_of_op {M : Matrix J I ℂ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ v : Arr I, ∑ j, ‖(M *ᵥ v) j‖ ^ 2 ≤ A ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    ‖M‖ ≤ A := by
  classical
  apply (Matrix.norm_le_iff hA).mpr
  intro j i
  rw [← sq_le_sq₀ (norm_nonneg _) hA]
  specialize h (unit i)
  simp [mulVec_unit, unit_apply, apply_ite (‖·‖), ite_pow] at h
  exact (Finset.single_le_sum (f := fun j => ‖M j i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans h

end

/-! ## Multiplication by matrices -/

attribute [local instance] Basis.finite

theorem mop_congr {F G : X → Matrix J I ℂ} (h : F =ᵐ[w.μ] G) :
    w.mop F = w.mop G := by
  refine MatOp.ext fun q p => ?_
  rw [mop_get, mop_get]
  exact congrFun (w.cf₀_congr (h.mono fun x hx => by rw [hx])) q.1

theorem mop_col (F : X → Matrix J I ℂ) (p) :
    (w.mop F).col p = w.cf (fun x j => F x j p.2 * w.mode p.1 x) :=
  funext fun q => by rw [MatOp.col_apply, mop_get, cf_def]

theorem mop_col_wave [Fintype I] (F : X → Matrix J I ℂ) (p) :
    (w.mop F).col p = w.cf (fun x => F x *ᵥ w.wave p x) := by
  rw [mop_col]
  exact congrArg _ (funext fun x => funext fun j => by
    rw [wave, Matrix.mulVec_smul, Pi.smul_apply, mulVec_unit, smul_eq_mul, mul_comm])

section
variable [w.Basis]

theorem mop_const (M : Matrix J I ℂ) : w.mop (fun _ => M) = MatOp.mmul (fun _ => M) := by
  apply MatOp.ext
  rintro ⟨k,j⟩ ⟨l,i⟩
  rw [mop_get, MatOp.mmul_get]
  change w.cf₀ (M j i • w.mode l) k = _
  rw [map_smul, cf₀_mode]
  rfl

theorem mop_one [DecidableEq I] : w.mop (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  classical
  rw [mop_const]
  apply MatOp.ext
  rintro ⟨k,i⟩ ⟨l,j⟩
  rw [MatOp.mmul_get, MatOp.one_get]
  simp [Matrix.one_apply, unit_apply, ite_and]

theorem mode_mul_int {f : X → ℂ} (hf : Integrable f w.μ) (k) :
    Integrable (fun x => f x * w.mode k x) w.μ :=
  (memLp_one_iff_integrable.mpr hf).integrable_mul (w.memLp_mode (p := ⊤) k)

variable [Fintype I] [Fintype J] {F : X → Matrix J I ℂ}

theorem mop_int (hf : Integrable F w.μ) (q p) :
    (w.mop F).get q p =
      ∫ x, conj (w.mode q.1 x) * (F x q.2 p.2 * w.mode p.1 x) ∂w.μ := by
  rw [mop_get]
  exact w.cf₀_apply (w.mode_mul_int (matrix_int_iff.mp hf _ _) _) _

theorem mul_wave {p} (hf : MemLp F p w.μ) (k) :
    MemLp (fun x => F x *ᵥ w.wave k x) p w.μ :=
  mulVec_mem hf (w.memLp_wave (q := ⊤) _)

theorem mul_wave_int (hf : Integrable F w.μ) (k) :
    Integrable (fun x => F x *ᵥ w.wave k x) w.μ :=
  memLp_one_iff_integrable.mp (w.mul_wave (memLp_one_iff_integrable.mpr hf) _)

theorem mop_fits (hf : MemLp F 2 w.μ) (p) : Fits 1 ((w.mop F).col p) := by
  rw [mop_col_wave]
  exact w.fits_cf (w.mul_wave hf p)

theorem mop_cf (hf : MemLp F 2 w.μ) {g} (hg : MemLp g 2 w.μ) :
    w.mop F (w.cf g) = w.cf (fun x => F x *ᵥ g x) := by
  classical
  funext q
  rw [MatOp.ap_eq, dag_mop, mop_col_wave, w.pair_cf (w.mul_wave (transp_mem hf) _) hg,
    w.cf_apply (memLp_one_iff_integrable.mp (mulVec_mem hf hg))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
  simp [wave, dotProduct, unit_apply, apply_ite conj]

theorem mop_mul [Fintype L] (hf : MemLp F 2 w.μ) {G : X → Matrix I L ℂ} (hg : MemLp G 2 w.μ) :
    w.mop F ⊚ w.mop G = w.mop (fun x => F x * G x) := by
  refine MatOp.ext fun q p => ?_
  rw [MatOp.mul_get, mop_col_wave, w.mop_cf hf (w.mul_wave hg p),
    ← MatOp.col_apply, mop_col_wave]
  simp only [Matrix.mulVec_mulVec]

theorem cf_onto {u : Arr (K × I)} (hu : Fits 1 u) :
    ∃ f, MemLp f 2 w.μ ∧ w.cf f = u := by
  choose f hf h using fun i => w.cf₀_onto ((fits_fiber_iff (w := 1)).mp hu i)
  exact ⟨fun x i => f i x, .of_eval hf, funext fun p => by rw [cf_def, h]; rfl⟩

theorem mop_exact (hf : AEStronglyMeasurable F w.μ) {A} (hA : 0 ≤ A)
    (hb : ∀ᵐ x ∂w.μ, ∀ v : Arr I, ∑ j, ‖(F x *ᵥ v) j‖ ^ 2 ≤ A ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    MBd 1 1 (w.mop F) A where
  nonneg := hA
  ap hu := by
    obtain ⟨f,hm,rfl⟩ := w.cf_onto hu.fits
    have h : MemLp F ⊤ w.μ := .of_bound hf A (hb.mono fun _ => norm_of_op hA)
    rw [w.mop_cf (h.mono_exponent le_top) hm, w.ball_cf_iff (mulVec_mem h hm), mul_pow]
    rw [w.ball_cf_iff hm] at hu
    refine ⟨mul_nonneg hA hu.1, le_trans ?_ (mul_le_mul_of_nonneg_left hu.2 (sq_nonneg _))⟩
    rw [← integral_const_mul]
    exact integral_mono_ae (integrable_sum_sq (mulVec_mem h hm))
      ((integrable_sum_sq hm).const_mul _) (hb.mono fun x hx => hx _)

variable [Nonempty K]

theorem ne_zero : NeZero w.μ := by
  obtain ⟨k⟩ := ‹Nonempty K›
  exact ⟨fun h => by simpa [h] using Basis.orth (w := w) k k⟩

theorem mop_bd (hf : AEStronglyMeasurable F w.μ) {A} (h : ∀ᵐ x ∂w.μ, ‖F x‖ ≤ A) :
    MBd 1 1 (w.mop F) (dimCost I J * A) := by
  have := w.ne_zero
  obtain ⟨x,hx⟩ := h.exists
  exact w.mop_exact hf (mul_nonneg (dimCost_nonneg ..) ((norm_nonneg _).trans hx))
    (h.mono fun _ => op_bound)

theorem mop_maps (hf : MemLp F ⊤ w.μ) : MMaps 1 1 (w.mop F) := by
  refine ⟨_, w.mop_bd hf.aestronglyMeasurable (A := (eLpNorm F ⊤ w.μ).toReal) ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := w.μ) (f := F)] with x hx
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (by
    simpa [eLpNorm_exponent_top hf.aestronglyMeasurable] using hx)

end

/-! ## Scalar case -/

theorem sop_congr {f g : X → ℂ} (h : f =ᵐ[w.μ] g) :
    w.sop (I := I) f = w.sop g := w.mop_congr (h.mono fun _ => congrArg scalarMat)

theorem sop_col (f : X → ℂ) (p : K × I) :
    (w.sop f).col p = w.cf (fun x => f x • w.wave p x) := by
  rw [sop_eq, mop_col]
  exact congrArg _ (funext fun x => funext fun i => by
    simp [scalarMat_apply, wave]; ring)

section
variable [w.Basis] {f : X → ℂ}

theorem sop_int (hf : Integrable f w.μ) (q p : K × I) :
    (w.sop f).get q p =
      (∫ x, conj (w.mode q.1 x) * (f x * w.mode p.1 x) ∂w.μ) * unit p.2 q.2 := by
  rw [← MatOp.col_apply, sop_col, cf_def]
  simp only [Pi.smul_apply, wave, smul_eq_mul, ← mul_assoc]
  rw [w.cf₀_apply ((w.mode_mul_int hf _).mul_const _)]
  simp only [← mul_assoc, integral_mul_const]

theorem sop_const (a : ℂ) : w.sop (I := I) (fun _ => a) = a • 1 := by
  classical
  rw [sop_eq, scalarMat_eq, ← w.mop_one]
  exact w.mop.map_smul a _

theorem sop_one : w.sop (I := I) 1 = 1 := (w.sop_const _).trans (one_smul ..)

variable [Fintype I] [Fintype J] {F : X → Matrix J I ℂ}

theorem sop_mop (hf : MemLp f 2 w.μ) (h : MemLp F 2 w.μ) :
    w.sop f ⊚ w.mop F = w.mop (fun x => f x • F x) := by
  classical
  rw [sop_eq, w.mop_mul (scalar_mem hf) h]
  simp [scalarMat_eq]

theorem mop_sop (h : MemLp F 2 w.μ) (hf : MemLp f 2 w.μ) :
    w.mop F ⊚ w.sop f = w.mop (fun x => f x • F x) := by
  classical
  rw [sop_eq, w.mop_mul h (scalar_mem hf)]
  simp [scalarMat_eq]

theorem sop_mul (hf : MemLp f 2 w.μ) {g} (hg : MemLp g 2 w.μ) :
    w.sop (I := I) f ⊚ w.sop g = w.sop (fun x => f x * g x) := by
  rw [w.sop_eq g, w.sop_mop hf (scalar_mem hg), sop_eq]
  simp only [← LinearMap.map_smul, smul_eq_mul]

theorem sop_cf (hf : MemLp f 2 w.μ) {g : X → Arr I} (hg : MemLp g 2 w.μ) :
    w.sop f (w.cf g) = w.cf (fun x => f x • g x) := by
  rw [sop_eq, w.mop_cf (scalar_mem hf) hg]
  simp only [scalar_mulVec]

theorem sop_bd [Nonempty K] (hf : AEStronglyMeasurable f w.μ)
    {A} (h : ∀ᵐ x ∂w.μ, ‖f x‖ ≤ A) : MBd 1 1 (w.sop (I := I) f) A := by
  have := w.ne_zero
  obtain ⟨x,hx⟩ := h.exists
  rw [sop_eq]
  refine w.mop_exact (scalar_mem (p := 2) (.of_bound hf A h)).aestronglyMeasurable ((norm_nonneg _).trans hx) ?_
  filter_upwards [h] with y hy
  intro v
  simp only [scalar_mulVec, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity)

end
end Modes

namespace Build
open Modes
variable [PeterAPI]

theorem cMatrix : Base.CMatrix where
  matrixOp_congr := cylWaves.mop_congr
  matrixOp_const := cylWaves.mop_const
  matrixOp_one := cylWaves.mop_one
  matrixOp_col := cylWaves.mop_col
  matrixOp_col_wave := cylWaves.mop_col_wave
  matrixOp_mul_matrixOp h g := cylWaves.mop_mul h g
  matrixOp_get := cylWaves.mop_int
  matrixOp_coeff := cylWaves.mop_cf
  fits_matrixOp_col := cylWaves.mop_fits
  mat hg hp h := ⟨hp.map₂ hg.per (· *ᵥ ·), mulVec_mem h hg.memLp, by
    rw [← hg.coeff_eq]
    exact (cylWaves.mop_cf (h.mono_exponent le_top) hg.memLp).symm⟩
  mbd_matrixOp_exact := cylWaves.mop_exact
  mbd_matrixOp := cylWaves.mop_bd
  mmaps_matrixOp := cylWaves.mop_maps

theorem cScalar : Base.CScalar where
  scalarOp_congr := cylWaves.sop_congr
  scalarOp_const := cylWaves.sop_const
  scalarOp_one := cylWaves.sop_one
  scalarOp_col := cylWaves.sop_col
  scalarOp_get := cylWaves.sop_int
  scalarOp_mul_scalarOp := cylWaves.sop_mul
  scalarOp_coeff := cylWaves.sop_cf
  fits_scalarOp_col h := cylWaves.mop_fits (scalar_mem h)
  scalar hg hp h := ⟨hp.map₂ hg.per (· • ·), h.smul hg.memLp, by
    rw [← hg.coeff_eq]
    exact (cylWaves.sop_cf (h.mono_exponent le_top) hg.memLp).symm⟩
  mbd_scalarOp := cylWaves.sop_bd
  mmaps_scalarOp h := cylWaves.mop_maps (scalar_mem h)
  matrixOp_mul_scalarOp := cylWaves.mop_sop
  scalarOp_mul_matrixOp := cylWaves.sop_mop

theorem sMatrix : Base.SMatrix where
  smatrixOp_congr := spaceWaves.mop_congr
  smatrixOp_const := spaceWaves.mop_const
  smatrixOp_one := spaceWaves.mop_one
  smatrixOp_col := spaceWaves.mop_col
  smatrixOp_col_wave := spaceWaves.mop_col_wave
  smatrixOp_mul_smatrixOp h g := spaceWaves.mop_mul h g
  smatrixOp_get := spaceWaves.mop_int
  smatrixOp_scoeff := spaceWaves.mop_cf
  fits_smatrixOp_col := spaceWaves.mop_fits
  mat hg h := ⟨mulVec_mem h hg.memLp, by
    rw [← hg.coeff_eq]
    exact (spaceWaves.mop_cf (h.mono_exponent le_top) hg.memLp).symm⟩
  mbd_smatrixOp_exact := spaceWaves.mop_exact
  mbd_smatrixOp := spaceWaves.mop_bd
  mmaps_smatrixOp := spaceWaves.mop_maps

theorem sScalar : Base.SScalar where
  sscalarOp_congr := spaceWaves.sop_congr
  sscalarOp_const := spaceWaves.sop_const
  sscalarOp_one := spaceWaves.sop_one
  sscalarOp_col := spaceWaves.sop_col
  sscalarOp_get := spaceWaves.sop_int
  sscalarOp_mul_sscalarOp := spaceWaves.sop_mul
  sscalarOp_scoeff := spaceWaves.sop_cf
  fits_sscalarOp_col h := spaceWaves.mop_fits (scalar_mem h)
  scalar hg h := ⟨h.smul hg.memLp, by
    rw [← hg.coeff_eq]
    exact (spaceWaves.sop_cf (h.mono_exponent le_top) hg.memLp).symm⟩
  mbd_sscalarOp := spaceWaves.sop_bd
  mmaps_sscalarOp h := spaceWaves.mop_maps (scalar_mem h)
  smatrixOp_mul_sscalarOp := spaceWaves.mop_sop
  sscalarOp_mul_smatrixOp := spaceWaves.sop_mop

end Build

/-! ## Transport of multipliers -/

namespace Modes
attribute [local instance] Basis.finite
variable (w : Modes X K)

section
variable [w.Basis] [Fintype I] {f : X → Arr I}

theorem cf_eq_ae (hf : MemLp f 2 w.μ) {g} (hg : MemLp g 2 w.μ) (h : w.cf f = w.cf g) :
    f =ᵐ[w.μ] g := by
  rw [← sub_eq_zero, ← map_sub] at h
  have h₀ (i) : (fun x => (f-g) x i) =ᵐ[w.μ] 0 := by
    refine Basis.total ((hf.sub hg).eval i) fun k => ?_
    rw [← w.cf_apply ((hf.sub hg).integrable (by norm_num)) (k,i), h]
    rfl
  filter_upwards [ae_all_iff.mpr h₀] with x hx
  exact funext fun i => sub_eq_zero.mp (hx i)

theorem mop_fin (F : X → Matrix J I ℂ) (hf : MemLp f 2 w.μ) (h : FinSupp (w.cf f)) :
    w.mop F (w.cf f) = w.cf (fun x => F x *ᵥ f x) := by
  suffices ∀ u, FinSupp u → ∃ g, MemLp g 2 w.μ ∧ w.cf g = u ∧
      w.mop F u = w.cf (fun x => F x *ᵥ g x) by
    obtain ⟨g,hg,e,eq⟩ := this _ h
    rw [eq]
    exact w.cf_congr ((w.cf_eq_ae hg hf e).mono fun _ => congrArg _)
  intro u hu
  refine FinSupp.induction (fun u => ∃ g, MemLp g 2 w.μ ∧ w.cf g = u ∧
    w.mop F u = w.cf (fun x => F x *ᵥ g x)) ?_ ?_ ?_ ?_ hu
  · exact ⟨0, MemLp.zero, map_zero _, by simp [show (fun _ : X => (0:Arr J)) = 0 from rfl]⟩
  · exact fun i => ⟨_, w.memLp_wave i, w.cf_wave i, by rw [MatOp.ap_unit, mop_col_wave]⟩
  · rintro c _ ⟨g,hg,rfl,eq⟩
    exact ⟨_, hg.const_smul c, map_smul .., by
      rw [map_smul, eq, ← map_smul]
      simp only [Pi.smul_apply, Matrix.mulVec_smul]; rfl⟩
  · rintro _ _ ⟨g,hg,rfl,eq⟩ ⟨k,hk,rfl,e⟩
    exact ⟨_, hg.add hk, map_add .., by
      rw [map_add, eq, e, ← map_add]
      simp only [Pi.add_apply, Matrix.mulVec_add]; rfl⟩

/-- Transport checked on waves and their products with F. -/
theorem mop_transport {T : MatOp (K × I) (K × I)} {U : MatOp (K × J) (K × J)}
    (F : X → Matrix J I ℂ) (g : X → X) (hfin : T.ColFin)
    (hw : ∀ p : K × I, MemLp (fun x => w.wave p (g x)) 2 w.μ)
    (h : ∀ p, T (w.cf (w.wave p)) = w.cf (fun x => w.wave p (g x)))
    (hf : ∀ p, U (w.cf (fun x => F x *ᵥ w.wave p x)) =
      w.cf (fun x => F (g x) *ᵥ w.wave p (g x))) :
    U ⊚ w.mop F = w.mop (F ∘ g) ⊚ T := by
  simp only [cf_wave, MatOp.ap_unit] at h
  refine MatOp.ext fun q p => ?_
  rw [MatOp.mul_get, mop_col_wave, hf, MatOp.mul_get, h,
    w.mop_fin _ (hw p) (by rw [← h]; exact hfin p)]
  rfl

theorem pull_mop [Fintype J] {T : MatOp (K × I) (K × I)} {U : MatOp (K × J) (K × J)}
    {g : X → X} (mp : MeasurePreserving g w.μ w.μ)
    (h : ∀ {f}, Integrable f w.μ → T (w.cf f) = w.cf (f ∘ g))
    (h' : ∀ {f}, Integrable f w.μ → U (w.cf f) = w.cf (f ∘ g))
    (hfin : T.ColFin) {F} (hf : Integrable F w.μ) :
    U ⊚ w.mop F = w.mop (F ∘ g) ⊚ T :=
  w.mop_transport F g hfin (fun p => (w.memLp_wave p).comp_measurePreserving mp)
    (fun _ => h (memLp_one_iff_integrable.mp (w.memLp_wave _)))
    (fun _ => h' (w.mul_wave_int hf _))

end

/-! ## Reality -/

/-- Reality permutation on modes. -/
structure Reality (s : Signed (K × I)) : Prop where
  snd (p) : (s.idx p).2 = p.2
  conj_mode (p) (x) : conj (w.mode p.1 x) = s.sign p * w.mode (s.idx p).1 x

namespace Reality
variable {w} {s : Signed (K × I)} (h : w.Reality s)
include h

theorem bar_cf (f : X → Arr I) :
    s.bar (w.cf f) = w.cf (fun x => star (f x)) := by
  funext p
  rw [Signed.bar_apply, cf_def, cf_def, cf₀_def, cf₀_def, h.snd,
    ← Complex.star_def, ← hintegral_star, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (funext fun x => by simp [h.conj_mode p, mul_assoc])

theorem bars_mop {t : Signed (K × J)} (g : w.Reality t) (F : X → Matrix J I ℂ) :
    s.bars t (w.mop F) = w.mop (fun x => (F x).map conj) := by
  refine MatOp.ext fun q p => ?_
  rw [← MatOp.col_apply, ← MatOp.col_apply, Signed.bars_col,
    mop_col, mop_col, g.bar_cf, h.snd, ← map_smul]
  refine congrFun (congrArg _ (funext fun x => funext fun j => ?_)) q
  simp only [Pi.smul_apply, Pi.star_apply, Complex.star_def, map_mul, Matrix.map_apply,
    h.conj_mode (s.idx p), Signed.sign_idx, Signed.idx_idx, smul_eq_mul]
  rw [mul_left_comm, ← mul_assoc (s.sign p), Signed.sign_self, one_mul]

theorem bars_sop (f : X → ℂ) :
    s.bars s (w.sop f) = w.sop (fun x => conj (f x)) := by
  rw [sop_eq, sop_eq, h.bars_mop h]
  exact congrArg _ (funext fun x => Matrix.ext fun i j => by simp [scalarMat_apply])

end Reality

variable [MetricSpace X] [BorelSpace X] [w.Basis] [Fintype I]

theorem fn_cf {f : X → Arr I} (hf : MemLp f 2 w.μ) (x i) :
    w.fn (w.cf f) x i =
      smallLim (fun r => ⨍ y in Metric.closedBall (w.wrap x) r, f y i ∂w.μ) := by
  rw [fn_def, pr_cf, w.fn₀_cf₀ (hf.eval i)]

variable {w}
theorem Reality.fn_bar {s : Signed (K × I)} (h : w.Reality s)
    {u} (hu : Fits 1 u) (x) : w.fn (s.bar u) x = star (w.fn u x) := by
  obtain ⟨f,hf,rfl⟩ := w.cf_onto hu
  funext i
  rw [h.bar_cf, Pi.star_apply, w.fn_cf hf, ← smallLim_star, w.fn_cf (f := fun x => star (f x)) hf.star]
  exact congrArg _ (funext fun r => by simp [average_eq, integral_conj])

/-! ## Spatial involutions -/

/-- Physical isometry respecting wraps and measure. -/
structure PhysicalIso (w : Modes X K) (g : X → X) : Prop where
  wrap (x) : w.wrap (g x) = g (w.wrap x)
  inv : Function.Involutive g
  iso : Isometry g
  mp : MeasurePreserving g w.μ w.μ

namespace PhysicalIso
variable {g : X → X} (h : w.PhysicalIso g)
include h

omit [BorelSpace X] [w.Basis] in
theorem emb : MeasurableEmbedding g :=
  (⟨h.inv.toPerm g, h.mp.measurable, h.mp.measurable⟩ : X ≃ᵐ X).measurableEmbedding

theorem fn {T : MatOp (K × I) (K × I)}
    (he : ∀ {f}, Integrable f w.μ → T (w.cf f) = w.cf (f ∘ g))
    {u} (hu : Fits 1 u) (x) : w.fn (T u) x = w.fn u (g x) := by
  obtain ⟨f,hf,rfl⟩ := w.cf_onto hu
  funext i
  rw [he (hf.integrable (by norm_num)), w.fn_cf hf, w.fn_cf (hf.comp_measurePreserving h.mp)]
  refine congrArg _ (funext fun r => ?_)
  rw [setAverage_eq, setAverage_eq, h.wrap,
    ← h.mp.setIntegral_preimage_emb h.emb (fun y => f y i),
    ← h.mp.measureReal_preimage (s := Metric.closedBall (g (w.wrap x)) r)
      measurableSet_closedBall.nullMeasurableSet, h.iso.preimage_closedBall]
  rfl

omit [BorelSpace X] in
theorem cf {f : X → Arr I} (hf : Integrable f w.μ)
    {k l : K} {c : ℂ} (hc : ∀ x, w.mode k (g x) = c * w.mode l x) (i) :
    conj c * w.cf f (l,i) = w.cf (f ∘ g) (k,i) := by
  rw [w.cf_apply hf, w.cf_apply (h.mp.integrable_comp_of_integrable hf)]
  dsimp only [Function.comp_apply]
  rw [← h.mp.integral_comp h.emb (fun x => conj (w.mode k x) * f (g x) i)]
  simp only [h.inv _, hc, map_mul, mul_assoc, integral_const_mul]

end PhysicalIso
end Modes

namespace Build
open Modes PeterAPI
attribute [local instance] signedTheory absoluteApp

private theorem bars_fixed (s : Signed I) (T : MatOp I I) (hT : T.RowFin)
    (h : ∀ u, s.bar (T u) = T (s.bar u)) : s.bars s T = T := by
  refine MatOp.ext fun i j => ?_
  have h' := s.bars_ap_bar s (T := T) (u := s.bar (unit j)) (.of_rowFin hT)
  rw [h, Signed.bar_bar, MatOp.ap_unit, MatOp.ap_unit] at h'
  exact congrFun h' i

theorem sOpp : spaceWaves.PhysicalIso Neg.neg where
  wrap _ := rfl
  inv q := Subtype.ext (neg_neg q.1)
  iso := isometry_iff_dist_eq.mpr fun p q => dist_neg_neg p.1 q.1
  mp := S3.area_mp_neg

theorem sMir : spaceWaves.PhysicalIso S3.mirror where
  wrap _ := rfl
  inv := S3.mirror_mirror
  iso := isometry_iff_dist_eq.mpr fun p q => by
    change dist (-conjQ p.1) (-conjQ q.1) = dist p.1 q.1
    rw [dist_neg_neg, dist_pi_def, dist_pi_def]
    congr 2
    funext i
    fin_cases i
    · exact nndist_neg_neg (p.1 0) _
    · exact nndist_neg_neg (p.1 1) _
    · exact nndist_neg_neg (p.1 2) _
    · rfl
  mp := S3.area_mp_mirror

private theorem cylIso [Period] {g} (h : spaceWaves.PhysicalIso g) :
    cylWaves.PhysicalIso (Prod.map id g) where
  wrap _ := rfl
  inv x := Prod.ext rfl (h.inv x.2)
  iso := isometry_id.prodMap h.iso
  mp := (MeasurePreserving.id timeVol).prod (show MeasurePreserving g area3 area3 from h.mp)

theorem cMir [Period] : cylWaves.PhysicalIso ESU.mirror := cylIso sMir
theorem cOpp [Period] : cylWaves.PhysicalIso ESU.opposite := cylIso sOpp

private theorem conj_pm (n : ℕ) : conj ((-1:ℂ)^n) = (-1)^n := by simp

variable [PeterAPI]

theorem cReal [Period] : cylWaves.Reality (barSigned (I := I)) where
  snd _ := rfl
  conj_mode p x := by simp [cylWaves, cmode, barSigned, conj_psi, mul_left_comm]

private theorem cMirror [Period] [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) :
    mirrorOp (coeff f) = coeff (f ∘ ESU.mirror) := by
  funext ⟨k,i⟩
  rw [mirrorOp_apply, ← conj_smirrorSign]
  apply cMir.cf hf
  intro x
  simp [cylWaves, cmode, ESU.mirror, psi_mirror, mul_left_comm]

private theorem cOpposite [Period] [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) :
    oppositeOp (coeff f) = coeff (f ∘ ESU.opposite) := by
  funext ⟨k,i⟩
  rw [oppositeOp_apply, ← conj_pm]
  apply cOpp.cf hf
  intro x
  dsimp only [cylWaves, cmode, ESU.opposite]
  rw [psi_neg k.2 x.2, mul_left_comm]

theorem cSymmetry : Base.CSymmetry where
  barOp_coeff f := (bar_signed _).trans (cReal.bar_cf f)
  barMat_matrixOp := cReal.bars_mop cReal
  barMat_scalarOp := cReal.bars_sop
  mirrorOp_coeff := cMirror
  oppositeOp_coeff := cOpposite
  mirrorOp_matrixOp := cylWaves.pull_mop cMir.mp (fun h => cMirror h) (fun h => cMirror h)
    (by rw [mirror_signed]; exact Signed.colFin_op _)
  oppositeOp_matrixOp := cylWaves.pull_mop cOpp.mp (fun h => cOpposite h) (fun h => cOpposite h)
    (by rw [oppositeOp_diag]; exact .diag _)
  mirrorOp_scalarOp h := cylWaves.pull_mop cMir.mp (fun h => cMirror h) (fun h => cMirror h)
    (by rw [mirror_signed]; exact Signed.colFin_op _) (scalar_int h)
  oppositeOp_scalarOp h := cylWaves.pull_mop cOpp.mp (fun h => cOpposite h) (fun h => cOpposite h)
    (by rw [oppositeOp_diag]; exact .diag _) (scalar_int h)
  bar hf := ⟨hf.per.map _, hf.memLp.star, by
    rw [← hf.coeff_eq, bar_signed]
    exact (cReal.bar_cf _).symm⟩
  mirror hf := ⟨fun x => hf.per (ESU.mirror x), hf.memLp.comp_measurePreserving cMir.mp, by
    rw [← hf.coeff_eq]
    exact (cMirror (hf.memLp.integrable (by norm_num))).symm⟩
  opposite hf := ⟨fun x => hf.per (ESU.opposite x), hf.memLp.comp_measurePreserving cOpp.mp, by
    rw [← hf.coeff_eq]
    exact (cOpposite (hf.memLp.integrable (by norm_num))).symm⟩
  toFn_barOp hu x := by rw [bar_signed]; exact cReal.fn_bar hu x
  toFn_mirrorOp := cMir.fn (fun h => cMirror h)
  toFn_oppositeOp := cOpp.fn (fun h => cOpposite h)
  colFin_mirrorOp {_} := by rw [mirror_signed]; exact Signed.colFin_op _
  rowFin_mirrorOp {_} := by rw [mirror_signed]; exact Signed.rowFin_op _
  barMat_mirrorOp := bars_fixed _ _
    (by rw [mirror_signed]; exact Signed.rowFin_op _) (fun _ => by
      rw [← bar_signed, ← bar_signed, barOp_mirrorOp])
  barMat_oppositeOp {_} := by
    rw [oppositeOp_diag, barMat, Signed.bars_diag]
    exact congrArg _ (funext fun _ => conj_pm _)
  mirrorOp_oppositeOp := MatOp.ext fun q p => by
    rw [MatOp.mul_get, MatOp.mul_get, ← MatOp.ap_unit, ← MatOp.ap_unit,
      mirrorOp_apply, oppositeOp_apply, oppositeOp_apply, mirrorOp_apply]
    exact mul_left_comm ..

theorem sReal : spaceWaves.Reality (sbarSigned (I := I)) where
  snd _ := rfl
  conj_mode p x := conj_psi p.1 x

private theorem sMirror [Fintype I] {f : S3 → Arr I} (hf : Integrable f area3) :
    smirrorOp (scoeff f) = scoeff (f ∘ S3.mirror) := by
  funext ⟨k,i⟩
  rw [smirrorOp_apply, ← conj_smirrorSign]
  exact sMir.cf hf (psi_mirror k) _

private theorem sOpposite [Fintype I] {f : S3 → Arr I} (hf : Integrable f area3) :
    soppositeOp (scoeff f) = scoeff (f ∘ Neg.neg) := by
  funext ⟨k,i⟩
  rw [soppositeOp_apply, ← conj_pm]
  exact sOpp.cf hf (psi_neg k) _

theorem sSymmetry : Base.SSymmetry where
  sbarOp_scoeff f := (sbar_signed _).trans (sReal.bar_cf f)
  sbarMat_smatrixOp := sReal.bars_mop sReal
  sbarMat_sscalarOp := sReal.bars_sop
  smirrorOp_scoeff := sMirror
  soppositeOp_scoeff := sOpposite
  smirrorOp_smatrixOp := spaceWaves.pull_mop sMir.mp (fun h => sMirror h) (fun h => sMirror h)
    (by rw [smirror_signed]; exact Signed.colFin_op _)
  soppositeOp_smatrixOp := spaceWaves.pull_mop sOpp.mp (fun h => sOpposite h) (fun h => sOpposite h)
    (by rw [soppositeOp]; exact .diag _)
  smirrorOp_sscalarOp h := spaceWaves.pull_mop sMir.mp (fun h => sMirror h) (fun h => sMirror h)
    (by rw [smirror_signed]; exact Signed.colFin_op _) (scalar_int h)
  soppositeOp_sscalarOp h := spaceWaves.pull_mop sOpp.mp (fun h => sOpposite h) (fun h => sOpposite h)
    (by rw [soppositeOp]; exact .diag _) (scalar_int h)
  bar hf := ⟨hf.memLp.star, by
    rw [← hf.coeff_eq, sbar_signed]
    exact (sReal.bar_cf _).symm⟩
  mirror hf := ⟨hf.memLp.comp_measurePreserving sMir.mp, by
    rw [← hf.coeff_eq]
    exact (sMirror (hf.memLp.integrable (by norm_num))).symm⟩
  opposite hf := ⟨hf.memLp.comp_measurePreserving sOpp.mp, by
    rw [← hf.coeff_eq]
    exact (sOpposite (hf.memLp.integrable (by norm_num))).symm⟩
  stoFn_sbarOp hu x := by rw [sbar_signed]; exact sReal.fn_bar hu x
  stoFn_smirrorOp := sMir.fn (fun h => sMirror h)
  stoFn_soppositeOp := sOpp.fn (fun h => sOpposite h)
  colFin_smirrorOp {_} := by rw [smirror_signed]; exact Signed.colFin_op _
  rowFin_smirrorOp {_} := by rw [smirror_signed]; exact Signed.rowFin_op _
  sbarMat_smirrorOp := bars_fixed _ _
    (by rw [smirror_signed]; exact Signed.rowFin_op _) (fun _ => by
      rw [← sbar_signed, ← sbar_signed, sbarOp_smirrorOp])
  sbarMat_soppositeOp {_} := by
    rw [soppositeOp, sbarMat, Signed.bars_diag]
    exact congrArg _ (funext fun _ => conj_pm _)
  smirrorOp_soppositeOp := MatOp.ext fun q p => by
    rw [MatOp.mul_get, MatOp.mul_get, ← MatOp.ap_unit, ← MatOp.ap_unit,
      smirrorOp_apply, soppositeOp_apply, soppositeOp_apply, smirrorOp_apply]
    exact mul_left_comm ..

/-! ## Time shifts -/

section
variable [Base.Periodic]

attribute [local instance] cAnalysis

private theorem shift_cf [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) (hf : Integrable f cylVol) (s) :
    shiftOp s (coeff f) = coeff (fun x => f (ESU.shift s x)) := by
  have hs := memLp_one_iff_integrable.mp (hp.memLp_shift (memLp_one_iff_integrable.mpr hf) s)
  funext p
  have eq : tchar p.1.1 s * conj (tchar p.1.1 s) = 1 := by
    rw [conj_tchar, ← tchar_freq_add, add_neg_cancel, tchar_freq_zero]
  have hg : Per (fun x => conj (cmode p.1 x) * f x p.2) :=
    (cmode_per p.1).map₂ hp (fun a b => conj a * b p.2)
  rw [shiftOp_apply, coeff_apply hf, coeff_apply hs,
    ← hg.integral_shift (cylWaves.integrable_summand (hf.eval _) _) s, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [cmode_shift, map_mul, mul_comm (conj (cmode p.1 x)), mul_assoc, ← mul_assoc, eq, one_mul]

private theorem shift_mop [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hp : Per F) (hf : Integrable F cylVol) (s) :
    shiftOp s ⊚ matrixOp F = matrixOp (fun x => F (ESU.shift s x)) ⊚ shiftOp s :=
  cylWaves.mop_transport F (ESU.shift s) (by rw [shiftOp]; exact .diag _)
    (fun p => (CRep.wave p).per.memLp_shift (CRep.wave p).memLp _)
    (fun p => shift_cf (CRep.wave p).per ((CRep.wave p).memLp.integrable (by norm_num)) _)
    (fun p => shift_cf (hp.map₂ (CRep.wave p).per (· *ᵥ ·)) (cylWaves.mul_wave_int hf p) _)

theorem shiftTheory : Base.ShiftTheory where
  barMat_shiftOp s := by
    rw [shiftOp, barMat, Signed.bars_diag]
    simp only [barSigned, conj_tchar, neg_neg]
  shiftOp_coeff := shift_cf
  shift hf s := ⟨hf.per.shift s, hf.per.memLp_shift hf.memLp _, by
    rw [← hf.coeff_eq]
    exact (shift_cf hf.per (hf.memLp.integrable (by norm_num)) s).symm⟩
  shiftOp_scalarOp hp hf := shift_mop (hp.map scalarMat) (scalar_int hf)
  shiftOp_matrixOp := shift_mop

end
end Build

/-! ## Temporal fibers of a multiplier -/

namespace Build
open Modes
attribute [local instance] cAnalysis sAnalysis cMatrix sMatrix cScalar sScalar

section
variable [Period]

theorem lenRoot_ne : (√Period.len : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Period.len_pos).ne'

theorem lenRoot_sq : (√Period.len : ℂ)^2 = Period.len :=
  by rw [← Complex.ofReal_pow, Real.sq_sqrt Period.len_pos.le]

theorem root_mode (k t) : (√Period.len : ℂ) * tmode k t = tchar k t := by
  rw [tmode, mul_div_cancel₀ _ lenRoot_ne]

theorem char_tc (k) : tcoeff (tchar k) = (√Period.len : ℂ) • unit k := by
  rw [show tchar k = (√Period.len : ℂ) • timeWaves.mode k from funext fun _ => (root_mode ..).symm,
    map_smul, tcoeff, cf₀_mode]

theorem mean_tc {f : ℝ → ℂ} (hf : Integrable f timeVol) (k) :
    tmean f k = tcoeff f k / (√Period.len : ℂ) := by
  rw [tmean, tcoeff, cf₀_apply _ hf]
  simp only [timeWaves, conj_tmode]
  simp only [tmode, smul_eq_mul, div_mul_eq_mul_div, integral_div, div_div]
  rw [← sq, lenRoot_sq, div_eq_inv_mul]

theorem char_mem (k) {p} : MemLp (tchar k) p timeVol :=
  .of_bound (char_smooth k).continuous.aestronglyMeasurable 1 (.of_forall fun _ => (norm_tchar ..).le)

theorem char_mean (k) : tmean (tchar k) = unit k := by
  funext l
  rw [mean_tc (memLp_one_iff_integrable.mp (char_mem k)), char_tc, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ lenRoot_ne]

theorem tc_shift (f : ℝ → ℂ) (k l) :
    tcoeff (fun t => tchar l t * f t) k = tcoeff f (k-l) := by
  simp only [tcoeff, cf₀_def, timeWaves, conj_tmode, ← mul_assoc]
  simp only [tmode, div_mul_eq_mul_div, ← tchar_freq_add, show -k+l = -(k-l) by omega]

theorem tc_mode (f : ℝ → ℂ) (k l) :
    tcoeff (fun t => tmode l t * f t) k = (√Period.len : ℂ)⁻¹ * tcoeff f (k-l) := by
  rw [← tc_shift, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
  simp only [tmode, div_eq_inv_mul, mul_assoc]
  rfl

theorem mean_map {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (L : E →ₗ[ℂ] F) {f : ℝ → E} (hf : Integrable f timeVol) (k) :
    L (tmean f k) = tmean (fun t => L (f t)) k := by
  have hi : Integrable (fun t => tchar (-k) t • f t) timeVol :=
    memLp_one_iff_integrable.mp ((char_mem (p := ⊤) _).smul (memLp_one_iff_integrable.mpr hf))
  let := FiniteDimensional.complete ℂ E
  let := FiniteDimensional.complete ℂ F
  simp only [tmean, map_smul]
  congr 1
  exact (L.toContinuousLinearMap.integral_comp_comm hi).symm.trans
    (integral_congr_ae (.of_forall fun _ => map_smul L _ _))

theorem mean_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (v : E) (k) : tmean (fun _ => v) k = unit 0 k • v := by
  simpa [char_mean] using
    (mean_map (LinearMap.toSpanSingleton ℂ E v)
      (memLp_one_iff_integrable.mp (char_mem 0)) k).symm

variable [PeterAPI]

theorem cf_fiber [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) (k) :
    fiber k (coeff f) = scoeff (fun q i => tcoeff (fun t => f (t,q) i) k) := by
  funext ⟨l,i⟩
  rw [fiber_apply, coeff_apply hf, scoeff, cf_def]
  refine Eq.trans ?_ (spaceWaves.integral_prod_mode timeWaves (hf.eval i).swap l k)
  rw [cylVol, ← integral_prod_swap]
  exact integral_congr_ae (.of_forall fun p => by dsimp [cmode]; rw [mul_comm (tmode ..)]; rfl)

section
variable [Fintype I] [Fintype J]

theorem block_tc {F : ESU → Matrix J I ℂ} (hf : Integrable F cylVol) (k l) :
    fiberBlock k l (matrixOp F) = smatrixOp (fun q =>
      Matrix.of fun j i => (√Period.len : ℂ)⁻¹ * tcoeff (fun t => F (t,q) j i) (k-l)) := by
  refine MatOp.ext fun q p => ?_
  rw [fiberBlock_get, ← MatOp.col_apply, matrixOp_col, ← fiber_apply k (coeff _) q,
    ← MatOp.col_apply, smatrixOp_col, cf_fiber]
  · refine congrFun (congrArg scoeff ?_) q
    funext x j
    dsimp only [cmode, Matrix.of_apply]
    rw [← tc_mode, mul_comm _ (S3.psi ..), ← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
    refine congrFun (congrArg tcoeff (funext fun _ => ?_)) _
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · exact .of_eval fun j => cylWaves.mode_mul_int (matrix_int_iff.mp hf _ _) _

private theorem block {F : ESU → Matrix J I ℂ} (hf : Integrable F cylVol) (k l) :
    fiberBlock k l (matrixOp F) = smatrixOp (fun q => tmean (fun t => F (t,q)) (k-l)) := by
  rw [block_tc hf]
  apply smatrixOp_congr
  filter_upwards [hf.prod_left_ae] with q hq
  ext j i
  rw [Matrix.of_apply, ← div_eq_inv_mul,
    ← mean_tc (matrix_int_iff.mp hq j i)]
  exact (mean_map (Matrix.entryLinearMap ℂ ℂ j i) hq _).symm

private theorem block_scalar {f : ESU → ℂ} (hf : Integrable f cylVol) (k l) :
    fiberBlock k l (scalarOp (I := I) f) = sscalarOp (fun q => tmean (fun t => f (t,q)) (k-l)) :=
  (block (scalar_int hf) k l).trans (smatrixOp_congr (hf.prod_left_ae.mono fun _ hx =>
    (mean_map (scalarMat (I := I)) hx (k-l)).symm))

private theorem matrix_space {F : S3 → Matrix J I ℂ} (hf : Integrable F area3) :
    matrixOp (fun x => F x.2) = fiberOp (fun _ => smatrixOp F) := by
  refine fiberBlock_ext fun k l => ?_
  rw [block (hf.comp_snd _), fiberBlock_fiberOp]
  simp only [mean_const, unit_apply, sub_eq_zero]
  split
  · simp
  · simp; exact map_zero _

end

theorem char_col (k l) (q i) :
    (scalarOp (I := I) (fun x => tchar k x.1)).col ((l,q),i) = unit ((k+l,q),i) := by
  rw [scalarOp_col]
  refine Eq.trans ?_ (cylWaves.cf_wave _)
  refine congrArg coeff (funext fun x => ?_)
  change tchar k x.1 • cWave _ _ = cWave _ _
  simp only [cWave, cmode, tmode, tchar_freq_add, mul_div_assoc, mul_assoc, mul_smul]

private theorem char_op (k) :
    scalarOp (I := I) (fun x => tchar k x.1) =
      MatOp.reindex (fun p => ((p.1.1 - k, p.1.2), p.2)) := by
  classical
  apply MatOp.ext
  rintro ⟨⟨n,q⟩,j⟩ ⟨⟨l,q'⟩,i⟩
  rw [← MatOp.col_apply, char_col, MatOp.reindex_get]
  simp [unit_apply, sub_eq_iff_eq_add', Prod.mk.injEq]

end

variable [PeterAPI]

theorem fiberMultiplication : Base.FiberMultiplication where
  fiberBlock_matrixOp := block
  matrixOp_space := matrix_space
  fiberBlock_matrixOp_time {_ _} _ _ _ {F} h k l :=
    (block (h.comp_fst _) k l).trans (smatrixOp_const (tmean F (k-l)))
  fiberBlock_scalarOp := block_scalar
  scalarOp_space h := matrix_space (scalar_int h)
  fiberBlock_scalarOp_time {I} _ _ {f} h k l :=
    (block_scalar (h.comp_fst _) k l).trans (sscalarOp_const (I := I) (tmean f (k-l)))
  tmean_eq := mean_tc
  tmean_tchar := char_mean
  scalarOp_tchar := char_op
  fiber_scalarOp_tchar k l u := by
    rw [char_op]
    funext q
    rw [fiber_apply, MatOp.reindex_ap]; rfl
  rowFin_scalarOp_tchar k := by rw [char_op]; exact .reindex _
  colFin_scalarOp_tchar k := by
    rintro ⟨⟨l,q⟩,i⟩
    rw [char_col]
    exact FinSupp.unit _
  scalarOp_tchar_fiberOp k T := by
    apply MatOp.ext
    rintro ⟨⟨n,q⟩,j⟩ ⟨⟨l,q'⟩,i⟩
    rw [MatOp.mul_get (fiberOp _), char_col, MatOp.ap_unit, MatOp.col_apply, char_op,
      MatOp.reindex_mul_get, fiberOp_get, fiberOp_get]
    simp only [sub_eq_iff_eq_add']

end Build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
