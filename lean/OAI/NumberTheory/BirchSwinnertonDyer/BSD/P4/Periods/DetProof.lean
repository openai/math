module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BoundedLifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpElementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods
open Common

variable (A : AV ℚ) [A.BlochSetup]

open scoped Analytic

variable (F : Type) [NormedField F] [Algebra ℚ F]

public def archLog (i : Fin A.rank) : A.G.pts F →+ ℝ :=
  (Pi.evalAddMonoidHom (fun _ => ℝ) i).comp (A.blochLog A.classG (algebraMap ℚ F))

public lemma continuous_archLog (i) : Continuous (archLog A F i) :=
  (continuous_apply i).comp (A.continuous_blochLog _ _)

private lemma archLog_torus (i) (x) :
    archLog A ℝ i (A.inclG.onPts ℝ x) = Real.log ‖(x i).toMul.val‖ :=
  A.poincare.blochLog_incl A.classG _ x i

private lemma archLog_liftP (i j) :
    archLog A ℝ i (A.G.extend ℚ ℝ (2 • A.liftP j)) =
      -(2 * (A.blochMult : ℝ)) * A.height (algebraMap ℚ ℚ) (A.blochP j) (A.blochQ i) := by
  have h : archLog A ℝ i (A.G.extend ℚ ℝ (A.liftP j)) =
      -A.height (algebraMap ℚ ℚ) (A.projG.onPts ℚ (A.liftP j)) (A.classG i) :=
    A.blochLog_real A.classG _ (A.liftP_mem_allBounded j) i
  rw [map_nsmul, map_nsmul, h, A.projG_liftP, A.classG_apply, ← A.heightBilin_apply,
    map_nsmul, A.heightBilin_apply]
  simp [nsmul_eq_mul, mul_assoc]

public lemma archLog_mark (i j) :
    archLog A ℂ i (A.G.extend ℚ ℂ ((A.mark (.inr j)).point ())) =
      -(2 * (A.blochMult : ℝ)) * A.height (algebraMap ℚ ℚ) (A.blochP j) (A.blochQ i) := by
  rw [A.mark_point_inr, ← archLog_liftP, ← A.G.extend_extend (T := ℝ)]
  exact congrFun (A.blochLog_complex A.classG _) i

/-- Existence of the new coordinate rows: torus-coordinate real log norm,
precomposed with exponential. -/
public theorem rows :
    ∃ r : Fin A.rank → A.G.LieOver ℝ →ₗ[ℝ] ℝ,
    (∀ i j, r i (A.basisGOver ℝ (.inr j)) = if i = j then 1 else 0) ∧
    (∀ i j, r i (A.markLog (.inl j)) = 0) ∧
    (∀ i j, r i (A.markLog (.inr j)) =
      -(2 * (A.blochMult : ℝ)) * A.height (algebraMap ℚ ℚ) (A.blochP j) (A.blochQ i)) := by
  let r (i : Fin A.rank) :=
    (((archLog A ℝ i).comp (A.G.expOver ℝ)).toRealLinearMap
      ((continuous_archLog A ℝ i).comp A.G.continuous_expOver)).toLinearMap
  have hr (i) (x) : r i x = archLog A ℝ i (A.G.expOver ℝ x) := rfl
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i j
    rw [hr, A.basisGOver_inr, ← (A.torG j).onPts_expOver]
    let x := (GS.Gm ℚ).expOver ℝ ((GS.Gm.dlog ℝ).symm 1)
    change archLog A ℝ i (A.inclG.onPts ℝ ((GS.piι (fun _ => GS.Gm ℚ) j).app _ x)) = _
    rw [archLog_torus, GS.piι_app]
    split
    · next he =>
      rw [he, Pi.single_eq_same]
      dsimp only [x]
      rw [GS.Gm.expOver_real, LinearEquiv.apply_symm_apply, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.log_exp]
    · next he =>
      rw [Pi.single_eq_of_ne he]
      change Real.log ‖(1:ℝ)‖ = 0
      rw [norm_one, Real.log_one]
  · intro i j
    rw [hr, AV.markLog_inl, (A.G.mem_realLattice _).mp (A.realBasisG j).property, map_zero]
  · intro i j
    rw [hr, AV.markLog_inr, A.exp_logP, archLog_liftP]

public theorem component_mul_det :
    A.realComponents * |A.perG.det| =
      A.period * (2 * (A.blochMult : ℝ)) ^ A.rank * A.regulator := by
  obtain ⟨r, hr₁, hr₂, hr₃⟩ := rows A
  have hdet := det_blocks (A.basisGOver ℝ) (A.basisAbOver ℝ) (A.projG.lieOver ℝ) r
    (A.projG_basisGOver_inl ℝ) (A.projG_basisGOver_inr ℝ) hr₁ A.markLog hr₂
  have left : A.period = A.realComponents * |(Matrix.of fun i j =>
      (A.basisAbOver ℝ).repr (A.projG.lieOver ℝ (A.markLog (.inl j))) i).det| := by
    simp only [A.markLog_inl, A.projG_realBasisG]
    exact A.period_eq_det' _ _ A.isNeronBasis_basisAb
  have right :
      |(Matrix.of fun i j => r i (A.markLog (.inr j))).det| =
        (2 * (A.blochMult : ℝ)) ^ A.rank * A.regulator := by
    let H := Matrix.of fun j i => A.height (algebraMap ℚ ℚ) (A.blochP j) (A.blochQ i)
    have h : (Matrix.of fun i j => r i (A.markLog (.inr j))) =
        -(2 * (A.blochMult : ℝ)) • H.transpose :=
      Matrix.ext hr₃
    rw [h, Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin, abs_mul, abs_pow,
      abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (A.blochMult : ℝ)),
      A.regulator_eq A.isMWBasis_blochP A.isMWBasis_blochQ]
  change A.perG.det = _ at hdet
  rw [hdet, abs_mul, right, ← mul_assoc, ← left, mul_assoc]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods
