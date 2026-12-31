module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalCommandsAsSolidHarmonics
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.VectorCalculus.PlanarTurns
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds

/-!
# Reduction to zonal moments

To test exterior moments against standard real jets, by rotation symmetry
we'll be able to test just against the zonals. This file proves the spanning
observation: real test jets are spanned by zonal jets together with rotation
differences (our application in Paper II A6.7 uses the axial symmetry of
certain integral *moments*, not the symmetry of the flow itself).

We certify spanning by dimension: exhibit an injective linear family in
the span, sending each solid to its angular derivative plus its value at
the pole times the zonal. We work with the image under evaluation (closed
by finite dimensionality); thus there's no need to differentiate
tensor-valued expressions or to average rotations.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace HarmonicTransfer.Meridian

open scoped Matrix Matrix.Norms.Elementwise FastVector FastRealJet

/-! ## Uniqueness for axially symmetric solid harmonics

If an axially symmetric homogeneous harmonic vanishes at the pole, then so
does its axial derivative. By induction the latter vanishes identically;
now differentiate the rotation and Euler equations, which together with
Laplace force zero.
-/

section

variable {n : ℕ} {f : R3 → ℝ}

private def rotEq (f : R3 → ℝ) : Prop :=
  (fun x => x 0 * partialDeriv 1 f x - x 1 * partialDeriv 0 f x) = (0 : R3 → ℝ)

private def homEq (n : ℕ) (f : R3 → ℝ) : Prop :=
  ∀ (t : ℝ) (x : R3), f (t • x) = t ^ n * f x

variable {x : R3}

private lemma diff_pd (hf : ContDiffAt ℝ 2 f x) (k : Fin 3) :
    DifferentiableAt ℝ (partialDeriv k f) x :=
  (contDiffAt_partialDeriv hf (m := 1) k (by norm_num)).differentiableAt one_ne_zero

private lemma diff_coord_pd (hf : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    DifferentiableAt ℝ (fun y => y j * partialDeriv k f y) x :=
  DifferentiableAt.mul (by fun_prop) (diff_pd hf k)

private lemma coord_pd (hf : ContDiffAt ℝ 2 f x) (i j k : Fin 3) :
    partialDeriv i (fun y => y j * partialDeriv k f y) x =
      (if j = i then 1 else 0) * partialDeriv k f x + x j * partialDeriv i (partialDeriv k f) x := by
  rw [partialDeriv_mul _ (by fun_prop) (diff_pd hf k), partialDeriv_coord]

private lemma rot_d (hr : rotEq f) (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    (if 0 = i then 1 else 0) * partialDeriv 1 f x + x 0 * partialDeriv i (partialDeriv 1 f) x -
    ((if 1 = i then 1 else 0) * partialDeriv 0 f x +
      x 1 * partialDeriv i (partialDeriv 0 f) x) = 0 := by
  unfold rotEq at hr
  rw [← coord_pd hf, ← coord_pd hf,
    ← partialDeriv_sub _ (diff_coord_pd hf ..) (diff_coord_pd hf ..), hr, partialDeriv_zero]
  rfl

private lemma rot_z (hr : rotEq f) (hf : ∀ x, ContDiffAt ℝ 2 f x) :
    rotEq (partialDeriv 2 f) := by
  unfold rotEq
  ext x
  rw [partialDeriv_comm 1 2 (hf x), partialDeriv_comm 0 2 (hf x)]
  simpa using rot_d hr (hf x) 2

private lemma hom_z (hh : homEq (n + 1) f) (hf : ∀ x, ContDiffAt ℝ 2 f x) :
    homEq n (partialDeriv 2 f) := by
  intro t x
  have h : EqOn (fun s : ℝ => partialDeriv 2 f (s • x))
    (fun s => s ^ n * partialDeriv 2 f x) {0}ᶜ := by
    intro s hs
    apply mul_left_cancel₀ hs
    have e : (fun y => f (s • y)) = fun y => s ^ (n + 1) • f y := funext (hh s)
    change s • partialDeriv 2 f (s • x) = _
    rw [← partialDeriv_comp_smul, e, partialDeriv_const_smul, smul_eq_mul, pow_succ', mul_assoc]
  have c : Continuous (partialDeriv 2 f) :=
    continuous_iff_continuousAt.mpr fun y => (diff_pd (hf y) 2).continuousAt
  exact h.closure (c.comp (continuous_id.smul continuous_const)) (by fun_prop)
    (dense_compl_singleton 0 t)

private lemma euler (hh : homEq n f) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ f x x = (n : ℝ) * f x := by
  have h (t : ℝ) (_ : 0 < t) : f (t • x) = t ^ (n : ℤ) • f x := by simpa using hh t x
  simpa using HarmProof.euler_homog n (hf.differentiableAt (by decide)) h

private lemma planar_zero (hf : ∀ x, IsHarmonicAt f x) (hr : rotEq f)
    (hh : homEq n f) (hn : (n : ℝ) ≠ 0)
    (hz : partialDeriv 2 f = 0) (x : R3) :
    f x = 0 := by
  have he : (fun y => y 0 * partialDeriv 0 f y + y 1 * partialDeriv 1 f y) =
    fun y => (n : ℝ) • f y := by
    ext y
    simpa [fderiv_eq_sum_partialDeriv, Fin.sum_univ_three, hz] using euler hh (hf y).cd2
  have hf' := (hf x).cd2
  have d (i : Fin 3) := congrArg (fun g => partialDeriv i g x) he
  simp only [partialDeriv_add _ (diff_coord_pd hf' ..) (diff_coord_pd hf' ..),
    coord_pd hf', partialDeriv_const_smul] at d
  simp only [smul_eq_mul] at d
  have ht := (hf x).coordLaplacian_zero
  rw [coordLaplacian, Fin.sum_univ_three, hz, partialDeriv_zero, Pi.zero_apply, add_zero] at ht
  have hc := partialDeriv_comm 0 1 hf'
  have hx : partialDeriv 0 f x = 0 := by
    apply (mul_eq_zero.mp (_ : (n : ℝ) * partialDeriv 0 f x = 0)).resolve_left hn
    rw [← d]
    have h := rot_d hr hf' 1
    simp at h ⊢
    linear_combination x 0 * ht - h + x 1 * hc
  have hy : partialDeriv 1 f x = 0 := by
    apply (mul_eq_zero.mp (_ : (n : ℝ) * partialDeriv 1 f x = 0)).resolve_left hn
    rw [← d]
    have h := rot_d hr hf' 0
    simp at h ⊢
    linear_combination x 1 * ht + h - x 0 * hc
  simpa [hx, hy, hn] using (congrFun he x).symm

private lemma unique_aux [HarmTheory] (hf : ∀ x, IsHarmonicAt f x)
    (hr : rotEq f) (hh : homEq n f) (h0 : f (unitVec 2) = 0) :
    f = 0 := by
  induction n generalizing f with
  | zero =>
      ext x
      have hx := hh 0 x
      have h := hh 0 (unitVec 2)
      simp [h0] at h
      simpa [h] using hx.symm
  | succ n ih =>
      have hf' : ∀ x, ContDiffAt ℝ 2 f x := fun x => (hf x).cd2
      have he : partialDeriv 2 f (unitVec 2) = 0 := by
        rw [partialDeriv, euler hh (hf' _), h0, mul_zero]
      have hz := ih (fun x => (hf x).partialDeriv_harm 2) (rot_z hr hf') (hom_z hh hf') he
      exact funext (planar_zero hf hr hh (by positivity) hz)

end

/-! ## The linear family -/

def rhoMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

variable {d : ℕ}

/-- Jet orbit under axial rotations. -/
def orbit (j : VJet d) (θ : ℝ) := VJet.rotate (rhoMat θ) j

open ISynth

lemma rhoMat_orth (t) : (rhoMat t)ᵀ * rhoMat t = 1 := by
  rw [Matrix.eta_fin_three (rhoMat t)ᵀ, rhoMat, Matrix.mul_fin_three, Matrix.one_fin_three]
  simp [mul_comm, ← sq]

private lemma spin_eq (t : ℝ) (x : R3) :
    (rhoMat (-t))ᵀ.toEuclideanLin x = turn (unitVec 2) t x := by
  rw [turn_z]
  ext i
  fin_cases i <;>
    simp [rhoMat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      sub_eq_add_neg]

private abbrev Tests (d : ℕ) := Fin (d + 1) → R3 → ℝ

private def sample : VJet d →ₗ[ℝ] Tests d where
  toFun j i := (j i).eval
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pole : VJet d →ₗ[ℝ] VJet d where
  toFun j i := sample j i (unitVec 2) • zsolid i.val
  map_add' _ _ := by funext; simp [add_smul]
  map_smul' _ _ := by funext; simp [smul_smul]

private def angular (j : VJet d) : Tests d :=
  fun i x => x 0 * partialDeriv 1 (sample j i) x - x 1 * partialDeriv 0 (sample j i) x

variable [HarmTheory]

private lemma diff_eval (j : VJet d) i x : DifferentiableAt ℝ (sample j i) x :=
  ((j i).harm_eval x).cd2.differentiableAt (by decide)

private lemma zsolid_pole (k : ℕ) : (zsolid k).eval (unitVec 2) ≠ 0 := by
  have e : cylReal (unitVec 2) = (0, 1) := by simp [cylReal]
  rw [zsolid_eval, zscalar, e, Bin.eval_axis]
  simp [zpot, zpotCoeff]
  positivity

variable [HarmColAlgebra]

private lemma limit (j : VJet d) :
    Tendsto (fun t => sample (t⁻¹ • (orbit j (-t) - j))) (𝓝[≠] (0 : ℝ)) (𝓝 (angular j)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun x => ?_
  have e (t) : sample (orbit j (-t)) i x = sample j i (turn (unitVec 2) t x) := by
    rw [← spin_eq]
    exact VJet.tensor_rotate (rhoMat_orth _) (j i) (fun _ => x)
  have r := (diff_eval j i _).hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_turn (a := unitVec 2) (by simp) 0 x)
  simp only [turn_angle_zero] at r
  have c : fderiv ℝ (sample j i) x (cross (unitVec 2) x) = angular j i x := by
    simp [angular, fderiv_eq_sum_partialDeriv, Fin.sum_univ_three, cross]
    ring
  rw [c, hasDerivAt_iff_tendsto_slope] at r
  unfold slope at r
  simpa [e, Function.comp_def] using r

private def angularMap : VJet d →ₗ[ℝ] Tests d where
  toFun := angular
  map_add' j k := tendsto_nhds_unique (limit (j + k)) (by
    simpa [orbit, add_sub_add_comm, smul_add] using (limit j).add (limit k))
  map_smul' r j := tendsto_nhds_unique (limit (r • j)) (by
    have h := (limit j).const_smul r
    simpa only [orbit, map_smul, ← smul_sub, smul_comm _ r, RingHom.id_apply] using h)

private def family : VJet d →ₗ[ℝ] Tests d :=
  angularMap + sample.comp pole

private lemma inj : Function.Injective (family (d := d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro j h
  funext i
  have e (x) : angular j i x + sample j i (unitVec 2) * (zsolid i.val).eval x = 0 :=
    congrFun (congrFun h i) x
  have p : sample j i (unitVec 2) = 0 := by
    simpa [angular, zsolid_pole] using e (unitVec 2)
  have f : (j i).eval = 0 :=
    unique_aux (j i).harm_eval (funext fun x => show angular j i x = 0 by simpa [p] using e x)
      (j i).eval_smul p
  have g := ((j i).deriv_eval 0).symm
  rw [f, iteratedFDeriv_zero, Pi.zero_apply] at g
  exact Subtype.ext ((smul_eq_zero.mp g).resolve_left (by positivity))

/-- Real jets are spanned by zonals and axial rotation differences. -/
theorem zonal_span {P : Submodule ℝ (VJet d)}
    (hz : ∀ i, zunit i ∈ P)
    (diff : ∀ j θ, orbit j θ - j ∈ P) (j) : j ∈ P := by
  have h : LinearMap.range family ≤ P.map sample := by
    rintro _ ⟨v, rfl⟩
    refine (P.map sample).add_mem
      ((P.map sample).closed_of_finiteDimensional.mem_of_tendsto (limit v)
        (Eventually.of_forall fun t => ⟨_, P.smul_mem _ (diff ..), rfl⟩))
      ⟨pole v, ?_, rfl⟩
    rw [← Finset.univ_sum_single (pole v)]
    refine P.sum_mem fun i _ => ?_
    change Pi.single i (sample v i (unitVec 2) • zsolid i.val) ∈ P
    rw [Pi.single_smul]
    exact P.smul_mem _ (hz i)
  have ge := (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.finrank_range_of_inj inj] at ge
  rw [Submodule.eq_top_of_finrank_eq (P.finrank_le.antisymm ge)]
  trivial

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
