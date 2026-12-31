module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Ignition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CabinSolver
public import OAI.Analysis.AsymptoticField.StandardScale.Basic
import OAI.Analysis.AsymptoticField.VecDescent
import OAI.Analysis.AsymptoticField.SpatialIntegral.SpaceIntegralRepresentatives
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase

/-!
# Calibrating the two ends

IV §CA.1b. At receiver, transport the probe to the ends:
reading head applied to minus the translation generator of
the starting field. Pass to limiting profile and limiting reader.
To avoid requiring derivative approximation in the profile
result we integrate by parts (in Col), differentiating the
test function instead.

At sender, dipole calibration.

Entrywise ordinary infinitesimals suffice to give full
invertibility and sharp conditioning.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## The gradient triple

IV §CA.1b. Instead of appealing to analyticity and choosing
non-degenerate offsets, we give three explicit small offsets and
show the gradients are non-degenerate.

Apply a kernel vector `v`, say with largest coordinate 1 at `i`.
Test the vector against a suitable combination of rows: row 0
if i is the last coordinate, else the row shifted along that coordinate,
minus row 0 scaled to match the Gaussian weights approximately.
In either case we get a strict sign on the integral,
because of the small support of χ.
-/

namespace StableCascade.Deletion.Magnet
open LocalizedVorticity Bridge Cabin _root_.MeasureTheory
open scoped Matrix ContDiff FastVector

/-- The read coordinate (1) of the standard profile, before shifting. -/
def peel (x : R3) : ℝ := ((-1 / 2 : ℝ) • x 2) * gaussianKernel 1 x

/-- Contribution in the bumped test of a translation by v.
The reading picks up minus the v derivative. -/
def buzz (x : R3) (v : Fin 3 → ℝ) : ℝ :=
  (v 2 - (x 2 / 2) * (∑ i, x i * v i)) * (gaussianKernel 1 x / 2)

/-- Translation response coefficients for three offsets `skew`. -/
def grid : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => 1 / 100 * ∫ x, partialDeriv j chi x * peel (x - skew i)

lemma peel_eq (x) : shape (unitVec 0) x 1 = peel x := by
  rw [shape_unit, template_one, peel, smul_eq_mul]
  congr 1
  ring

lemma smooth_peel : ContDiff ℝ 1 peel :=
  (show ContDiff ℝ 1 (fun x : R3 => (-1 / 2 : ℝ) • x 2) by fun_prop).mul
    ((contDiff_gaussianKernel _).of_le (by decide))

lemma buzz_eq (x y v) :
    buzz (x - y) v = ∑ j, -partialDeriv j (fun a => peel (a - y)) x * v j := by
  have d : DifferentiableAt ℝ (fun a : R3 => (-1 / 2 : ℝ) • a 2) (x + -y) := by fun_prop
  have g := (contDiff_gaussianKernel (1 : ℝ)).differentiable (by decide) (x + -y)
  simp only [sub_eq_add_neg, partialDeriv_comp_add_right]
  unfold peel
  simp only [buzz, partialDeriv_mul _ d g, partialDeriv_gaussianKernel,
    partialDeriv_const_smul, partialDeriv_coord]
  generalize x + -y = z
  simp [Fin.sum_univ_succ]
  ring

lemma grid_apply (i v) :
    (grid *ᵥ v) i = 1 / 100 * ∫ x, chi x * buzz (x - skew i) v := by
  have h : ContDiff ℝ 1 (fun x => peel (x - skew i)) := smooth_peel.comp (by fun_prop)
  simp_rw [buzz_eq, Finset.mul_sum]
  rw [integral_finsetSum, Finset.mul_sum]
  swap
  · exact fun j _ => mul_chi_integrable
      ((contDiff_partialDeriv h (m := 0) j (by decide)).continuous.neg.mul continuous_const)
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [grid, Matrix.of_apply, integral_partialDeriv_mul (contDiff_chi.of_le (by decide))
    chi_compact (fun _ _ => h.contDiffAt)]
  simp_rw [← mul_assoc, mul_neg]
  rw [integral_mul_const, integral_neg]
  rw [← mul_neg, mul_assoc]

def spot : R3 := !₂[0.5, 0, 0.01]

variable {x : R3} {v : Fin 3 → ℝ} {i : Fin 3}

lemma correction (hx : chi x ≠ 0) (hv : ∀ j, |v j| ≤ 1) :
    |x 2 / 2 * ∑ j, x j * v j| < 1 := by
  rw [abs_mul]
  have a := abs_lt.mp (chi_support hx).2.2
  calc
    _ ≤ 0.01 * ∑ _j : Fin 3, (1 * 1 : ℝ) := by
      apply mul_le_mul (abs_le.mpr (by constructor <;> linarith)) _ (abs_nonneg _) (by norm_num)
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul ((PiLp.norm_apply_le x j).trans (norm_lt_one_of_chi hx).le)
        (hv j) (abs_nonneg _) zero_le_one
    _ < 1 := by norm_num

lemma gauss_pos (x : R3) : 0 < gaussianKernel (1 : ℝ) x / 2 := by
  rw [gaussianKernel_real]
  positivity

/-- Adjust Gaussian weight of the centre row to match a shifted row at `spot`. -/
def matchWeight (t : ℝ) (i : Fin 3) := Real.exp (t * spot i / 2 - t ^ 2 / 4)

lemma match_eq (t : ℝ) :
    matchWeight t i * (gaussianKernel 1 x / 2) =
      Real.exp ((spot i - x i) * t / 2) * (gaussianKernel 1 (x - t • unitVec i : R3) / 2) := by
  have h : inner ℝ x (unitVec i) = x i := by
    rw [unitVec, EuclideanSpace.inner_single_right]
    simp
  rw [gaussianKernel_real, gaussianKernel_real, norm_sub_sq_real, real_inner_smul_right, h,
    norm_smul, norm_unitVec, mul_one ‖t‖, Real.norm_eq_abs, sq_abs, matchWeight]
  simp only [← mul_div_assoc]
  rw [mul_left_comm, ← Real.exp_add, mul_left_comm (Real.exp ((spot _ - _) * _ / 2)),
    ← Real.exp_add]
  ring_nf

lemma err_bound {t} (hx : chi x ≠ 0) (ht : 0 < t) (ht' : t < 1) :
    |Real.exp ((spot i - x i) * t / 2) - 1| ≤ 0.001 * t := by
  have a : |spot i - x i| < 0.001 := by
    rw [abs_sub_comm]
    obtain ⟨a, b, c⟩ := chi_support hx
    fin_cases i
    · exact a
    · simpa [spot] using b
    · exact c
  have b : |(spot i - x i) * t / 2| ≤ 0.001 * t / 2 := by
    rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)

lemma shifted (hi : i ≠ 2) {t} (ht : 0 < t) (ht' : t < 1)
    (hv : ∀ j, |v j| ≤ 1) (vi : v i = 1)
    (hx : chi x ≠ 0) : matchWeight t i * buzz x v < buzz (x - t • unitVec i : R3) v := by
  have hsum : ∑ j, (x - t • unitVec i : R3) j * v j = ∑ j, x j * v j - t := by
    simp [sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, vi]
  have hy : (x - t • unitVec i : R3) 2 = x 2 := by simp [hi.symm]
  let s := v 2 - x 2 / 2 * ∑ j, x j * v j
  have hs : |s| ≤ 2 := (abs_sub ..).trans (by linarith [hv 2, correction hx hv])
  have he : s * (Real.exp ((spot i - x i) * t / 2) - 1) ≤ 2 * (0.001 * t) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hs (err_bound hx ht ht') (abs_nonneg _) (by norm_num)
  rw [buzz, buzz, hsum, hy, mul_left_comm, match_eq, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (gauss_pos _)
  unfold s at he
  linarith [mul_lt_mul_of_pos_right (abs_lt.mp (chi_support hx).2.2).1 ht]

lemma detects (hv : ∀ j, |v j| ≤ 1) (vi : v i = 1) : grid *ᵥ v ≠ 0 := by
  intro e
  have hz (i) : (∫ x, chi x * buzz (x - skew i) v) = 0 := by
    have := grid_apply i v
    rw [e, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (by norm_num)
  have h₀ : (∫ x, chi x * buzz x v) = 0 := by simpa [skew] using hz 0
  have c : Continuous (fun x => buzz x v) :=
    Continuous.mul (by fun_prop) ((contDiff_gaussianKernel _).continuous.div_const _)
  by_cases hi : i = 2
  · subst i
    refine (chi_strict c (fun x hx => mul_pos (sub_pos.mpr ?_) (gauss_pos _))).ne h₀
    rw [vi]
    exact (le_abs_self _).trans_lt (correction hx hv)
  let r := matchWeight Mag.offset i
  obtain ⟨j, hj⟩ : ∃ j, skew j = Mag.offset • unitVec i := by
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · cases hi rfl
  have a : Continuous (fun x => buzz (x - skew j) v) := c.comp (by fun_prop)
  have b : Continuous (fun x => r * buzz x v) := continuous_const.mul c
  refine (chi_strict (a.sub b) (fun x hx => sub_pos.mpr ?_)).ne ?_
  · rw [hj]
    exact shifted hi Mag.offset_mem.1 (Mag.offset_mem.2.trans (by norm_num)) hv vi hx
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (mul_chi_integrable a) (mul_chi_integrable b), hz]
  simp_rw [mul_left_comm _ r, integral_const_mul, h₀, mul_zero, sub_zero]

theorem grid_det : grid.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ (fun j => |v j|) Finset.univ_nonempty
  have vi : v i ≠ 0 := by
    intro h
    simp [h] at hi
    exact hv (funext hi)
  have b (j) : |((v i)⁻¹ • v) j| ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, abs_div]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) (abs_nonneg _)
  apply detects (i := i) b (inv_mul_cancel₀ vi)
  rw [Matrix.mulVec_smul, e, smul_zero]

end StableCascade.Deletion.Magnet

/-! ## Rank criterion -/

namespace StableCascade.Deletion.Magnet
open Analysis.AsymptoticField StableCascade ChronologicalExpansion RegularStages CascadeTransport
open CapsuleExposure SensingAperture Set Function Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-- Ordinary standard part. -/
def ST (x : 𝓡) (r : ℝ) := Limited x ∧ residue x = r

variable {x y : 𝓡} {r s : ℝ}

lemma st_represents {z} (hz : Represents z x) (hm : Tendsto z ultra (𝓝 r)) : ST x r :=
  let h := (Rep.anear_sfixed hz).mpr hm
  ⟨h.limited (limited_sfixed _), h.residue⟩

lemma ST.limit (hx : ST x r) {z} (hz : Represents z x) : Tendsto z ultra (𝓝 r) :=
  hx.2 ▸ (Rep.residue hz) hx.1

lemma ST.near (hx : ST x r) (h : ‖y - x‖ < 1) : ST y r :=
  have k : y ≈ₛ x := fun n => h.not_ge (by simpa [norm_abs_eq_norm] using Arch.norm_le n)
  have l := k.limited hx.1
  ⟨l, ((anear_iff_residue l hx.1).mp k).trans hx.2⟩

lemma ST.mul (hx : ST x r) (hy : ST y s) : ST (x * y) (r * s) :=
  ⟨hx.1.mul hy.1, by rw [residue_mul hx.1 hy.1, hx.2, hy.2]⟩

lemma ST.sub (hx : ST x r) (hy : ST y s) : ST (x - y) (r - s) :=
  ⟨hx.1.sub hy.1, by rw [residue_sub hx.1 hy.1, hx.2, hy.2]⟩

/-- If the ordinary limit matrix is nonsingular, the map has bounded-below
sharp norm. Use entrywise limitedness and that det has nonzero residue. -/
lemma rank {R : Matrix (Fin 3) (Fin 3) ℝ}
    (L : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3) (hR : R.det ≠ 0)
      (h : ∀ i j, ST (L (asymptoticUnitVec j) i) (R i j)) (v) :
    ‖v‖ ≤ ‖L v‖ := by
  let A := LinearMap.toMatrix' L
  have hs (i j) : ST (A i j) (R i j) := by
    dsimp only [A]
    rw [LinearMap.toMatrix'_apply]
    exact h i j
  have ha := (Matrix.norm_le_iff zero_le_one).mpr (fun i j => (hs i j).1.norm)
  obtain ⟨B, hB⟩ := exists_represents A
  have hc : Tendsto B ultra (𝓝 R) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => (hs i j).limit (hB i j)))
  have D := st_represents hB.det ((continuous_id.matrix_det.tendsto R).comp hc)
  have hd : 1 ≤ ‖A.det‖ := norm_one (α := 𝓡) ▸
    (Arch.norm_le ((unit_iff_residue D.1).mpr (D.2.symm ▸ hR)))
  simpa only [one_pow, one_mul, A, LinearMap.toMatrix'_mulVec] using norm_le_mulVec hd ha v

/-! ## Integration by parts at receiver -/
open LocalizedVorticity _root_.MeasureTheory
open scoped FastVector ContDiff

lemma lift_chi :
    ∃ f : AsymptoticVector3 → 𝓡, Regular f ∧ ∀ ⦃x y⦄, VRep x y →
      Represents (fun i => chi (x i)) (f y) ∧
      ∀ j, Represents (fun i => partialDeriv j chi (x i))
        (dirDerivWithin univ (asymptoticUnitVec j) f y) := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] R3 := (PiLp.continuousLinearEquiv ..).symm
  have smooth := contDiff_chi.comp L.contDiff
  have compact : HasCompactSupport (chi ∘ L) := chi_compact.comp_homeomorph L.toHomeomorph
  have h : TameOn (fun _ => chi ∘ L) (univ : Set AsymptoticVector3) := by
    refine fun _ _ _ _ => ⟨fun _ => .of_forall (fun _ =>
      (smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt), fun k => ?_⟩
    obtain ⟨C, hC⟩ := (compact.iteratedFDeriv k).exists_bound_of_continuous
      (smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
    exact (PolyGrowth.const C).mono (.of_forall fun _ => (hC _).trans (le_abs_self _))
  obtain ⟨g, hg⟩ := h.exists_sMRepOn 𝓡
  refine ⟨g, hg.regOn, fun x y hx => ⟨hg.repOn trivial hx, fun j => ?_⟩⟩
  refine ((hg.cd uniqueDiffOn_univ (vrep_unitVec j)).repOn trivial hx).congr
    (.of_forall fun i => ?_)
  rw [fderiv_comp _ (contDiff_chi.differentiable (by decide) _) (L.differentiable _), L.fderiv]
  rfl

omit [Scale] in
lemma pd_cont (j) : Continuous (partialDeriv j chi) :=
  (contDiff_partialDeriv contDiff_chi (m := 0) j (by decide)).continuous

omit [Scale] in
lemma pkt_cont {m R} (u : Pkt m R) : Continuous (fun x => u x 1) :=
  (EuclideanSpace.proj 1).continuous.comp u.contDiff.continuous

variable [Params]

/-- If `w` publishes minus the directional derivative of the field published by `u`,
its representatives can be tested via a test on representatives of `u` instead
(differentiate the test, and it suffices for the integrals to coincide in Col). -/
lemma ibp {u : Parcel .send} {w : Parcel .accept} {U W} {j}
    (hu : Wick (printField u)) (hU : Represents U u) (hW : Represents W w)
    (he : printField w = -dirDerivWithin univ (asymptoticUnitVec j) (printField u)) :
    ∃ z : 𝓡, Represents (fun i => ∫ x, chi x * W i x 1) z ∧
      Represents (fun i => ∫ x, partialDeriv j chi x * U i x 1) z := by
  obtain ⟨f, hf, e⟩ := lift_chi
  have hb : BoundedSupport (fun x => printField u x 1) :=
    ⟨wickRadius 0.25, fun x hx => congrFun (hu.out (not_le.mpr hx)) _⟩
  have h := spaceIntegral_smul_dirDerivWithin hf (hu.reg.apply 1) (.inr hb) (asymptoticUnitVec j)
  refine ⟨spaceIntegral (fun x => dirDerivWithin univ
    (asymptoticUnitVec j) f x • printField u x 1), ?_, ?_⟩
  · rw [← neg_neg (spaceIntegral _), ← h]
    rw [show (fun i => ∫ x, chi x * W i x 1) = (fun i => -∫ x, chi x * -(W i x 1))
      by simp_rw [mul_neg, integral_neg, neg_neg]]
    apply Represents.neg
    refine spaceIntegral_represents_v (fun _ _ hx => ?_) (.const 1) ?_ ?_
    · rw [(hu.atPt _).cdr.dirDerivWithin_apply, ← neg_eq_iff_eq_neg.mpr he]
      exact (e hx).1.mul (printField_represents hW hx 1).neg
    · refine .of_forall fun _ x hx => mul_eq_zero_of_left ?_ _
      exact not_ne_iff.mp fun h => (norm_lt_one_of_chi h).not_ge hx.le
    · exact .of_forall fun i => contDiff_chi.continuous.mul (pkt_cont _).neg
  obtain ⟨r, hr⟩ := (hasCompactSupport_partialDeriv chi_compact j).isCompact.isBounded.exists_norm_le
  refine spaceIntegral_represents_v (fun _ _ hx =>
    ((e hx).2 j).mul (printField_represents hU hx 1)) (.const r) ?_ ?_
  · refine .of_forall fun _ x hx => mul_eq_zero_of_left ?_ _
    exact not_ne_iff.mp fun h => hx.not_ge (hr x (subset_tsupport _ h))
  exact .of_forall fun i => (pd_cont j).mul (pkt_cont _)

omit [Scale] [Params] in
lemma converge {U : RepresentativeSequence (R3 → ℝ)} {u : R3 → ℝ}
    (hU : ∀ i, Continuous (U i)) (hu : Continuous u)
    (h : ∀ δ : ℝ, 0 < δ → Ev i, ∀ x, ‖U i x - u x‖ ≤ δ) (j) :
    Tendsto (fun i => ∫ x, partialDeriv j chi x * U i x) ultra
      (𝓝 (∫ x, partialDeriv j chi x * u x)) := by
  have a {f} (hf : Continuous f) : Integrable (fun x => partialDeriv j chi x * f x) :=
    ((pd_cont j).mul hf).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv chi_compact j).mul_right
  have b := (pd_cont j).integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_partialDeriv chi_compact j)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε (∫ x, ‖partialDeriv j chi x‖)
  filter_upwards [h δ hδ] with i hi
  rw [dist_eq_norm_sub, ← integral_sub (a (hU i)) (a hu)]
  refine (norm_integral_le_of_norm_le (b.norm.mul_const δ) (.of_forall fun x => ?_)).trans_lt ?_
  · rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hi x) (norm_nonneg _)
  rwa [integral_mul_const]

lemma bc_small {w : Parcel .accept} {W} (h : Represents W w) (hw : ‖w‖ ≤ 1) :
    Ev i, bcNorm 2 (W i) ≤ tripWidth i ^ (0.05 : ℝ) := by
  have hg : W ≼ scalePower 0 := h.norm_le_exp_iff.mp (by rwa [Real.exp_zero])
  filter_upwards [growth_iff_le_scalePower.mp hg ((inferInstance : Params).S 146 * 0.05)
    (mul_pos (Params.S_pos ..) (by norm_num))] with i hi
  rw [tripWidth, scalePower, ← Real.rpow_mul (Scale.pos i).le]
  exact le_trans ((Sm.bc (W i) _).bcNorm_mono (by decide) (subset_refl _)) hi

section
wvariable Portrait Width.Poly Width.Sized FarApart

/-- Mic starting parcel (lane `i`). -/
abbrev mint (f : Film) (i : Lane) := cget f.mintMic.val i

variable {m : Mode} {f g : Film} {i : Lane} {k : Fin 3}

/-- Which of the three offsets. -/
abbrev axis (i : Lane) (k : Fin 3) := Ev n, Layout.scan n (reprSeq i n) = k

lemma profile (hf : Valid m f) (hi : axis i k)
    {U} (hU : Represents U (mint f i)) {δ} (hδ : 0 < δ) :
    Ev n, ∀ x, ‖ofRealVec ℂ (U n x) - Bridge.shape (unitVec 0) (x - Cabin.skew k)‖ ≤ δ := by
  have hp := Portrait.mic hf (reprSeq i)
    (p := U) (by rw [Ultra.represents_iff.mp (represents_reprSeq i)]; exact hU) δ hδ
  filter_upwards [hp, hi] with n hn he x
  rw [← he]
  exact hn x

lemma mint_bound (hf : Valid m f) (hi : axis i k) :
    WickBound (printField (mint f i)) 1 := by
  obtain ⟨U, hU⟩ := exists_represents (mint f i)
  intro x _
  obtain ⟨X, hX⟩ := VRep.exists_rep x
  rw [← Real.exp_zero, (printField_represents hU hX).norm_le_exp_iff, scalePower_zero]
  refine (Growth.const (11 : ℝ)).mono ?_
  filter_upwards [profile hf hi hU zero_lt_one] with n hn
  have b := Bridge.shape_sup (unitVec 0) (X n - Cabin.skew k)
  rw [norm_unitVec, mul_one] at b
  rw [← norm_ofRealVec (𝕜 := ℂ) (U n (X n))]
  exact (norm_le_norm_sub_add ..).trans ((add_le_add (hn _) b).trans (by norm_num))

lemma mint_test (hf : Valid m f) (hi : axis i k)
    {U} (hU : Represents U (mint f i)) (j) :
    Tendsto (fun n => ∫ x, partialDeriv j chi x * U n x 1) ultra
      (𝓝 (∫ x, partialDeriv j chi x * peel (x - Cabin.skew k))) := by
  refine converge (fun n => pkt_cont _)
    (smooth_peel.continuous.comp (continuous_id.sub continuous_const)) (fun _ hδ => ?_) j
  filter_upwards [profile hf hi hU hδ] with n hn x
  have h := (PiLp.norm_apply_le _ 1).trans (hn x)
  simpa [peel_eq, ← Complex.ofReal_sub] using h

/-- Raw reading (`sound`) on the translation response of the starting profile:
use read calibration to recover the χ test, `ibp` to move onto the starting packet,
and `mint_test` for the ordinary limit. -/
lemma mic_st (hf : Valid m f) (hg : Valid m g) (hi : axis i k)
    (h : Wick (printField (mint f i))) (j)
    (x : Dot Roll.X)
    (hb : ‖cget x.val i‖ ≤ 1)
    (he : printField (cget x.val i) = -dirDerivWithin univ
      (asymptoticUnitVec j) (printField (mint f i))) :
    ST (dget (sound (disc g) x) i).1 (∫ t, partialDeriv j chi t * peel (t - Cabin.skew k)) := by
  obtain ⟨y, hy⟩ := exists_represents (dget (sound (disc g) x) i).1
  apply st_represents hy
  obtain ⟨U, hU⟩ := exists_represents (mint f i)
  obtain ⟨W, hW⟩ := exists_represents (cget x.val i)
  obtain ⟨z, a, b⟩ := ibp h hU hW he
  have l := (st_represents b (mint_test hf hi hU j)).limit a
  have near := Portrait.read hg x i hW hy (bc_small hW hb)
  refine l.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  filter_upwards [near _ (half_pos hε)] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm_sub]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  simpa [readChi, viewVF, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_sub] using hn

end

/-! ## Receiver -/

def translation : AsymptoticVector3 →ₗ[𝓡] Flame where
  toFun v _ := (v, 0)
  map_add' _ _ := funext fun _ => Prod.ext rfl (zero_add _).symm
  map_smul' _ _ := funext fun _ => Prod.ext rfl (smul_zero _).symm

lemma gas (v) : Gas (translation v) :=
  ⟨⟨RegularOn.const _, _, fun _ _ => JetBound.const v⟩, JReg.zero⟩

lemma unit_price (j) : Price gauge (translation (asymptoticUnitVec j)) 1 := fun _ _ =>
  max_le (asymptoticUnitVec_pitch j) (by change gauge * ‖(0 : AsymptoticVector3)‖ ≤ 1; simp)

lemma translate {X} (h : Lit X) (v) :
    stem (-burn (translation v) X) = -dirDerivWithin univ v (stem X) := by
  suffices lie (fun _ => v) (stem X) = dirDerivWithin univ v (stem X) from congrArg Neg.neg this
  funext x
  rw [lie, Material.curl_cross (h.stem.atPt x)
    (.const _), h.stem.closed, cdiv_const, dirDerivWithin_const]
  simp

open TwoRegionControl in
lemma dwell : tDwell ∈ flight := times_flight dwell_mem_times

/-- Translation reading row at dwell. -/
def listen (r : Receiver) (h : Ready r) : AsymptoticVector3 →ₗ[𝓡] 𝓡 where
  toFun v := (play (r.reader TwoRegionControl.tDwell)
    (r.wave TwoRegionControl.tDwell) (translation v)).1
  map_add' u v := by
    rw [map_add, (h.lens dwell).play_add (h.lit dwell) (gas _) (gas _), Prod.fst_add]
  map_smul' a v := by
    rw [map_smul, (h.lens dwell).play_smul (h.lit dwell) (gas _), Prod.smul_fst]
    rfl

omit [Params] in
lemma st_fixed (r : ℝ) : ST (fixed r) r := st_represents (represents_fixed r) tendsto_const_nhds

open ClampProbe

section
wvariable Portrait Width.Poly Width.Sized FarApart Award
variable {m : Mode} {f g : Film} {i : Lane} {k : Fin 3}

/-- Include trimming and percent normalization. -/
lemma head_st (hf : Valid m f) (hg : Valid m g) (hi : axis i k)
    {X} (hx : Lit X) (ex : stem X = printField (mint f i)) (j) :
    ST (play (head (disc g) i) X (translation (asymptoticUnitVec j))).1 (grid k j) := by
  let Z := -burn (translation (asymptoticUnitVec j)) X
  have hz : Lit Z := ((Torch.burn (gas _)).lit hx).neg
  let x := copy (issue _ Z)
  have xe : cget x.val i = wrap _ (stem Z) := congrArg Prod.fst (copy_get _ i)
  have he : stem Z = -dirDerivWithin univ (asymptoticUnitVec j) (printField (mint f i)) := by
    rw [← ex]; exact translate hx _
  have hw : Wick (printField (mint f i)) := ex ▸ hx.stem
  have hs := mic_st hf hg hi hw j x (by
    rw [xe, hz.stem.norm_wrap_le, he]
    exact fun u hu => (norm_neg _).le.trans
      ((mint_bound hf hi).diff hw.air (asymptoticUnitVec_pitch j) u hu))
    (by rw [xe, hz.stem.print_wrap, he])
  have ht : ST (trim (disc g) i).val 1 := (show ST 1 1 by simpa using st_fixed 1).near
    ((trim_close hg i).trans_lt (by trop []))
  erw [play, head, disc_lane, grid, Matrix.of_apply]
  have hp : ST percent (1 / 100) := by
    simpa [percent, fixed_inv, show fixed (100 : ℝ) = 100 from fixed_natCast 100]
      using st_fixed (1 / 100)
  have h := ht.mul hs
  rw [one_mul] at h
  exact hp.mul h

wvariable Gimbal Adapter Legacy

/-- Pass from the starting-wave/raw-head pairing to the dwell response:
both arguments (reader and wave) were close. -/
lemma listen_st (hf : Valid m f) (hg : Valid m g) (hi : axis i k)
    (h : Ready (receive (rx f) (pickup g) i)) (hw : Welcoming (pickup g)) (j) :
    ST (listen _ h (asymptoticUnitVec j)) (grid k j) := by
  have a := play_change gauge_pos (h.lens dwell) (h.fee dwell)
    (receive_close hw _ _ h dwell) (h.lit dwell) h.wick (h.close dwell) h.charge
    (gas _) (unit_price j)
  exact (head_st hf hg hi h.wick rfl j).near
    (((norm_fst_le_dm ..).trans a).trans_lt (by trop []))

wvariable SignedPlay Running SignedShots GimbalLaw

lemma rx_rank (a) : RxRank cues (twins a true) := by
  intro I hI v
  have k := sample_ok (flat true) a
  let L := LinearMap.pi fun i => listen _ (k.receiver (I i))
  have hs : ∀ i j, ST (L (asymptoticUnitVec j) i) (grid i j) := fun i =>
    listen_st (signed_valid (flat true) a) (signed_valid (flat true) a.next)
      (hI.mono fun _ h => h i) (k.receiver (I i)) (SignedPlay.welcome _ _)
  exact (rank L grid_det hs v).trans (le_mul_of_one_le_left (norm_nonneg _) reserve_one)

end

/-! ## Sender -/

def loop (Z : Plume) (v u : AsymptoticVector3) :=
  ((2 : 𝓡)⁻¹ • (v ⨯₃ u)) ⬝ᵥ Z u

variable {Z Y : Plume}

lemma loop_zero (hz : Wick Z) (v u) (hu : wickRadius 0.25 < ‖u‖) : loop Z v u = 0 := by
  rw [loop, hz.out (not_le.mpr hu), dotProduct_zero]

lemma loop_ok (hz : Wick Z) (v) : Spaceable (loop Z v) :=
  ⟨((NearlyInternalOn.const _).smul ((NearlyInternalOn.const _).cross .id)).dot hz.reg.ni,
    _, loop_zero hz _⟩

/-- Dipole row. -/
def spin (Z) (h : Wick Z) : AsymptoticVector3 →ₗ[𝓡] 𝓡 where
  toFun := dipole Z
  map_add' v w := by
    refine Eq.trans ?_ (spaceIntegral_add (loop_ok h v) (loop_ok h w))
    simp only [dipole, map_add, LinearMap.add_apply, smul_add, add_dotProduct]
  map_smul' a v := by
    refine Eq.trans ?_ (spaceIntegral_smul (loop_ok h v) a)
    simp only [dipole, loop, map_smul, LinearMap.smul_apply, smul_comm (2 : 𝓡)⁻¹ a, smul_dotProduct]

lemma dipole_sub (hz : Wick Z) (hy : Wick Y) (v) :
    dipole (Z - Y) v = dipole Z v - dipole Y v := by
  refine Eq.trans ?_ (spaceIntegral_sub (loop_ok hz v) (loop_ok hy v))
  simp only [dipole, Pi.sub_apply, dotProduct_sub]

lemma dipole_smul (hz : Wick Z) (a : 𝓡) (v) : dipole (a • Z) v = a * dipole Z v := by
  refine Eq.trans ?_ (spaceIntegral_smul (loop_ok hz v) a)
  simp only [dipole, loop, Pi.smul_apply, dotProduct_smul]

lemma dipole_bound (hz : Wick Z) {B} (hb : WickBound Z B) (j) :
    ‖dipole Z (asymptoticUnitVec j)‖ ≤ wickRadius 0.25 ^ 3 * (wickRadius 0.25 * B) := by
  have p : 0 ≤ wickRadius 0.25 := (Real.exp_pos _).le
  refine norm_spaceIntegral_le (loop_ok hz (asymptoticUnitVec j)).1 p (loop_zero hz _) fun x => ?_
  rcases le_or_gt ‖x‖ (wickRadius 0.25) with h | h
  · refine (norm_dotProduct_le ..).trans (mul_le_mul ?_ (hb x h) (norm_nonneg _) p)
    rw [norm_smul, norm_inv, norm_ofNat_col, inv_one, one_mul]
    exact (norm_crossProduct_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (asymptoticUnitVec_pitch _)).trans h)
  rw [loop_zero hz _ _ h, norm_zero]
  exact mul_nonneg p hb.nonneg

omit [Scale] [Params] in
lemma coordinate {m R} (f : Pkt m R) (j) :
    Analysis.VectorCalculus.dipole f j =
      ∫ x, dot ((2 : ℝ)⁻¹ • cross (unitVec j) x) (f x) := by
  have hc : HasCompactSupport (f : R3 → R3) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) f.support_subset
  rw [← dot_unitVec_left, dot_dipole f.contDiff.continuous hc, ← integral_const_mul]
  apply integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ofRealVec_real, dot_smul_left, dot_comm]

lemma dipole_represents {u : Parcel .send} {U} (h : Represents U u) (j) :
    Represents (fun i => Analysis.VectorCalculus.dipole (U i) j)
      (dipole (printField u) (asymptoticUnitVec j)) := by
  simp_rw [coordinate]
  refine spaceIntegral_represents_v (fun _ _ hx =>
    (((vrep_unitVec j).cross hx).smul ((Represents.natCast 2).inv (by norm_num))).dot
      (printField_represents h hx)) (dock_radius_poly .send) ?_ ?_
  · exact .of_forall fun i x hx => by rw [(U i).vanishes hx]; simp
  refine .of_forall fun i => ?_
  have c := (U i).contDiff.continuous
  simp_rw [← dotCLM_apply (𝕜 := ℝ), ← crossCLM_apply (𝕜 := ℝ)]
  fun_prop

open TwoRegionControl (tDwell)

wvariable Running PaletteLaw SignedShots Gimbal Portrait
variable (a : Shot space) {J : Fin 3 → Ultra ca.ColIx}

/-- Calibrated dipole on the outgoing starting packet, for each sign. -/
lemma start_st (hJ : cues.tx3 J) (b : Bool) (i j) :
    ST (dipole (stem ((twins a b).tx (J i)).start) (asymptoticUnitVec j))
      (((if b then 1 else -1 : ℝ) • unitVec i : R3) j) := by
  let f := signedFrame (flat b) a
  let w := seat (J i)
  let w₀ n : Idx .sign n := (toColumn n).symm (reprSeq (J i) n)
  have e : Ultra.mk w₀ = w := Ultra.represents_iff.mp (represents_seat (represents_reprSeq _))
  obtain ⟨U, hU⟩ := exists_represents (cget f.exit.r.val w)
  refine st_represents (dipole_represents hU j) (Metric.tendsto_nhds.mpr fun ε he => ?_)
  have hp : cget f.pigment.val w = if b then 1 else -1 :=
    (PaletteLaw.painted _).pigment _ _ (flat_post b w)
  have q := Portrait.sign (signed_valid (flat b) a) (signed_vis _ _) w₀
    (p := U) (by rw [e]; exact hU) (if b then 1 else -1) (by
      change Represents _ (cget f.pigment.val _)
      rw [e, hp]
      split
      · exact Represents.one
      · exact Represents.one.neg) _ (half_pos he)
  filter_upwards [q, hJ] with n h hi
  rw [show (w₀ n).1 = i from hi i] at h
  rw [dist_eq_norm_sub]
  exact ((PiLp.norm_apply_le _ j).trans h).trans_lt (half_lt_self he)

wvariable SignedPlay Adapter GimbalLaw Legacy

/-- At dwell, the dipole rows from a triple give a matrix with ordinary part `1`.
Indeed, for each sign, dipole motion is small since the wave stays close;
then take the half-difference. -/
lemma tx_rank : TxRank cues (twins a) := by
  intro J hJ v
  have h := both a
  have k b i := (h.ok b).ferry (J i)
  let F b i := stem (((twins a b).tx (J i)).wave tDwell)
  let Z i := stem (wickDiff (twins a) (J i) tDwell)
  have fw b i : Wick (F b i) := ((k b i).lit dwell).stem
  have wz i : Wick (Z i) := ((fw true i).sub (fw false i)).smul _
  let L := LinearMap.pi fun i => spin _ (wz i)
  refine (rank L (R := 1) (by simp) (fun i j => ?_) v).trans
    (le_mul_of_one_le_left (norm_nonneg _) reserve_one)
  have p b : ST (dipole (F b i) (asymptoticUnitVec j))
      (((if b then 1 else -1 : ℝ) • unitVec i : R3) j) := by
    refine (start_st a hJ b i j).near ?_
    rw [← dipole_sub (fw b i) (k b i).wick.stem]
    exact (dipole_bound ((fw b i).sub (k b i).wick.stem)
      ((k b i).close dwell).stem j).trans_lt (by trop [])
  change ST (dipole ((2 : 𝓡)⁻¹ • (F true i - F false i)) (asymptoticUnitVec j)) _
  rw [dipole_smul ((fw _ i).sub (fw _ i)), dipole_sub (fw _ i) (fw _ i)]
  have s : ST (2 : 𝓡)⁻¹ 2⁻¹ := st_represents
    ((Represents.natCast 2).inv (by norm_num)) tendsto_const_nhds
  simpa [Matrix.one_apply, eq_comm, ← two_mul] using s.mul ((p true).sub (p false))

end StableCascade.Deletion.Magnet

namespace StableCascade.Deletion
open Analysis.AsymptoticField RegularStages CascadeTransport CapsuleExposure PacketTravel
open ChronologicalExpansion ClampProbe SensingAperture

theorem print_colour [Adapter] :
    WStep (Macrame Running PaletteLaw SignedShots Exhibitor SignedPlay
      GimbalLaw TorqueLaw Award Legacy Layout.Sound Portrait
      MemoryGeometry.Roster.Sound Census Secure DirectOk) (: Colour) := by
  apply Filter.Eventually.of_forall
  intros
  constructor
  intro a l h
  exact ⟨_, (both a).anchor caps h.valid (tracking a _ h)
    (Magnet.rx_rank a) (Magnet.tx_rank a) (Macrame.impression a h)⟩

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
