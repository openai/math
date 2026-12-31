module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import Mathlib.MeasureTheory.Function.L2Space -- internal
import Mathlib.Analysis.InnerProductSpace.l2Space

-- internal

/-!
# Plancherel and L² representatives

At level zero the torus Sobolev scale is isometric to L² on the cube.
We build the Hilbert basis of waves (completeness by L¹ uniqueness
from `Support`). Get Parseval, Plancherel and the product formula,
and both directions:

* `has_fc` / `norm_fc` (no periodicity needed);
* `fc_reprD` / `norm_reprD`: the chosen physical-space representative.
  `reprD_fc` also respects continuous periodic representatives.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

variable {d : ℕ} {f g : X d → ℂ} {u : D d} {a : ℝ}

-- begin internal

private def charL (k : Z d) : Lp ℂ 2 (μ d) :=
  (memLp_μ (continuous_wave_right (lat k)) 2).toLp _

private theorem charL_ae (k : Z d) : charL k =ᵐ[μ d] wave (lat k) :=
  MemLp.coeFn_toLp _

private theorem inner_charL (k : Z d) (f : Lp ℂ 2 (μ d)) :
    inner ℂ (charL k) f = fc f k := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [charL_ae k] with x he
  rw [he, RCLike.inner_apply, conj_wave, mul_comm]

private theorem orth_charL : Orthonormal ℂ (charL (d := d)) := by
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [inner_charL, fc_congr (charL_ae j), fc_wave, Pi.single_apply]

private def basisL (d : ℕ) : HilbertBasis (Z d) ℂ (Lp ℂ 2 (μ d)) :=
  HilbertBasis.mkOfOrthogonalEqBot orth_charL (by
    refine bot_unique fun f hf => ?_
    have he : fc f = fc (fun _ => 0) := by
      rw [fc_zero]
      funext k
      rw [← inner_charL]
      exact hf _ (Submodule.subset_span (Set.mem_range_self k))
    apply Lp.ext
    refine .trans ?_ (Lp.coeFn_zero _ _ _).symm
    exact (fc_eq_iff ((Lp.memLp f).integrable (by norm_num)) (integrable_const 0)).mp he)

private theorem inner_basisL (k : Z d) (f : Lp ℂ 2 (μ d)) :
    inner ℂ (basisL d k) f = fc f k := by
  rw [basisL, HilbertBasis.coe_mkOfOrthogonalEqBot, inner_charL]

-- end internal

theorem parseval_fc (hf : MemLp f 2 (μ d)) (hg : MemLp g 2 (μ d)) :
    HasSum (fun k => conj (fc f k) * fc g k) (∫ x, conj (f x) * g x ∂μ d) := /-impl-/ by
  have hp := (basisL d).hasSum_inner_mul_inner (hf.toLp _) (hg.toLp _)
  convert! hp using 1
  · funext k
    rw [← inner_conj_symm _ (basisL d k), inner_basisL, inner_basisL,
      fc_congr hf.coeFn_toLp, fc_congr hg.coeFn_toLp]
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
    rw [RCLike.inner_apply, h₁, h₂, mul_comm]

theorem plancherel (hf : MemLp f 2 (μ d)) :
    HasSum (fun k => ‖fc f k‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ d) := /-impl-/ by
  apply Complex.hasSum_ofReal.mp
  rw [← integral_complex_ofReal]
  simpa only [Complex.conj_mul', Complex.ofReal_pow] using parseval_fc hf hf

-- begin internal

private theorem has_zero_iff' : (tor d).Has 0 u ↔ Summable (fun k => ‖u k‖ ^ 2) := by
  rw [HScale.has_iff]
  change True ∧ Summable (fun k => (wt k ^ (0 : ℝ) * ‖u k‖) ^ 2) ↔ _
  simp only [Real.rpow_zero, one_mul, true_and]

-- end internal

theorem has_fc (hf : MemLp f 2 (μ d)) : (tor d).Has 0 (fc f) := /-impl-/
  has_zero_iff'.mpr (plancherel hf).summable

theorem norm_fc (hf : MemLp f 2 (μ d)) :
    (tor d).norm 0 (fc f) = √(∫ x, ‖f x‖ ^ 2 ∂μ d) := /-impl-/ by
  rw [HScale.norm, ← (plancherel hf).tsum_eq]
  simp only [Real.rpow_zero, one_mul]
  rfl

theorem bd_fc_iff (hf : MemLp f 2 (μ d)) :
    (tor d).Bd 0 (fc f) a ↔ √(∫ x, ‖f x‖ ^ 2 ∂μ d) ≤ a := /-impl-/ by
  rw [HScale.bd_iff, norm_fc hf, and_iff_right (has_fc hf)]

theorem bd_fc (hf : MemLp f 2 (μ d)) :
    (tor d).Bd 0 (fc f) (√(∫ x, ‖f x‖ ^ 2 ∂μ d)) := /-impl-/
  (bd_fc_iff hf).mpr le_rfl

theorem has_fcr {f : X d → ℝ} (hf : MemLp f 2 (μ d)) : (tor d).Has 0 (fcr f) := /-impl-/
  has_fc hf.ofReal

theorem norm_fcr {f : X d → ℝ} (hf : MemLp f 2 (μ d)) :
    (tor d).norm 0 (fcr f) = √(∫ x, f x ^ 2 ∂μ d) := /-impl-/ by
  refine (norm_fc (f := fun x => (f x : ℂ)) hf.ofReal).trans ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem pair_fc_fc (hf : MemLp f 2 (μ d)) (hg : MemLp g 2 (μ d)) :
    pair (fc f) (fc g) = ∫ x, f x * g x ∂μ d := /-impl-/ by
  have hcg : MemLp (fun x => conj (g x)) 2 (μ d) :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg
  have hp := (parseval_fc hcg hf).tsum_eq
  rw [fc_conj] at hp
  simpa only [conjD, pair, starRingEnd_self_apply, mul_comm] using hp

theorem fc_mul (hf : MemLp f 2 (μ d)) (hg : MemLp g 2 (μ d)) :
    fc (fun x => f x * g x) = mulD (fc f) (fc g) := /-impl-/ by
  refine fc_mul_of_pair fun ξ => pair_fc_fc (hf.mono
    ((continuous_wave_right _).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_) hg
  simp

-- begin internal

private lemma reprD_basic (u : D d) : Per (reprD u) ∧ MemLp (reprD u) 2 (μ d) := by
  unfold reprD
  split
  · rename_i h
    exact ⟨h.choose_spec.1, memLp_μ h.choose_spec.2.1 _⟩
  split
  · rename_i h
    exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
  exact ⟨fun _ _ => rfl, MemLp.zero⟩

-- end internal

theorem per_reprD (u : D d) : Per (reprD u) := /-impl-/
  (reprD_basic u).1

theorem memLp_reprD (u : D d) : MemLp (reprD u) 2 (μ d) := /-impl-/
  (reprD_basic u).2

theorem integrable_reprD (u : D d) : Integrable (reprD u) (μ d) := /-impl-/
  (memLp_reprD u).integrable (by norm_num)

theorem fc_reprD (hu : (tor d).Has 0 u) : fc (reprD u) = u := /-impl-/ by
  have um : Memℓp u 2 := by
    rw [memℓp_gen_iff (by norm_num), ENNReal.toReal_ofNat]
    simpa only [Real.rpow_ofNat] using has_zero_iff'.mp hu
  obtain ⟨f, hf⟩ := (basisL d).repr.surjective ⟨u, um⟩
  have hf' : fc f = u := by
    funext k
    rw [← inner_basisL, ← HilbertBasis.repr_apply_apply, hf]
  obtain ⟨g, pg, hg⟩ := exists_per f
  have he : g =ᵐ[μ d] f := (ae_cube d).mono fun _ hx => hg hx
  have ex : ∃ g, Per g ∧ MemLp g 2 (μ d) ∧ fc g = u :=
    ⟨g, pg, (Lp.memLp f).ae_eq he.symm, (fc_congr he).trans hf'⟩
  rw [reprD, dite_eq_left ex]
  split
  · rename_i h
    exact h.choose_spec.2.2
  exact ex.choose_spec.2.2

theorem norm_reprD (hu : (tor d).Has 0 u) :
    √(∫ x, ‖reprD u x‖ ^ 2 ∂μ d) = (tor d).norm 0 u := /-impl-/ by
  rw [← norm_fc (memLp_reprD u), fc_reprD hu]

theorem has_fc_iff (hf : Integrable f (μ d)) :
    (tor d).Has 0 (fc f) ↔ MemLp f 2 (μ d) := /-impl-/ by
  refine ⟨fun h => (memLp_reprD (fc f)).ae_eq ?_, has_fc⟩
  exact (fc_eq_iff (integrable_reprD _) hf).mp (fc_reprD h)

theorem reprD_fc_ae (hf : MemLp f 2 (μ d)) : reprD (fc f) =ᵐ[μ d] f := /-impl-/
  (fc_eq_iff (integrable_reprD _) (hf.integrable (by norm_num))).mp (fc_reprD (has_fc hf))

theorem reprD_fc (pf : Per f) (hf : Continuous f) : reprD (fc f) = f := /-impl-/ by
  have ex : ∃ g, Per g ∧ Continuous g ∧ fc g = fc f := ⟨f, pf, hf, rfl⟩
  rw [reprD, dite_eq_left ex]
  obtain ⟨p, c, h⟩ := ex.choose_spec
  exact eq_of_fc_eq p c pf hf h

theorem reprD_eq_syn (hu : Summable u) : reprD u = syn u := /-impl-/ by
  simpa only [fc_syn hu] using reprD_fc (per_syn u) (continuous_syn hu)

theorem CBdD.has_zero {k : ℕ} (hu : CBdD k u a) : (tor d).Has 0 u := /-impl-/ by
  obtain ⟨f, pf, hf, rfl⟩ := hu
  exact has_fc (memLp_μ hf.reg.continuous 2)

theorem CBdD.repr {k : ℕ} (hu : CBdD k u a) : CBd k (reprD u) a := /-impl-/ by
  obtain ⟨f, pf, hf, rfl⟩ := hu
  rwa [reprD_fc pf hf.reg.continuous]

theorem syn_conv_Lp (hf : MemLp f 2 (μ d)) (pg : Per g) (hg : MemLp g 2 (μ d)) (x : X d) :
    syn (fc f * fc g) x = ∫ y, f y * g (x-y) ∂μ d := /-impl-/ by
  have h : MemLp (fun y => g (x-y)) 2 (μ d) := by
    simpa only [Function.comp_def, sub_eq_add_neg, add_comm x] using
      (pg.memLp_add hg x).comp_measurePreserving (measurePreserving_neg_μ d)
  rw [syn_mul_fc _ pg, pair_fc_fc hf h]

theorem bd_fc_mul (hf : MemLp f 2 (μ d)) (hg : AEStronglyMeasurable g (μ d))
    (hb : ∀ᵐ x ∂μ d, ‖g x‖ ≤ a) :
    (tor d).Bd 0 (fc (fun x => g x * f x)) (a * (tor d).norm 0 (fc f)) := /-impl-/ by
  obtain ⟨_, ha⟩ := hb.exists
  have ha := le_trans (norm_nonneg _) ha
  have h : ∀ᵐ x ∂μ d, ‖g x * f x‖ ≤ a * ‖f x‖ := by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    gcongr
  have hm : MemLp (fun x => g x * f x) 2 (μ d) := hf.of_le_mul (hg.mul hf.aestronglyMeasurable) h
  rw [bd_fc_iff hm, norm_fc hf]
  exact norm2_le_mul_ae ha hf h

theorem bd_fc_indicator (hf : MemLp f 2 (μ d)) {s : Set (X d)} (hs : MeasurableSet s) :
    (tor d).Bd 0 (fc (s.indicator f)) ((tor d).norm 0 (fc f)) := /-impl-/ by
  rw [bd_fc_iff (hf.indicator hs), norm_fc hf]
  exact norm2_mono hf (norm_indicator_le_norm_self _)

variable {E : Type*} [NormedAddCommGroup E]

/-- L² on the torus controls L² on any bounded set: periodize the square
of the restriction; bound by the number of translates times the square. -/
theorem restrict_Lp {s : Set (X d)} (hs : Bornology.IsBounded s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X d → E}, Per f → MemLp f 2 (μ d) →
      MemLp f 2 (volume.restrict s) ∧
      √(∫ x in s, ‖f x‖ ^ 2) ≤ C * √(∫ x, ‖f x‖ ^ 2 ∂μ d) := /-impl-/ by
  obtain ⟨F, hF⟩ := roll_local_finset (E := ℝ) hs.closure (isBounded_cube d)
  have cp := cvol_pos d
  refine ⟨√((cvol d)⁻¹ * (F.card+1)), by positivity, fun {f} pf hf =>
    ⟨pf.memLp_restrict hf hs, ?_⟩⟩
  let g x := ‖f x‖ ^ 2
  have hn : ∀ x, 0 ≤ g x := fun _ => sq_nonneg _
  have ht : IntegrableOn g (closure s) :=
    (pf.memLp_restrict hf hs.closure).norm.integrable_sq
  have hi := (integrable_indicator_iff isClosed_closure.measurableSet).mpr ht
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  refine (setIntegral_mono_set ht (.of_forall hn) (Eventually.of_forall subset_closure)).trans ?_
  rw [mul_assoc, le_inv_mul_iff₀ cp, ← integral_indicator isClosed_closure.measurableSet,
    ← smul_eq_mul, ← integral_roll hi, ← integral_const_mul]
  apply integral_mono_ae (integrable_roll hi) (hf.norm.integrable_sq.const_mul _)
  filter_upwards [ae_cube d] with x hx
  change roll _ x ≤ (_ + 1) * g x
  rw [hF (Set.support_indicator_subset ..) x hx]
  rw [add_mul, one_mul, ← nsmul_eq_mul]
  refine le_add_of_le_of_nonneg (F.sum_le_card_nsmul _ _ fun k _ => ?_) (hn x)
  rw [Set.indicator]
  split
  · simp [g, pf x k]
  · exact hn x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
