module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Elementary properties of a Lévy decomposition
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Function Filter _root_.MeasureTheory
open scoped ComplexConjugate ContDiff Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

namespace LieWave

open LieTheory.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (W : LieWave G) {f g : TimeGroup G → E}

lemma PureJump.diff_eq_zero {W : LieWave G} (h : W.PureJump) (f : TimeGroup G → E) :
    W.diff f = 0 :=
  Finset.sum_eq_zero fun i _ => (leftJet 2 _ _).map_coord_zero 0 (h i)

lemma diff_eq (f : TimeGroup G → E) :
    W.diff f = ∑ i, iteratedFDeriv ℝ 2 (fun X => f (1, LieAlg.exp X)) 0
      (fun _ => W.X i) := by
  simp only [diff, leftJet, one_mul]

variable [IsMatrixLie G]

omit [MeasurableSpace G] in
private lemma slice {f : TimeGroup G → E} (hf : Smooth f) :
    ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun X => f (1, LieAlg.exp X)) := by
  have h : Smooth (fun g => f (1, g)) :=
    hf.comp_hom (ContinuousMonoidHom.inr ..)
  simpa only [one_mul] using (h 1).of_le (show (↑(2 : ℕ)) ≤ (∞ : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)

lemma diff_add (hf : Smooth f) (hg : Smooth g) :
    W.diff (f + g) = W.diff f + W.diff g := by
  rw [diff_eq, diff_eq, diff_eq, ← Finset.sum_add_distrib]
  have e := iteratedFDeriv_add_apply ((slice hf).contDiffAt (x := 0)) (slice hg).contDiffAt
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun e _

lemma diff_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hf : Smooth f)
    (T : E →L[ℝ] F) :
    W.diff (fun z => T (f z)) = T (W.diff f) := by
  rw [diff_eq, diff_eq, map_sum]
  have e := T.iteratedFDeriv_comp_left ((slice hf).contDiffAt (x := 0)) le_rfl
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun e _

lemma diff_eq_iteratedDeriv (hf : Smooth f) :
    W.diff f = ∑ i, iteratedDeriv 2 (fun t : ℝ => f (1, LieAlg.exp (t • W.X i))) 0 := by
  rw [diff_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  let V : ℝ →L[ℝ] LieAlg G := .toSpanSingleton ℝ (W.X i)
  have e := V.iteratedFDeriv_comp_right (slice hf) 0 le_rfl
  change _ = iteratedDeriv 2 ((fun X => f (1, LieAlg.exp X)) ∘ V) 0
  rw [iteratedDeriv, e, map_zero]
  simp [V]

lemma diff_inv (hf : Smooth f) : W.diff (fun z => f z⁻¹) = W.diff f := by
  rw [W.diff_eq_iteratedDeriv hf, W.diff_eq_iteratedDeriv hf.comp_inv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [neg_smul, LieAlg.exp_neg, neg_zero, Prod.inv_mk, inv_one, neg_one_sq,
    one_smul] using iteratedDeriv_comp_neg 2 (fun t : ℝ => f (1, LieAlg.exp (t • W.X i))) 0

lemma diff_zero_of_eventuallyEq (hf : f =ᶠ[𝓝 1] 0) : W.diff f = 0 := by
  have h : (fun X => f (1, LieAlg.exp X)) =ᶠ[𝓝 0] 0 := hf.comp_tendsto (by
    change Tendsto (fun X => (1, LieAlg.exp X)) _ _
    exact tendsto_const_nhds.prodMk_nhds (by
      simpa only [LieAlg.exp_zero] using LieAlg.continuous_exp.tendsto (0 : LieAlg G)))
  rw [diff_eq, (EventuallyEq.iteratedFDeriv ℝ h 2).eq_of_nhds, iteratedFDeriv_zero]
  simp

end LieWave

namespace IsWaveForm

variable {W : LieWave G}

lemma Lreal_add (h : IsWaveForm W) {f g : TimeGroup G → ℝ} (hf : IsGroupTest f)
    (hg : IsGroupTest g) :
    W.Lreal (f + g) = W.Lreal f + W.Lreal g := by
  unfold LieWave.Lreal
  simp_rw [Pi.add_apply, Complex.ofReal_add]
  exact congrArg Complex.re (h.add hf.ofReal hg.ofReal)

lemma Lreal_smul (h : IsWaveForm W) (c : ℝ) {f : TimeGroup G → ℝ} (hf : IsGroupTest f) :
    W.Lreal (c • f) = c * W.Lreal f := by
  unfold LieWave.Lreal
  simp_rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  change (W.L ((c : ℂ) • fun z => (f z : ℂ))).re = _
  rw [h.smul _ hf.ofReal]
  simp

lemma ofReal_Lreal (h : IsWaveForm W) {f : TimeGroup G → ℝ} (hf : IsGroupTest f) :
    (W.Lreal f : ℂ) = W.L (fun z => f z) :=
  Complex.conj_eq_iff_re.mp (by simpa using (h.real hf.ofReal).symm)

lemma Lreal_inv (h : IsWaveForm W) {f : TimeGroup G → ℝ} (hf : IsGroupTest f) :
    W.Lreal (fun z => f z⁻¹) = W.Lreal f :=
  congrArg Complex.re (h.inv hf.ofReal)

variable [IsMatrixLie G]

lemma decomp_real (h : IsWaveForm W) {f : TimeGroup G → ℝ} (hf : IsGroupTest f)
    (hs : ∀ z, f z⁻¹ = f z) (hf₁ : f 1 = 0) :
    Integrable f W.Ω ∧ W.Lreal f = (∫ z, f z ∂W.Ω) + W.diff f := by
  obtain ⟨hi, he⟩ := h.decomp hf.ofReal (by simp [hs]) (by simp [hf₁])
  have hd : W.diff (fun z => (f z : ℂ)) = ↑(W.diff f) := W.diff_clm hf.smooth Complex.ofRealCLM
  rw [← h.ofReal_Lreal hf, hd, integral_complex_ofReal, ← Complex.ofReal_add] at he
  exact ⟨hi.re, Complex.ofReal_injective he⟩

variable [BorelSpace G]

/-- If the integral exists, the Lévy formula applies also without symmetry. -/
lemma decomp_of_integrable (h : IsWaveForm W) {f} (hf : IsGroupTest f) (hf₁ : f 1 = 0)
    (hi : Integrable f W.Ω) : W.L f = (∫ z, f z ∂W.Ω) + W.diff f := by
  have : W.Ω.IsInvInvariant := ⟨h.map_inv_eq⟩
  obtain ⟨-, e⟩ := h.decomp (hf.add hf.comp_inv) (by simp [add_comm]) (by simp [hf₁])
  rw [h.add hf hf.comp_inv, h.inv hf, W.diff_add hf.smooth hf.smooth.comp_inv,
    W.diff_inv hf.smooth, integral_add' hi hi.comp_inv, integral_inv_eq_self] at e
  linear_combination e / 2

lemma off (h : IsWaveForm W) {f} (hf : IsGroupTest f) (hne : 1 ∉ tsupport f) :
    W.L f = ∫ z, f z ∂W.Ω := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hne
  have hi := h.finiteOffOne.integrable hf.continuous hf.hasCompactSupport hne
  rw [h.decomp_of_integrable hf he.eq_of_nhds hi, W.diff_zero_of_eventuallyEq he, add_zero]

lemma off_real (h : IsWaveForm W) {f} (hf : IsGroupTest f) (hne : 1 ∉ tsupport f) :
    W.Lreal f = ∫ z, f z ∂W.Ω := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hne
  apply Complex.ofReal_injective
  rw [h.ofReal_Lreal hf, ← integral_complex_ofReal]
  refine h.off hf.ofReal (notMem_tsupport_iff_eventuallyEq.mpr ?_)
  filter_upwards [he] with z hz
  simp [hz]

end IsWaveForm

namespace LieWave

lemma A_nonneg (W : LieWave G) (l) : 0 ≤ W.A l :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pureJump_iff (W : LieWave G) : W.PureJump ↔ W.A = 0 := by
  constructor
  · intro h; ext l; simp [A, show ∀ i, W.X i = 0 from h]
  · intro h i
    by_contra hi
    let l := innerSL ℝ (W.X i)
    have : 0 < W.A l := Finset.sum_pos'
      (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_pos (real_inner_self_pos.mpr hi)⟩
    simp [h] at this

lemma pureJump_discrete [IsMatrixLie G] [DiscreteTopology G] (W : LieWave G) : W.PureJump :=
  fun _ => LieAlg.eq_of_exp_smul fun _ =>
    (isPreconnected_range LieAlg.continuous_exp).subsingleton ⟨_, rfl⟩ ⟨_, rfl⟩

end LieWave

end OAI.NumberTheory.Langlands.ArithmeticIntersections
