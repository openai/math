module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Conormal
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereDivergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereAreaStereo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sobolev on shells

Pointwise control in terms of local L² norms up to three conormal derivatives.
We work on a fixed time slice and a (possibly thin) annulus. The angular estimate
uses stereographic coordinates and two iterations of the one-dimensional trace
inequality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Sobolev

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section

/-! ## One-dimensional trace -/

variable {a b p q L : ℝ} {f : ℝ → E} {H : ℝ → ℝ}

public theorem norm_increment [CompleteSpace E]
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hi : IntegrableOn H (Icc a b))
    (cd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t)
    (h : ∀ t ∈ Icc a b, ‖deriv f t‖ ≤ H t) :
    ‖f q - f p‖ ≤ ∫ t in Icc a b, H t := by
  have c : ContinuousOn (deriv f) (Icc a b) := fun t ht =>
    (((cd t ht).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
  have sub := uIcc_subset_Icc hp hq
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => ((cd t (sub ht)).differentiableAt one_ne_zero).hasDerivAt)
    (c.mono sub).intervalIntegrable]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have ig := c.norm.integrableOn_Icc (μ := volume)
  exact (setIntegral_mono_set ig (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun _ h' => sub (uIoc_subset_uIcc h'))).trans
    (setIntegral_mono_on ig hi measurableSet_Icc h)

public theorem square_increment (hL : 0 ≤ L)
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hi : IntegrableOn H (Icc a b))
    (cd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t)
    (h : ∀ t ∈ Icc a b, ‖f t‖ ^ 2 ≤ H t ∧ (L * ‖deriv f t‖) ^ 2 ≤ H t) :
    L * ‖f q‖ ^ 2 ≤ L * ‖f p‖ ^ 2 + 2 * ∫ t in Icc a b, H t := by
  obtain ⟨d, hd, he⟩ := exists_dual_vector'' ℝ (f q)
  change d (f q) = ‖f q‖ at he
  have bound (x : E) : |d x| ≤ ‖x‖ :=
    (d.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hd)
  rw [← he, ← integral_const_mul]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left
    ((sq_le_sq).mpr (by simpa using bound (f p))) hL) _)
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans <| norm_increment hp hq (hi.const_mul 2)
    (fun t ht => contDiffAt_const.mul ((d.contDiff.contDiffAt.comp t (cd t ht)).pow 2)) ?_
  intro t ht
  have dj := ((cd t ht).differentiableAt one_ne_zero).hasDerivAt
  have dj2 := ((d.hasFDerivAt.comp_hasDerivAt t dj).fun_pow 2).const_mul L
  rw [dj2.deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hL, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  calc
    _ ≤ L * (2 * ‖f t‖ * ‖deriv f t‖) := by gcongr <;> exact bound _
    _ = 2 * ‖f t‖ * (L * ‖deriv f t‖) := by ring
    _ ≤ ‖f t‖ ^ 2 + (L * ‖deriv f t‖) ^ 2 := two_mul_le_add_sq _ _
    _ ≤ _ := (add_le_add (h t ht).1 (h t ht).2).trans_eq (two_mul _).symm

public theorem square_trace (hab : a < b) (hq : q ∈ Icc a b)
    (hi : IntegrableOn H (Icc a b))
    (cd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t)
    (h : ∀ t ∈ Icc a b, ‖f t‖ ^ 2 ≤ H t ∧ ((b-a) * ‖deriv f t‖) ^ 2 ≤ H t) :
    (b-a) * ‖f q‖ ^ 2 ≤ 3 * ∫ t in Icc a b, H t := by
  have pos := sub_pos.mpr hab
  have hp : 0 < volume (Icc a b) := Real.volume_Icc ▸ ENNReal.ofReal_pos.mpr pos
  obtain ⟨p, hp, le⟩ := exists_le_setAverage hp.ne' isCompact_Icc.measure_lt_top.ne hi
  rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_eq_mul] at le
  have avg := (le_inv_mul_iff₀ pos).mp ((h p hp).1.trans le)
  exact (square_increment pos.le hp hq hi cd h).trans
    ((add_le_add_left avg _).trans_eq (by ring))

end

/-! ## Angular trace -/

section
open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.sph

variable {t r : ℝ} {b : Bool} {f : V 4 → E}

-- Estimate a rotational linear map by its action on the three basis vectors.

private lemma rot_le (L : V 3 →ₗ[ℝ] E) (c : V 3) (hc : rad c ≤ 2)
    {h : ℝ} (hl : ∀ i, ‖L (Pi.single i 1)‖ ^ 2 ≤ h) :
    ‖L c‖ ≤ 6 * √h := by
  rw [← (Pi.basisFun ℝ (Fin 3)).sum_repr c, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have eq : ∑ _i : Fin 3, 2 * √h = 6 * √h := by simp; ring
  refine (Finset.sum_le_sum ?_).trans_eq eq
  intro i _
  rw [map_smul, norm_smul, Pi.basisFun_repr, Pi.basisFun_apply]
  exact mul_le_mul ((norm_le_pi_norm c i).trans ((norm_le_rad c).trans hc))
    (Real.le_sqrt_of_sq_le (hl i)) (norm_nonneg _) zero_le_two

private def paramZ (t r : ℝ) (b : Bool) (y : V 2) : V 4 :=
  tx t (r • param b y)

private lemma param_diff (y v : V 2) (hv : v ⬝ᵥ v = 1) :
    ∃ c : V 3, rad c ≤ 2 ∧ c ⨯₃ param b y = fderiv ℝ (param b) y v := by
  have dn : param b y ⬝ᵥ param b y = 1 := ((stereo b).symm y).2
  have ortho : fderiv ℝ (param b) y v ⬝ᵥ param b y = 0 := by
    rw [dotProduct_comm, ← frame_jac_stereo_symm, ← Matrix.mulVec_mulVec]
    exact dot_frame ((stereo b).symm y) _
  refine ⟨param b y ⨯₃ fderiv ℝ (param b) y v, ?_, ?_⟩
  · apply le_of_sq_le_sq _ zero_le_two
    rw [rad_sq, cross_dot_cross, ortho, mul_zero, sub_zero, dn, dot_fderiv_param, hv,
      one_mul, mul_one]
    refine pow_le_pow_left₀ (factor_pos y).le ?_ 2
    exact (le_mul_of_one_le_right (factor_pos y).le
      (le_add_of_nonneg_right (rad_sq y ▸ sq_nonneg _))).trans_eq (factor_mul y)
  · rw [cross_cross_eq_smul_sub_smul, dn, ortho, zero_smul, one_smul, sub_zero]

private lemma ang_deriv_le {y : ℝ → V 2} {v : V 2} {s h : ℝ}
    (hd : DifferentiableAt ℝ f (paramZ t r b (y s)))
    (dy : HasDerivAt y v s) (hv : v ⬝ᵥ v = 1)
    (hl : ∀ i, ‖Z (.ang i) f (paramZ t r b (y s))‖ ^ 2 ≤ h) :
    ‖deriv (fun s => f (paramZ t r b (y s))) s‖ ≤ 6 * √h := by
  let z := paramZ t r b (y s)
  let j : V 3 →ₗ[ℝ] V 4 :=
    ⟨⟨tx 0, fun x y => by simpa using tx_add 0 0 x y⟩,
      fun a x => by simpa using tx_smul 0 x a⟩
  let L := (fderiv ℝ f z).toLinearMap.comp (j.comp (crossProduct.flip (sp z)))
  obtain ⟨c, hc, hc'⟩ := param_diff (b := b) (y s) v hv
  have hd' := (((contDiff_param b 1).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    s dy).const_smul r
  have hd'' : HasDerivAt (fun s => f (paramZ t r b (y s))) (L c) s := by
    change HasDerivAt _ (fderiv ℝ f z (tx 0 (c ⨯₃ sp (paramZ t r b (y s))))) s
    rw [show sp (paramZ t r b (y s)) = _ from sp_tx .., map_smul, hc']
    exact hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).tx hd')
  exact hd''.deriv ▸ rot_le L c hc hl

private lemma ang_column {y : ℝ → V 2} {v : V 2}
    (cy : ContDiff ℝ 1 y) (dy : ∀ s, HasDerivAt y v s) (hv : v ⬝ᵥ v = 1)
    {q : ℝ} (hq : q ∈ Icc (-1:ℝ) 1)
    (cd : ∀ y, ContDiffAt ℝ 1 f (paramZ t r b y))
    {H : ℝ → ℝ} (hi : IntegrableOn H (Icc (-1:ℝ) 1))
    (hl : ∀ s ∈ Icc (-1:ℝ) 1, ‖f (paramZ t r b (y s))‖ ^ 2 ≤ H s ∧
      ∀ i, ‖Z (.ang i) f (paramZ t r b (y s))‖ ^ 2 ≤ H s) :
    ‖f (paramZ t r b (y q))‖ ^ 2 ≤ 216 * ∫ s in Icc (-1:ℝ) 1, H s := by
  have cz : ContDiff ℝ 1 (fun s => paramZ t r b (y s)) :=
    contDiff_const.tx ((contDiff_const (c := r)).smul ((contDiff_param b 1).comp cy))
  have le := square_trace (by norm_num) hq (hi.const_mul 144)
    (fun s _ => (cd _).comp s cz.contDiffAt)
    (by
      intro s hs
      have hs' := (sq_nonneg _).trans (hl s hs).1
      refine ⟨(hl s hs).1.trans (le_mul_of_one_le_left hs' (by norm_num)), ?_⟩
      have dd := ang_deriv_le ((cd _).differentiableAt one_ne_zero) (dy s) hv (hl s hs).2
      refine (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left dd (by norm_num)) 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hs']
      ring)
  rw [integral_const_mul] at le
  exact le_of_mul_le_mul_left (le.trans_eq (by ring)) (by norm_num)

private def pair (v w : ℝ) : V 2 :=
  v • Pi.single 0 1 + w • Pi.single 1 1

private lemma pair_eq : ⇑MeasurableEquiv.finTwoArrow.symm =
    fun p : ℝ × ℝ => pair p.1 p.2 := by
  rw [MeasurableEquiv.finTwoArrow_symm_apply]
  ext p i
  fin_cases i <;> simp [pair]

/-- A family of fields indexed by conormal words, satisfying the obvious local
derivative identities and bounded through order `n` by a common envelope. -/
public structure Chain (g : Word → V 4 → E) (n : ℕ) (z : V 4) (h : ℝ) : Prop where
  cd (w : Word) : ContDiffAt ℝ 1 (g w) z
  step (a : Axis) (w : Word) : Z a (g w) z = g (a::w) z
  bound (w : Word) (hw : w.length ≤ n) : ‖g w z‖ ^ 2 ≤ h

variable {g : Word → V 4 → E} {n : ℕ}

private def I : Set ℝ := Icc (-1) 1

private lemma ang_box {H : V 2 → ℝ} (hc : Continuous H)
    (chain : ∀ y, Chain g n (paramZ t r b y) (H y))
    {w : Word} (hw : w.length + 2 ≤ n) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    ‖g w (paramZ t r b (pair u v))‖ ^ 2 ≤
      216 ^ 2 * ∫ p in I ×ˢ I, H (pair p.1 p.2) := by
  let F (p : ℝ × ℝ) := H (pair p.1 p.2)
  have cf : Continuous F :=
    hc.comp ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  have fi : Integrable F ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact cf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let F' (s : ℝ) := 216 * ∫ v' in I, F (s,v')
  have vcol (s : ℝ) (w' : Word) (hw' : w'.length + 1 ≤ n) :
      ‖g w' (paramZ t r b (pair s v))‖ ^ 2 ≤ F' s := by
    refine ang_column (y := pair s) (v := Pi.single 1 1)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) ?_ ?_ hv
      (fun y => (chain y).cd w')
      (cf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc ?_
    · intro v'
      simpa only [one_smul] using!
        (((hasDerivAt_id' v').smul_const _).const_add (s • (Pi.single 0 1 : V 2)))
    · rw [dotProduct_single, Pi.single_eq_same, one_mul]
    · intro v' _
      refine ⟨(chain _).bound _ (Nat.le_of_succ_le hw'), fun i => ?_⟩
      rw [(chain _).step]
      exact (chain _).bound _ hw'
  change _ ≤ _ * ∫ p in I ×ˢ I, F p ∂volume.prod volume
  rw [← Measure.prod_restrict, integral_prod _ fi, sq (216:ℝ), mul_assoc, ← integral_const_mul]
  refine ang_column (H := F') (y := fun s => pair s v) (v := Pi.single 0 1)
    ((contDiff_id.smul contDiff_const).add contDiff_const) ?_ ?_ hu
    (fun y => (chain y).cd w) (fi.integral_prod_left.const_mul _) ?_
  · intro s
    simpa only [one_smul] using!
      (((hasDerivAt_id' s).smul_const _).add_const (v • (Pi.single 1 1 : V 2)))
  · rw [dotProduct_single, Pi.single_eq_same, one_mul]
  · intro s _
    refine ⟨vcol _ w (Nat.le_of_succ_le hw), fun i => ?_⟩
    rw [(chain _).step]
    exact vcol s _ hw

private lemma pair_dot_le {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    pair u v ⬝ᵥ pair u v ≤ 2 := by
  have le (s : ℝ) (hs : s ∈ I) : s * s ≤ 1 :=
    by simpa [sq] using (sq_le_sq.mpr (show |s| ≤ |(1:ℝ)| by rw [abs_one]; exact abs_le.mpr hs))
  simp [pair, dotProduct, Fin.sum_univ_two]
  exact (add_le_add (le u hu) (le v hv)).trans_eq (by norm_num)

private lemma stereo_box_le {h : sph 2 → ℝ} (b : Bool) (hc : Continuous h)
    (hp : ∀ q, 0 ≤ h q) :
    (∫ p in I ×ˢ I, h ((stereo b).symm (pair p.1 p.2))) ≤ 4 * ∫ q, h q ∂area 2 := by
  let k (y : V 2) := h ((stereo b).symm y)
  have ck : Continuous (fun p : ℝ × ℝ => k (pair p.1 p.2)) :=
    (hc.comp (continuous_stereo_symm b)).comp
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  let e : ℝ × ℝ ≃ᵐ V 2 := MeasurableEquiv.finTwoArrow.symm
  have mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm _
  let k' (y : V 2) := factor y ^ 2 * k y
  have hi : Integrable (fun p => 4 * k' (e p)) :=
    (mp.integrable_comp_of_integrable ((integrable_stereo b h).mp
      (integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)))).const_mul _
  rw [integral_stereo b]
  change _ ≤ 4 * ∫ y, k' y
  rw [← mp.integral_comp e.measurableEmbedding, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := I ×ˢ I) hi (.of_forall fun p =>
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hp _))))
  refine setIntegral_mono_on (ck.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)) hi.integrableOn
    (measurableSet_Icc.prod measurableSet_Icc) ?_
  intro p hp'
  rw [← show e p = pair p.1 p.2 from congrFun pair_eq p]
  unfold k'
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (hp _)
  have dot : e p ⬝ᵥ e p ≤ 2 :=
    congrFun pair_eq p ▸ pair_dot_le hp'.1 hp'.2
  have le : (1/2:ℝ) ≤ factor (e p) := by
    have nn : 0 ≤ e p ⬝ᵥ e p := rad_sq _ ▸ sq_nonneg _
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [dot])
  exact le_trans (show (1:ℝ) ≤ 4 * (1/2)^2 by norm_num)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) le _) (by norm_num))

private lemma pair_surj (q : sph 2) :
    ∃ b u v, u ∈ I ∧ v ∈ I ∧ q = (stereo b).symm (pair u v) := by
  let b := side q
  let y := stereo b q
  have hd := denom_side q
  have dn := (zero_lt_one.trans_le hd).ne'
  have hy : 1 ≤ factor y := hd.trans_eq (factor_proj b q.2 dn).symm
  have le : rad y ≤ 1 := by
    have mul := mul_le_mul_of_nonneg_right hy
      (add_nonneg zero_le_one (show 0 ≤ y ⬝ᵥ y from rad_sq y ▸ sq_nonneg _))
    rw [one_mul, factor_mul, ← rad_sq] at mul
    exact le_of_sq_le_sq (by linarith only [mul]) zero_le_one
  have mem i : y i ∈ I := abs_le.mp ((norm_le_pi_norm y i).trans ((norm_le_rad y).trans le))
  refine ⟨b, y 0, y 1, mem _, mem _, ?_⟩
  have : pair (y 0) (y 1) = y := by ext i; fin_cases i <;> simp [pair]
  rw [this]
  exact ((stereo b).left_inv ((mem_stereo_source b).mpr dn)).symm

private lemma ang_trace {h : sph 2 → ℝ} (hc : Continuous h)
    (chain : ∀ q, Chain g n (tx t (r • incl q)) (h q))
    {w : Word} (hw : w.length + 2 ≤ n) (q : sph 2) :
    ‖g w (tx t (r • incl q))‖ ^ 2 ≤
      216 ^ 2 * 4 * ∫ q, h q ∂area 2 := by
  obtain ⟨b,u,v,hu,hv,rfl⟩ := pair_surj q
  rw [mul_assoc]
  have hp (q : sph 2) : 0 ≤ h q := (sq_nonneg _).trans ((chain q).bound [] (Nat.zero_le _))
  exact (ang_box (t := t) (r := r) (b := b)
    (hc.comp (continuous_stereo_symm b))
    (fun y => chain ((stereo b).symm y)) hw hu hv).trans
    (mul_le_mul_of_nonneg_left (stereo_box_le b hc hp) (sq_nonneg _))

/-! ## Radial trace -/

private lemma radial_deriv (q : sph 2) (hr : 0 < r) (hb : r < 2)
    (hd : DifferentiableAt ℝ f (tx t (r • incl q))) :
    (2-r) * ‖deriv (fun r => f (tx t (r • incl q))) r‖ =
      ‖Z .radial f (tx t (r • incl q))‖ := by
  have d := hd.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r t).tx ((hasDerivAt_id' r).smul_const (incl q)))
  change (2-r) * ‖deriv (f ∘ _) r‖ = _
  rw [d.deriv, one_smul, Z, Axis.vec, x_tx, rad_smul, rad_incl, mul_one, abs_of_pos hr,
    ang_tx, dir_smul hr, dir_eq (rad_incl q)]
  have sm := tx_smul 0 (incl q) (-(2-r))
  rw [mul_zero] at sm
  rw [sm, map_smul, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hb)]

/-- Trace inequality on a shell on which x is at least the width. -/
public theorem shell_trace {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b-a ≤ 2-b)
    {H : V 3 → ℝ} (hc : ContinuousOn H (rad ⁻¹' Icc a b))
    (chain : ∀ y ∈ rad ⁻¹' Icc a b, Chain g 3 (tx t y) (H y))
    {y : V 3} (hy : rad y ∈ Icc a b) :
    (b-a) * ‖g [] (tx t y)‖ ^ 2 ≤ 3 * (216 ^ 2 * 4) * ∫ y in rad ⁻¹' Icc a b, H y := by
  have apos := zero_lt_one.trans_le ha
  have pos {r} (hr : r ∈ Icc a b) := apos.trans_le hr.1
  have mem {r} (hr : r ∈ Icc a b) (q : sph 2) : r • incl q ∈ rad ⁻¹' Icc a b := by
    rwa [mem_preimage, rad_smul, abs_of_pos (pos hr), rad_incl, mul_one]
  let h (p : ℝ × sph 2) := H (p.1 • incl p.2)
  have ch : ContinuousOn h (Icc a b ×ˢ univ) :=
    hc.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun p hp => mem hp.1 p.2
  have hi : Integrable h ((volume.restrict (Icc a b)).prod (area 2)) := by
    rw [← Measure.restrict_univ (μ := area 2), Measure.prod_restrict]
    exact ch.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  let m (r : ℝ) := ∫ q, H (r • incl q) ∂area 2
  have mi : IntegrableOn m (Icc a b) := hi.integral_prod_left
  let q : sph 2 := ⟨dir y, rad_eq_one.mp (rad_dir (rad_pos_iff.mp (pos hy)))⟩
  rw [annulus_integral apos.le hab.le (hc.integrableOn_compact isCompact_annulus),
    intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    mul_assoc (3:ℝ), ← integral_const_mul,
    ← show rad y • incl q = y from rad_smul_dir y]
  have cd r (hr : r ∈ Icc a b) := (chain _ (mem hr q)).cd []
  refine square_trace (f := fun r => g [] (tx t (r • incl q))) hab hy
    ((mi.continuousOn_mul (continuousOn_id.pow 2) isCompact_Icc).const_mul _)
    (fun r hr => (cd r hr).comp r
      (contDiffAt_const.tx (contDiffAt_id.smul contDiffAt_const))) ?_
  intro r hr
  have le (w : Word) (hw : w.length + 2 ≤ 3) :
      ‖g w (tx t (r • incl q))‖ ^ 2 ≤ 216 ^ 2 * 4 * (r ^ 2 * m r) := by
    have mp : 0 ≤ m r := integral_nonneg fun q' =>
      (sq_nonneg _).trans ((chain _ (mem hr q')).bound [] (Nat.zero_le _))
    refine (ang_trace
      (hc.comp_continuous ((continuous_const (y := r)).smul continuous_subtype_val) (mem hr))
      (fun q' => chain _ (mem hr q')) hw q).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left mp (one_le_pow₀ (ha.trans hr.1))) (by positivity)
  refine ⟨le [] (by decide), ?_⟩
  have hs : b-a ≤ 2-r := hb.trans (sub_le_sub_left hr.2 _)
  have rr : r < 2 := sub_pos.mp ((sub_pos.mpr hab).trans_le hs)
  refine (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) 2).trans ?_
  rw [radial_deriv q (pos hr) rr ((cd r hr).differentiableAt one_ne_zero),
    (chain _ (mem hr q)).step]
  exact le [.radial] (by decide)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Sobolev
