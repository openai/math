module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.News
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Compactifying full news

Reciprocal substitution for a Schwartz waveform on the round cylinder,
used for negative *and* positive ends. We show the usual smoothness and
convergence with arbitrary inverse powers of the compactifying variable `x`.
Allow time argument `b/x` for smooth parameter `b`, only required nonzero
at the endpoint; this subsumes affine gauge changes of retarded time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Ends

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

public abbrev X := ℝ × ℝ × V 3

@[expose] public def value (s : News) (k : ℕ) (p : X) : Mat 3 3 :=
  if 0 < p.1 then p.1⁻¹ ^ k • s (tx (p.2.1 / p.1) (dir p.2.2)) else 0

/-- Family of all kernels (for any derivative, with any power). -/
def K (s : News) (k : ℕ) (l : List (Fin 4)) : X → Mat 3 3 :=
  value (pds l s) k

@[expose] public def arg (p : X) : V 4 := tx (p.2.1 / p.1) (dir p.2.2)
def weight (p : X) : ℝ := |p.1| + |p.2.1|
def Here (p : X) : Prop := p.2.2 ≠ 0 ∧ 0 < weight p

variable {p : X} {s : News} {c : ℝ} {k : ℕ} {l : List (Fin 4)}

public lemma arg_mem (hp : p.2.2 ≠ 0) : arg p ∈ NP.cyl := by
  simpa [NP.cyl, arg] using rad_dir hp

lemma weight_cts : Continuous weight :=
  continuous_fst.abs.add continuous_snd.fst.abs

lemma Here.around (hp : Here p) : ∀ᶠ y in 𝓝 p, Here y :=
  (continuousAt_snd.snd.eventually_ne hp.1).and
    (weight_cts.continuousAt.eventually (lt_mem_nhds hp.2))

lemma bound (hs : s.Control l.length k c)
    (hp : p.2.2 ≠ 0) :
    ‖K s k l p‖ * weight p ^ k ≤ c := by
  have h := hs l le_rfl _ (arg_mem hp)
  simp only [K, value]
  split
  · rename_i hpos
    have ht : (arg p) 0 = p.2.1 / p.1 := by rfl
    have hw : p.1⁻¹ * weight p = 1 + |(arg p) 0| := by
      rw [weight, ht, abs_div, abs_of_pos hpos]
      field_simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_comm (p.1⁻¹ ^ k), mul_assoc, ← mul_pow, hw, ← Real.rpow_natCast]
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (by positivity)))
        (norm_nonneg _)
  · rw [norm_zero, zero_mul]
    exact le_trans (by positivity) h

lemma tends_zero (hp : Here p) (k : ℕ) (l : List (Fin 4)) :
    Tendsto (fun z => K z.1 k l z.2) (newsSmall ×ˢ 𝓝 p) (𝓝 0) := by
  have hc : 0 < weight p ^ k / 2 := half_pos (pow_pos hp.2 _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ y in 𝓝 p, weight p ^ k / 2 < weight y ^ k :=
    (weight_cts.pow k).continuousAt.eventually
      (lt_mem_nhds (half_lt_self (pow_pos hp.2 k)))
  filter_upwards [tendsto_snd.eventually h, tendsto_snd.eventually hp.around,
    tendsto_fst.eventually
      (eventually_newsSmall_control l.length k (mul_pos hε hc))] with z hy hy' hs
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_right
    ((bound hs hy'.1).trans_lt (mul_lt_mul_of_pos_left hy hε))
    (pow_pos hy'.2 _).le

lemma zero_deriv (hp : Here p) (h0 : p.1 = 0)
    (hs : s.Schwartz) (k : ℕ) (l : List (Fin 4)) :
    HasFDerivAt (K s k l) (0 : X →L[ℝ] Mat 3 3) p := by
  obtain ⟨c, hc⟩ := hs.rapid l.length ↑(k+2 : ℕ)
  have hk : K s k l p = 0 := by simp [K, value, h0]
  refine hasFDerivAt_iff_isLittleO.mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have ev : ∀ᶠ y in 𝓝 p, |y.1| * c < ε * weight y ^ (k+2) :=
    (continuousAt_fst.abs.mul_const c).eventually_lt
      (continuousAt_const.mul (weight_cts.pow _).continuousAt)
      (by simpa [h0] using mul_pos hε (pow_pos hp.2 (k+2)))
  filter_upwards [ev, hp.around] with y hy hy'
  rw [hk, zero_apply, sub_zero, sub_zero]
  have hyy : |y.1| ≤ ‖y - p‖ := by
    simpa [h0, Real.norm_eq_abs] using
      (show ‖(y-p).1‖ ≤ ‖y-p‖ from le_max_left ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hyy hε.le)
  have he : K s k l y = y.1 ^ 2 • K s (k+2) l y := by
    simp only [K, value]
    split
    · rw [smul_smul, pow_add]
      congr 1
      field_simp
    · rw [smul_zero]
  rw [he, norm_smul, Real.norm_eq_abs, abs_pow, sq, mul_assoc, mul_comm ε]
  gcongr
  rw [← mul_le_mul_iff_left₀ (pow_pos hy'.2 (k+2)), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (bound hc hy'.1) (abs_nonneg _)).trans hy.le

open ContinuousLinearMap

def dx : X →L[ℝ] ℝ := fst ℝ _ _

def num (i : Fin 4) (p : X) : ℝ := tx p.2.1 (p.1 • dir p.2.2) i

def cof (i : Fin 4) (p : X) : X →L[ℝ] ℝ :=
  p.1 • fderiv ℝ (num i) p - num i p • dx

lemma num_cd (i : Fin 4) (hp : p.2.2 ≠ 0) : ContDiffAt ℝ ∞ (num i) p :=
  (contDiff_apply ℝ ℝ i).contDiffAt.comp _
    (contDiffAt_snd.fst.tx (contDiffAt_fst.smul
      ((contDiffAt_dir hp).comp (f := fun y => y.2.2) p contDiffAt_snd.snd)))

lemma cof_cd (i : Fin 4) (hp : p.2.2 ≠ 0) : ContDiffAt ℝ ∞ (cof i) p :=
  (contDiffAt_fst.smul ((num_cd i hp).fderiv_right (by simp))).sub
    ((num_cd i hp).smul contDiffAt_const)

lemma pow_deriv (k : ℕ) (hne : p.1 ≠ 0) :
    HasFDerivAt (fun y : X => y.1⁻¹ ^ k)
      ((-(k:ℝ) * p.1⁻¹ ^ (k+1)) • dx) p := by
  have h : HasDerivAt (fun t : ℝ => t⁻¹ ^ k)
      (-(k:ℝ) * p.1⁻¹ ^ (k+1)) p.1 := by
    refine ((hasDerivAt_inv hne).pow k).congr_deriv ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ, inv_pow]
      ring
  exact h.comp_hasFDerivAt p (show HasFDerivAt Prod.fst dx p from dx.hasFDerivAt)

def gradient (p : X) (i : Fin 4) : X →L[ℝ] ℝ := p.1⁻¹ ^ 2 • cof i p

lemma arg_deriv (hp : p.2.2 ≠ 0) (hne : p.1 ≠ 0) :
    HasFDerivAt arg (pi (gradient p)) p := by
  refine hasFDerivAt_pi.mpr (fun i => ?_)
  have e : (fun y => arg y i) =ᶠ[𝓝 p] fun y => y.1⁻¹ ^ 1 * num i y := by
    filter_upwards [continuousAt_fst.eventually_ne hne] with y hy
    rw [arg, num, pow_one, ← smul_eq_mul, ← Pi.smul_apply, ← tx_smul,
      inv_smul_smul₀ hy, div_eq_inv_mul]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ e
  have hn := ((num_cd i hp).differentiableAt (by simp)).hasFDerivAt
  refine ((pow_deriv 1 hne).mul hn).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [gradient, cof, smul_apply, add_apply, sub_apply, smul_eq_mul]
  norm_num
  field_simp
  ring

/-- The derivative of a kernel is smooth coefficients times other kernels.
The power shifts come from differentiating the argument (2) and power (1). -/
def DK (s : News) (k : ℕ) (l : List (Fin 4)) (p : X) : X →L[ℝ] Mat 3 3 :=
  (∑ i : Fin 4, (cof i p).smulRight (K s (k+2) (i::l) p)) +
    ((-(k:ℝ)) • dx).smulRight (K s (k+1) l p)

lemma K_pos (s : News) (k : ℕ) (l : List (Fin 4)) (hp : 0 < p.1) :
    K s k l p = p.1⁻¹ ^ k • pds l s (arg p) := ite_eq_left hp

lemma DK_nonpos (s : News) (k : ℕ) (l : List (Fin 4)) (h : p.1 ≤ 0) :
    DK s k l p = 0 := by
  simp [DK, K, value, h.not_gt]

lemma K_deriv (hp : Here p) (hs : s.Schwartz) (k : ℕ) (l : List (Fin 4)) :
    HasFDerivAt (K s k l) (DK s k l p) p := by
  rcases le_or_gt p.1 0 with h|h
  · rw [DK_nonpos _ _ _ h]
    rcases h.eq_or_lt with he|he
    · exact zero_deriv hp he hs k l
    refine (hasFDerivAt_const 0 p).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds he)] with y hy
    exact ite_eq_right hy.not_gt
  have e : K s k l =ᶠ[𝓝 p] fun y => y.1⁻¹ ^ k • pds l s (arg y) :=
    (continuousAt_fst.eventually (lt_mem_nhds h)).mono fun _ => K_pos s k l
  have hc : ContDiffAt ℝ ∞ (pds l s) (arg p) :=
    (hs.angular _ (arg_mem hp.1)).cd.pds l
      (WithTop.coe_le_coe.mpr (show (⊤:ℕ∞) + l.length ≤ ⊤ from le_top))
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt.comp p (arg_deriv hp.1 h.ne')
  refine (((pow_deriv k h.ne').smul hd).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq e
  simp only [DK, add_apply, sum_apply, smul_apply, smulRight_apply, comp_apply,
    Function.comp_apply, K_pos _ _ _ h]
  congr 1
  · rw [fderiv_apply_eq_sum_pd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pi_apply, gradient, smul_apply, pds_cons, smul_eq_mul, smul_smul, smul_smul, pow_add]
    congr 1
    ring
  · rw [smul_eq_mul, smul_eq_mul, smul_smul]
    congr 1
    ring

lemma tends_K {F : Filter News} (hs : s.Schwartz)
    (hF : ∀ᶠ u in F, u.Schwartz) (hp : Here p)
    (ht : ∀ k l, Tendsto (fun z => K z.1 k l z.2) (F ×ˢ 𝓝 p) (𝓝 (K s k l p)))
    (k : ℕ) (l : List (Fin 4)) :
    TendsCAt ∞ F (fun u => K u k l) (K s k l) p := by
  have hd k l : ∀ᶠ z in F ×ˢ 𝓝 p,
      HasFDerivAt (K z.1 k l) (DK z.1 k l z.2) z.2 :=
    ((tendsto_fst.eventually hF).and (tendsto_snd.eventually hp.around)).mono
      fun _ h => K_deriv h.2 h.1 k l
  have hd₀ k l : ∀ᶠ y in 𝓝 p, HasFDerivAt (K s k l) (DK s k l y) y :=
    hp.around.mono fun _ hy => K_deriv hy hs k l
  refine .infty fun n => ?_
  induction n generalizing k l with
  | zero =>
    rw [Nat.cast_zero]
    exact .zero (ht k l) ((hd k l).mono fun _ h => h.continuousAt)
      ((hd₀ k l).mono fun _ h => h.continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine .succ_of_hasFDerivAt (g := fun u => DK u k l) (ht k l) (hd k l) (hd₀ k l) ?_
    have aux (j m) (D : X → X →L[ℝ] ℝ) (hD : ContDiffAt ℝ ∞ D p) :
        TendsCAt n F (fun u y => (D y).smulRight (K u j m y))
          (fun y => (D y).smulRight (K s j m y)) p :=
      (((hD.of_le (WithTop.coe_le_coe.mpr (le_top (α := ℕ∞)))).tendsCAt.clm
        (smulRightL ℝ X (Mat 3 3))).clm_apply (ih j m))
    unfold DK
    exact (TendsCAt.sum (fun i _ => aux (k+2) (i::l) _ (cof_cd i hp.1))).add
      (aux _ _ _ contDiffAt_const)

lemma here (hn : p.2.2 ≠ 0) (hp : p.1 = 0 → p.2.1 ≠ 0) : Here p := by
  refine ⟨hn, ?_⟩
  rw [weight]
  by_cases h : p.1 = 0
  · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (hp h))
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)

public lemma value_cd (hs : s.Schwartz) (k : ℕ)
    (hn : p.2.2 ≠ 0) (hp : p.1 = 0 → p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (value s k) p :=
  (tends_K (F := ⊥) hs (by simp) (here hn hp) (by simp) k []).contDiffAt

public lemma value_tends (k : ℕ) (hn : p.2.2 ≠ 0) (hp : p.1 = 0 → p.2.1 ≠ 0) :
    TendsCAt ∞ newsSmall (fun s => value s k) (fun _ => 0) p := by
  have hz j l : K 0 j l = fun _ => 0 := by ext y : 1; simp [K, pds_zero, value]
  rw [← hz k []]
  exact tends_K .zero' eventually_newsSmall_schwartz (here hn hp)
    (fun j l => by rw [hz]; exact tends_zero (here hn hp) j l) k []

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Ends
