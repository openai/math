module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Slice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereAreaStereo

/-!
# Compensated slice estimate

On a hemisphere we integrate a connection one-form against a two-form.
With the tangential boundary condition on the one-form,
the result is controlled by the L² norms and those of
the background exterior derivatives — the product of undifferentiated
norms is not needed. We prove this by radial homotopy on the
stereographic ball and Stokes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

namespace Homotopy
open scoped VRing
open ESU

/-- Stereographic coordinates and radial contraction. -/
abbrev chart := sph.stereo (n := 3) true

def ball := chart.symm ⁻¹' H

def shrink (r : ℝ) (q : S3) : S3 := chart.symm (r • chart q)

variable {r : ℝ} {q : S3}

lemma source (h : q ∈ H) : q ∈ chart.source := by
  apply (sph.mem_stereo_source _).mpr
  change 1 + 1 * S3.z q ≠ 0
  exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_one h))

lemma mem_ball (x : V 3) : x ∈ ball ↔ 1 ≤ sph.factor x := by
  change 0 ≤ 1 * (sph.factor x - 1) ↔ _
  rw [one_mul, sub_nonneg]

lemma factor (h : r ∈ Icc 0 1) (x : V 3) :
    sph.factor x ≤ sph.factor (r • x) := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₀ := h.1
  rw [sph.factor, sph.factor, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
    gcongr
    exact (mul_le_of_le_one_left (by positivity) h.2).trans (mul_le_of_le_one_left hx h.2))

lemma ball_shrink (h : r ∈ Icc 0 1) : MapsTo (r • ·) ball ball := fun x hx =>
  (mem_ball _).mpr (((mem_ball _).mp hx).trans (factor h x))

lemma shrink_mem (h : r ∈ Icc 0 1) (hq : q ∈ H) : shrink r q ∈ H := by
  apply ball_shrink h
  exact show chart.symm (chart q) ∈ H by rw [chart.left_inv (source hq)]; exact hq

open scoped Pointwise in
lemma integral_shrink (h : r ∈ Icc 0 1) {g : S3 → ℝ} (hg : Integrable g μ)
    (nn : ∀ q, 0 ≤ g q) :
    r^3 * ∫ q, g (shrink r q) ∂μ ≤ ∫ q, g q ∂μ := by
  rcases h.1.eq_or_lt with e | h₀
  · subst r; simpa using integral_nonneg (μ := μ) nn
  let G (x : V 3) := sph.factor (r⁻¹ • x)^3 * g (chart.symm x)
  have change : Change volume ball chart.symm (fun x => sph.factor x ^ 3) μ := by
    simpa only [univ_inter] using! (sph.change_stereo true).cut S3.measurableSet_hemi
  have sub : r • ball ⊆ ball := ball_shrink h |>.image_subset
  have ne := h₀.ne'
  rw [change.integral, change.integral g,
    show (fun x => sph.factor x ^ 3 • g (shrink r (chart.symm x))) =
      (fun x => G (r • x)) by
      funext x
      rw [shrink, chart.right_inv (show x ∈ chart.target from trivial)]
      unfold G
      rw [inv_smul_smul₀ ne]
      rfl,
    Measure.setIntegral_comp_smul_of_pos _ _ _ h₀,
    show Module.finrank ℝ (V 3) = 3 by simp [V], smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]
  have hi := (change.integrable g).mp hg
  refine (integral_mono_of_nonneg ?_ (hi.mono_set sub) ?_).trans
    (setIntegral_mono_set hi (.of_forall fun x =>
      mul_nonneg (pow_nonneg (sph.factor_pos _).le _) (nn _)) (ae_of_all _ sub))
  · exact .of_forall fun x => mul_nonneg (pow_nonneg (sph.factor_pos _).le _) (nn _)

  · refine .of_forall fun x => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sph.factor_pos _).le ?_ _) (nn _)
    simpa only [smul_inv_smul₀ ne] using factor h (r⁻¹ • x)

/-! ## Deformation -/

def R (s : ℝ) := Real.smoothTransition (2*s + 3/2)

def low (t : ℝ) (p : ESU) : ESU := (t, p.2)

def high (t : ℝ) (p : ESU) : ESU := (t, shrink (R (p.1 - t)^4) p.2)

abbrev times (t : ℝ) := Icc (t-1) t
abbrev box (t : ℝ) := iSlab (times t)

lemma R_nonneg (s) : 0 ≤ R s := Real.smoothTransition.nonneg _
lemma R_le (s) : R s ≤ 1 := Real.smoothTransition.le_one _
lemma R_mem (s) : R s ^ 4 ∈ Icc 0 1 :=
  ⟨pow_nonneg (R_nonneg _) _, pow_le_one₀ (R_nonneg _) (R_le _)⟩

variable {p : ESU} {t : ℝ}

lemma low_mem (h : p ∈ box t) : low t p ∈ slice t := ⟨rfl, h.2⟩

lemma high_mem (h : p ∈ box t) : high t p ∈ slice t := ⟨rfl, shrink_mem (R_mem _) h.2⟩

lemma high_end (h : p.1 = t) (hp : 0 ≤ z p) : high t =ᶠ[𝓝 p] low t := by
  filter_upwards [continuous_snd.continuousAt.eventually
      (chart.open_source.mem_nhds (source hp)),
    continuous_fst.continuousAt.eventually (lt_mem_nhds (show t-1/4 < p.1 by linarith))]
    with q hq hq'
  change _ < _ at hq'
  rw [high, R, Real.smoothTransition.one_of_one_le (by linarith), one_pow, shrink, one_smul,
    chart.left_inv hq]
  rfl

def stamp : Mat 4 4 := Matrix.diagonal fun i => if i = 0 then 0 else 1

lemma cd_low : CdAt ESU ESU ∞ (low t) p := cdAt_const.prodMk (cd_snd S3.reg p)

lemma stamp_mulVec (v : V 4) : stamp *ᵥ v = vecT 0 (space v) := by
  funext i
  cases i using Fin.cases <;> simp [stamp, Matrix.mulVec_diagonal, vecT_succ, space]

lemma fr_low : fr (low t) p = stamp := by
  apply Matrix.ext_of_mulVec_single
  intro i
  unfold fr frJac low
  rw [jac_prodMk cdAt_const (cd_snd S3.reg _), jac_const, jac_snd,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vstack_mulVec,
    Matrix.zero_mulVec, frame, spatialBlock_mulVec, sndMat_mulVec, vprod13_symm, vprod13,
    coframe, spatialBlock_mulVec, space_vecT, stamp_mulVec]

  simp [S3.coframe_mul_frame]

lemma stamp_space (x) : stamp * spatialBlock x = spatialBlock x * stamp := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, stamp_mulVec, spatialBlock_mulVec, space_vecT,
    ← Matrix.mulVec_mulVec, stamp_mulVec, spatialBlock_mulVec, vecT_zero, space_vecT]

lemma stamp_tangent : stamp * tangent p = tangent (low t p) * stamp := by
  rw [tangent, tangent, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul]
  rw [Reflection.rot4, stamp_space]; rfl

lemma moment_stamp (x : TA) (y : TB) :
    moment (pull₁ stamp x) (pull₂ stamp y) 0 = moment x y 0 := by
  vring

/-! The shrinking end of the homotopy. We factor three powers of R
out of the Jacobian; the remaining coefficient is bounded on
a fixed compact slab after time translation. -/

namespace Shrink

def r₀ (p : ESU) := R p.1
def x₀ (p : ESU) := chart p.2
def inner (p : ESU) := r₀ p ^ 4 • x₀ p
def outer (y : V 3) : ESU := (0, chart.symm y)

lemma expr (t) : high t = shift t ∘ ((outer ∘ inner) ∘ shift (-t)) := by
  funext p
  rw [high, sub_eq_add_neg]
  simp [shift, outer, inner, r₀, x₀, shrink]

lemma hr : CmAt ESU ∞ r₀ p :=
  (((cmAt_const.mul (cm_fst p)).add cmAt_const).postcomp
    Real.smoothTransition.contDiff.contDiffAt)

lemma hx (h : 0 ≤ z p) : CmAt ESU ∞ x₀ p :=
  (((sph.isChart true ∞).cdAt (source h)).comp p (cd_snd S3.reg p)).cmAt

lemma hi (h : 0 ≤ z p) : CdAt ESU (flat 3) ∞ inner p :=
  ((hr.pow 4).smul (hx h)).cdAt _

lemma ho (y : V 3) : CdAt (flat 3) ESU ∞ outer y :=
  cdAt_const.prodMk (sph.cd_stereo_symm true ∞ y)

lemma hc (h : 0 ≤ z p) : CdAt ESU ESU ∞ (outer ∘ inner) p :=
  (ho _).comp p (hi h)

def coeff (p : ESU) : Mat 3 4 :=
  Matrix.of fun i j => ((4 * Ederiv j r₀ p) • x₀ p + r₀ p • Ederiv j x₀ p) i

lemma cm_coeff (h : 0 ≤ z p) : CmAt ESU ∞ coeff p :=
  cmAt_matrix.mpr fun i j =>
    (((cmAt_const.mul (hr.Ederiv j)).smul (hx h)).add (hr.smul ((hx h).Ederiv j))).apply i

lemma fr_inner (h : 0 ≤ z p) :
    frJac ESU (flat 3) frame (fun _ => 1) inner p = r₀ p ^ 3 • coeff p := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [frJac, Matrix.one_mul, ← Matrix.mulVec_mulVec, jac_mulVec_flat,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  have a : CmAt ESU 1 r₀ p := hr.of_le (by decide)
  have b := a.mul a
  have pow : frD ESU frame j (fun p => r₀ p ^ 4) p =
      r₀ p ^ 3 * (4 * Ederiv j r₀ p) := by
    rw [show (fun p => r₀ p ^ 4) = (fun p => (r₀ p*r₀ p)*(r₀ p*r₀ p)) by funext; ring,
      frD_mul _ b b, frD_mul _ a a]
    unfold Ederiv
    ring
  change frD ESU frame j (fun p => r₀ p ^ 4 • x₀ p) p =
    r₀ p ^ 3 • ((4 * Ederiv j r₀ p) • x₀ p + r₀ p • Ederiv j x₀ p)
  rw [frD_smul _ (a.pow 4) ((hx h).of_le (by decide)), pow, smul_add,
    smul_smul, smul_smul, ← pow_succ]

def jacRest (p : ESU) : Mat 4 4 :=
  frJac (flat 3) ESU (fun _ => 1) coframe outer (inner p) * coeff p

lemma continuous_rest (h : 0 ≤ z p) : ContinuousAt jacRest p :=
  ((((ho _).frJac (isDFrame_flat _) isDFrame (r := ∞) (by simp)).comp p
    (hi h)).matrix_mul (cm_coeff h)).continuousAt

lemma fr_shift (t p) : frJac ESU ESU frame coframe (shift t) p = 1 := by
  rw [frJac, jac_shift, Matrix.mul_one]
  exact coframe_mul_frame p

lemma jacEq (t : ℝ) (h : 0 ≤ z p) :
    fr (high t) p = R (p.1 - t) ^ 3 • jacRest (shift (-t) p) := by
  have h' : 0 ≤ z (shift (-t) p) := h
  have c := (hc h').of_le (show (1:ℕ∞ω) ≤ ∞ by decide)
  have s : CdAt ESU ESU 1 (shift (-t)) p := cd_shift _ _
  rw [expr, fr, isDFrame.frJac_comp _ (cd_shift t _) (c.comp p s),
    isDFrame.frJac_comp _ c s, fr_shift, fr_shift, Matrix.mul_one, Matrix.one_mul,
    (isDFrame_flat _).frJac_comp _ ((ho _).of_le (by decide)) ((hi h').of_le (by decide)),
    fr_inner h', Matrix.mul_smul, sub_eq_add_neg]
  rfl

end Shrink
open Homotopy.Shrink

lemma cd_high (t : ℝ) (h : 0 ≤ z p) : CdAt ESU ESU ∞ (high t) p := by
  rw [expr]
  exact (cd_shift _ _).comp p ((hc (p := shift (-t) p) h).comp p (cd_shift _ _))

lemma fr_start (hp : p.1 = t-1) (h : 0 ≤ z p) : fr (high t) p = 0 := by
  rw [jacEq t h, hp, R, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

lemma fr_end (hp : p.1 = t) (h : 0 ≤ z p) : fr (high t) p = stamp := by
  have e := high_end hp h
  rw [← fr_low (t := t) (p := p), fr, frJac, frJac, e.self_of_nhds, jac_congr e]

lemma fr_bound : ∃ C : ℝ, 0 < C ∧ ∀ {t p}, p ∈ box t →
    ‖fr (high t) p‖ ≤ R (p.1 - t)^3 * C := by
  have K : IsCompact (box 0) := SlabLaw.compact_half isCompact_Icc
  obtain ⟨C, h⟩ := K.exists_bound_of_continuousOn (fun p hp =>
    (continuous_rest hp.2).continuousWithinAt)
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun {t p} hp => ?_⟩
  have mem : shift (-t) p ∈ box 0 := by
    obtain ⟨⟨hl, hr⟩, hz⟩ := hp
    exact ⟨show _ ≤ p.1 + -t ∧ _ from ⟨by linarith, by change p.1 + -t ≤ 0; linarith⟩, hz⟩
  have nn := pow_nonneg (R_nonneg (p.1 - t)) 3
  rw [jacEq t hp.2, norm_smul, Real.norm_of_nonneg nn]

  exact mul_le_mul_of_nonneg_left ((h _ mem).trans (le_max_left ..)) nn

/-! ## Norms -/

variable {E : Type*} [NormedAddCommGroup E] {f g : ESU → E}
variable {w : ESU → ESU → Mat 4 4 → E → E} {k : ℕ} {u C : ℝ}

lemma low_cost (hc : Costs k w C) (hc₀ : 0 < C)
    (hf : ContinuousOn f (slice t)) (hu : u ∈ times t)
    (e : ∀ p ∈ box t, g p = w p (low t p) (fr (low t) p) (f (low t p))) :
    northL2 u g ≤ C * ‖stamp‖^k * northL2 t f := by
  change northL2 u g ≤ _ * northL2 u (f ∘ low t)
  refine north_le (by positivity) (hf.comp
    (fun _ _ => cd_low.continuousAt.continuousWithinAt) (fun _ hp => ⟨rfl, hp.2⟩))
    (fun p hp => ?_)
  have hp' : p ∈ box t := ⟨show p.1 ∈ times t from (show p.1 = u from hp.1) ▸ hu, hp.2⟩
  rw [e p hp', fr_low, mul_assoc]
  exact hc ..

lemma shrink_cost (hf : ContinuousOn f (slice t)) :
    R (u-t)^6 * northL2 u (f ∘ high t) ≤ northL2 t f := by
  refine le_of_sq_le_sq ?_ north_nonneg
  rw [mul_pow, north_sq, north_sq, ← pow_mul, show 6*2 = 4*3 by rfl, pow_mul]
  exact integral_shrink (R_mem _) (integrable_slice (hf.norm.pow 2))
    (fun _ => sq_nonneg _)

lemma high_cost (hc : Costs k w C) (hc₀ : 0 < C) (hk : 2 ≤ k)
    (hf : ContinuousOn f (slice t)) (hu : u ∈ times t)
    {B : ℝ} (hb : 0 < B)
    (frc : ∀ p ∈ box t, ‖fr (high t) p‖ ≤ R (p.1 - t)^3 * B)
    (e : ∀ p ∈ box t, g p = w p (high t p) (fr (high t) p) (f (high t p))) :
    northL2 u g ≤ C * B^k * northL2 t f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shrink_cost (u := u) hf) (by positivity))
  have sub : slice u ⊆ box t := fun _ hp => ⟨singleton_subset_iff.mpr hu hp.1, hp.2⟩
  have hr := R_nonneg (u-t)
  rw [← mul_assoc]
  refine north_le (by positivity) (hf.comp
    (fun _ hp => (cd_high t hp.2).continuousAt.continuousWithinAt)
    (fun _ hp => high_mem (sub hp))) (fun p hp => ?_)
  rw [e p (sub hp), Function.comp_apply, mul_assoc, mul_assoc, ← mul_assoc (B^k)]
  refine (hc ..).trans ?_
  gcongr
  refine (pow_le_pow_left₀ (norm_nonneg _) (frc _ (sub hp)) k).trans ?_
  rw [mul_comm _ B, mul_pow, ← pow_mul, show p.1 = u from hp.1]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr (R_le _) (by omega)) (by positivity)

/-! ## Application to the current -/

variable [GeoCart] {a : ESU → TA} {b : ESU → TB}

lemma low_wire (ha : Wire {t} a) : Wire (times t) (take₁ (low t) a) where
  reg _ hp := cm_take₁ cd_low (ha.reg _ (low_mem hp))
  wall p hp hz := by
    rw [take₁, carry₁, fr_low, pull₁_m₁, ← pull₁_mul,
      stamp_tangent (t := t), pull₁_mul, pull₁_m₁, ha.wall _ (low_mem hp) hz,
      map_zero, (Sym.pull₁_lin _).map_zero, map_zero]

lemma high_reg (hb : Reg {t} b) : Reg (times t) (take₂ (high t) b) :=
  fun _ hp => cm_take₂ (cd_high t hp.2) (hb _ (high_mem hp))

lemma final_pair :
    slicePair t (take₁ (low t) a) (take₂ (high t) b) = slicePair t a b := by
  apply integral_congr_ae
  filter_upwards [aeH] with q hq
  have h : 0 ≤ z (t, q) := hq

  rw [take₁, take₂, (high_end rfl h).self_of_nhds, show low t (t, q) = (t, q) from rfl,
    carry₁_self, carry₂_self, fr_low, fr_end rfl h, moment_stamp]

lemma initial_pair [PairingAPI] :
    slicePair (t-1) (take₁ (low t) a) (take₂ (high t) b) = 0 := by
  obtain ⟨C, _, hc⟩ := costs₂
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) (aeH.mono ?_)) (by simp)
  intro q hq
  dsimp only
  have h : 0 ≤ z (t-1, q) := hq
  rw [take₂, fr_start rfl h]
  have e (p q x) : carry₂ p q 0 x = 0 := by simpa using hc p q 0 x
  have m y : moment y 0 = 0 := (bil PairingAPI.moment_bil y).map_zero
  rw [e, m]
  rfl

end Homotopy

open Homotopy

/-- Slice estimate with curvature only on one side if the two-form
is closed, plus a correction otherwise. -/
theorem compensation [GeoCart] [GeoExterior] [PairingAPI] [EulerLagrangeAPI] :
    ∃ C : ℝ, 0 < C ∧ ∀ {t a b}, Wire {t} a → Reg {t} b →
      |slicePair t a b| ≤ C *
        (northL2 t (D₁ a) * northL2 t b + northL2 t a * northL2 t (D₂ b)) := by
  obtain ⟨B, hB, hb⟩ := fr_bound
  obtain ⟨X, hX, hx⟩ := costs₁
  obtain ⟨Y, hY, hy⟩ := costs₂
  obtain ⟨Z, hZ, hz⟩ := costs₃
  let c₁ := Y * ‖stamp‖^2 * (Y * B^2)
  let c₂ := X * ‖stamp‖^1 * (Z * B^3)
  let C := max 1 (max c₁ c₂)
  refine ⟨pairCost * C, mul_pos pairCost_pos (zero_lt_one.trans_le (le_max_left ..)),
    fun {t a b} h g => ?_⟩
  rw [← final_pair, ← sub_zero (slicePair ..), ← initial_pair (t := t) (a := a) (b := b),
    mul_assoc]
  apply slicePair_bound (low_wire h) (high_reg g)
  intro u hu
  rw [mul_add]
  apply add_le_add

  · have l : c₁ ≤ C := le_max_of_le_right (le_max_left ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right l (mul_nonneg north_nonneg north_nonneg))
    unfold c₁
    rw [mul_mul_mul_comm (Y * ‖stamp‖^2)]
    exact mul_le_mul
      (low_cost hy hY h.reg.d₁.cont hu
        (fun _ hp => d_take₁ cd_low (h.reg _ (low_mem hp))))
      (high_cost hy hY le_rfl g.cont hu hB (fun _ => hb) (fun _ _ => rfl))
      north_nonneg (mul_nonneg (by positivity) north_nonneg)
  · have l : c₂ ≤ C := le_max_of_le_right (le_max_right ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right l (mul_nonneg north_nonneg north_nonneg))
    unfold c₂
    rw [mul_mul_mul_comm (X * ‖stamp‖^1)]
    exact mul_le_mul
      (low_cost hx hX h.reg.cont hu (fun _ _ => rfl))
      (high_cost hz hZ (by decide) g.d₂.cont hu hB (fun _ => hb)
        (fun _ hp => d_take₂ (cd_high t hp.2) (g _ (high_mem hp))))
      north_nonneg (mul_nonneg (by positivity) north_nonneg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
