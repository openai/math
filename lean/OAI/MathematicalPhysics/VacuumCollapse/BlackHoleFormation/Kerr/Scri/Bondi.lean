module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.StampAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd

/-!
# Bondi marking in both time directions
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## The complete Bondi clock

Integrate the parameter rate for round gauge and use the inverse
function theorem with parameters. Here `R` is a constant physical
length scale, i.e. the initial defining function is `x/R`.

-/

section

open Filter
open scoped Topology

private lemma running {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    {c : ℝ} (hc : 0 < c) (h : ∀ t, c ≤ deriv f t) (hz : f 0 = 0) :
    StrictMono f ∧ Function.Surjective f := by
  refine ⟨strictMono_of_deriv_pos (fun t => hc.trans_le (h t)), fun y => ?_⟩
  have he : c * (y / c) = y := mul_div_cancel₀ y hc.ne'
  rcases le_total 0 y with hy|hy
  · have ht := mul_sub_le_image_sub_of_le_deriv hd h (div_nonneg hy hc.le)
    rw [hz, sub_zero, sub_zero, he] at ht
    exact intermediate_value_univ _ _ hd.continuous ⟨hz.trans_le hy, ht⟩
  · have ht := mul_sub_le_image_sub_of_le_deriv hd h (div_nonpos_of_nonpos_of_nonneg hy hc.le)
    rw [hz, zero_sub, zero_sub, mul_neg, he, neg_le_neg_iff] at ht
    exact intermediate_value_univ _ _ hd.continuous ⟨ht, hy.trans_eq hz.symm⟩

private lemma coupled {p : Param} {f : Param → ℝ} {g : Param → Param} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f p)
    (hd : HasDerivAt (fun t => f (t, p.2)) a p.1) (ha : a ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, g (f q, q.2) = q) :
    ContDiffAt ℝ 2 g (f p, p.2) := by
  let D := fderiv ℝ f p
  have hd₀ := (hf.differentiableAt (by decide)).hasFDerivAt
  have he₀ : D (1, 0) = a :=
    (hd₀.comp_hasDerivAt (f := fun t => (t, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _))).unique hd
  let L := D.prod (ContinuousLinearMap.snd ℝ ℝ (V 3))
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨t, n⟩ h
    have hn : n = 0 := congrArg Prod.snd h
    subst n
    have ht : D (t, 0) = 0 := congrArg Prod.fst h
    rw [show (t, (0 : V 3)) = t • ((1, 0) : Param) from by simp,
      map_smul, he₀, smul_eq_mul] at ht
    exact Prod.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero ha ht) rfl
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  let F (q : Param) := (f q, q.2)
  have hF : ContDiffAt ℝ 2 F p := hf.prodMk contDiffAt_snd
  have hdF : HasFDerivAt F (e : Param →L[ℝ] Param) p := hd₀.prodMk hasFDerivAt_snd
  have hs := hF.hasStrictFDerivAt (by decide)
  rw [hdF.fderiv] at hs
  exact (hF.to_localInverse hdF (by decide)).congr_of_eventuallyEq (hs.localInverse_unique he)

section

variable (g : V 4 → Mat 4 4) (R : ℝ)

def rate (p : Param) := R * scale g p / normal g (mark g p) 0

def clock (p : Param) := ∫ t in (0:ℝ)..p.1, rate g R (t, p.2)

/-- Inverse: Bondi time at fixed label ↦ coordinate time. -/
def tau (n : V 3) : ℝ ≃o ℝ :=
  have : Nonempty (ℝ ≃o ℝ) := ⟨.refl _⟩
  Classical.epsilon fun e => ∀ t, e.symm t = clock g R (t, n)

def retime (p : Param) : Param := (tau g R p.2 p.1, p.2)

def reach : Param → V 4 := mark g ∘ retime g R

lemma clock_zero (n : V 3) : clock g R (0, n) = 0 := intervalIntegral.integral_same

end

namespace Markable
open SmoothBranching.Extensions

variable {g : V 4 → Mat 4 4} (h : Markable g)
  {p : Param} {n : V 3}
include h

lemma normal_pos (hp : p.2 ≠ 0) : 0 < normal g (mark g p) 0 :=
  h.forward (mem_univ _) (h.mark_face hp)

lemma rate_cd (R : ℝ) (hp : p.2 ≠ 0) : ContDiffAt ℝ 2 (rate g R) p :=
  (contDiffAt_const.mul (h.scale_cd hp)).div
    ((contDiffAt_pi.mp (h.mark_normal_cd hp) 0).of_le (by decide)) (h.normal_pos hp).ne'

lemma clock_cd (R : ℝ) (hp : p.2 ≠ 0) : ContDiffAt ℝ 2 (clock g R) p :=
  (contDiffAt_const (c := (0:ℝ))).integral (x := p) (r₀ := fun q => rate g R (q.2, q.1.2)) contDiffAt_fst
    (fun t _ => (h.rate_cd (p := (t, p.2)) R hp).comp (f := fun q : Param × ℝ => (q.2, q.1.2)) (p, t)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)) (by decide)

lemma clock_deriv (R : ℝ) (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => clock g R (t, n)) (rate g R (t, n)) t := by
  have hc : Continuous (fun t => rate g R (t, n)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((h.rate_cd (p := (t, n)) R hn).comp (f := fun t => (t, n)) t
        (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma clock_late (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ n, rad n = 1 → |clock g R (t, n) / t - R| ≤ ε := by
  have he := half_pos hε
  let f (n : V 3) (t : ℝ) := clock g R (t, n) - R * t
  have hd n (hn : rad n = 1) t : HasDerivAt (f n) (rate g R (t, n) - R) t := by
    simpa only [mul_one] using!
      (h.clock_deriv R (ne_of_unit hn) t).sub ((hasDerivAt_id' t).const_mul R)
  have hr : ∀ᶠ t in atTop, ∀ n, rad n = 1 → ‖rate g R (t, n) - R‖ ≤ ε / 2 := by
    refine (isCompact_rad_eq 1).eventually_all fun n hn => ?_
    have hn := ne_of_unit hn
    have hl := ((((h.scale_lim hn).const_mul R).div
      (h.normal_time_lim hn) one_ne_zero).sub_const R).norm
    rw [mul_one, div_one, sub_self, norm_zero] at hl
    exact hl.eventually (ge_mem_nhds he)
  obtain ⟨s, hs⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and hr)
  have hc : ContinuousOn (fun n => f n s) {n | rad n = 1} := fun n hn =>
    (((h.clock_cd (p := (s, n)) R (ne_of_unit hn)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).sub (continuousAt_const (y := R*s))).continuousWithinAt
  obtain ⟨B, hb⟩ := (isCompact_rad_eq 1).exists_bound_of_continuousOn hc
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop s,
    eventually_ge_atTop (B / (ε/2))] with t ht hst ht' n hn
  rw [div_sub' ht.ne', mul_comm t R, abs_div, abs_of_pos ht, div_le_iff₀ ht, ← Real.norm_eq_abs]
  have hm := (convex_Ici s).norm_image_sub_le_of_norm_deriv_le (C := ε/2)
    (fun u _ => (hd n hn u).differentiableAt)
    (fun u hu => by rw [(hd n hn u).deriv]; exact (hs u hu).2 n hn)
    self_mem_Ici hst
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hst)] at hm
  have hfts := hm.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hs _ le_rfl).1) he.le)
  have hfs := (hb n hn).trans ((div_le_iff₀' he).mp ht')
  exact (norm_le_norm_sub_add (f n t) (f n s)).trans
    ((add_le_add hfts hfs).trans_eq (by rw [← add_mul, add_halves]))

lemma mark_late (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ n, rad n = 1 → ‖ang (mark g (t, n)) - n‖ ≤ ε := by
  have he : ∀ᶠ t in atTop, ∀ n, rad n = 1 → ‖relabel g t n - n‖ ≤ ε := by
    refine (isCompact_rad_eq 1).eventually_all fun n hn => ?_
    have ht := ((h.turn_lim (ne_of_unit hn)).tendsto.sub tendsto_snd).norm
    rw [id, sub_self, norm_zero] at ht
    exact ht.eventually (ge_mem_nhds hε)
  filter_upwards [he] with t ht n hn
  rw [h.mark_eq, ang_face (h.turn_ne (ne_of_unit hn) t),
    dir_eq ((h.turn_rad (ne_of_unit hn) t).trans hn)]
  exact ht n hn

variable {R : ℝ} (hR : 0 < R)
include hR

lemma rate_pos (hp : p.2 ≠ 0) : 0 < rate g R p :=
  div_pos (mul_pos hR (h.scale_pos hp)) (h.normal_pos hp)

lemma tau_spec (hn : n ≠ 0) : ∀ t, (tau g R n).symm t = clock g R (t, n) := by
  obtain ⟨c, hc, hl⟩ := h.scale_lower hn
  have hd := h.clock_deriv R hn
  have hb (t) : R * c / 2 ≤ deriv (fun u => clock g R (u, n)) t := by
    rw [(hd t).deriv]
    have hp : (t, n).2 ≠ 0 := hn
    exact div_le_div₀ (mul_pos hR (h.scale_pos hp)).le
      (mul_le_mul_of_nonneg_left (hl t) hR.le) (h.normal_pos hp) (h.upper (h.mark_face hp))
  obtain ⟨hm, hs⟩ := running (fun t => (hd t).differentiableAt)
    (half_pos (mul_pos hR hc)) hb (clock_zero g R n)
  have he : ∃ e : ℝ ≃o ℝ, ∀ t, e.symm t = clock g R (t, n) :=
    ⟨(hm.orderIsoOfSurjective _ hs).symm, fun _ => rfl⟩
  exact Classical.epsilon_spec he

lemma tau_clock (hp : p.2 ≠ 0) : tau g R p.2 (clock g R p) = p.1 :=
  (congrArg (tau g R p.2) (h.tau_spec hR hp p.1).symm).trans
    (OrderIso.apply_symm_apply ..)

lemma clock_tau (hn : n ≠ 0) (t : ℝ) : clock g R (tau g R n t, n) = t :=
  (h.tau_spec hR hn _).symm.trans (OrderIso.symm_apply_apply ..)

lemma tau_zero (hn : n ≠ 0) : tau g R n 0 = 0 :=
  (congrArg (tau g R n) (clock_zero g R n).symm).trans (h.tau_clock (p := (0, n)) hR hn)

lemma retime_cd (hp : p.2 ≠ 0) : ContDiffAt ℝ 2 (retime g R) p := by
  let q := retime g R p
  have hq : q.2 ≠ 0 := hp
  have he : (clock g R q, q.2) = p := Prod.ext (h.clock_tau hR hp p.1) rfl
  rw [← he]
  refine coupled (h.clock_cd R hq) (h.clock_deriv R hq q.1) (h.rate_pos hR hq).ne' ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hq)] with q hq
  exact Prod.ext (h.tau_clock hR hq) rfl

lemma reach_cd (hp : p.2 ≠ 0) : ContDiffAt ℝ 2 (reach g R) p :=
  ((h.mark_cd (p := retime g R p) hp).of_le (by decide)).comp p (h.retime_cd hR hp)

lemma retime_snd (hp : p.2 ≠ 0) (v : Param) :
    (fderiv ℝ (retime g R) p v).2 = v.2 := by
  have he := ((h.retime_cd hR hp).differentiableAt (by decide)).hasFDerivAt.snd
  exact DFunLike.congr_fun (he.unique hasFDerivAt_snd) v

lemma reach_round (hp : p.2 ≠ 0) (v w : Param) :
    scale g (retime g R p) ^ 2 * induced g (reach g R) v w p = target p.2 v.2 w.2 := by
  have hq : (retime g R p).2 ≠ 0 := hp
  have hm := (h.mark_cd hq).differentiableAt (by decide)
  have hd := (h.retime_cd hR hp).differentiableAt (by decide)
  rw [induced, reach, fderiv_comp p hm hd, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← induced, h.round hq, h.retime_snd hR hp, h.retime_snd hR hp]
  rfl

lemma tau_deriv (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (tau g R n) (rate g R (tau g R n t, n))⁻¹ t :=
  HasDerivAt.of_local_left_inverse (tau g R n).continuous.continuousAt
    (h.clock_deriv R hn _) (h.rate_pos (p := (tau g R n t, n)) hR hn).ne'
    (.of_forall (h.clock_tau hR hn))

lemma reach_normal (hp : p.2 ≠ 0) :
    scale g (retime g R p) • fderiv ℝ (reach g R) p (1, 0) =
      R⁻¹ • normal g (reach g R p) := by
  let q := retime g R p
  have he := ((h.reach_cd hR hp).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t, p.2)) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ p.2))
  have hm : HasDerivAt (fun t => mark g (t, p.2)) (gen g (mark g q)) q.1 :=
    h.hasDerivAt_toFace (n := label g p.2) (mem_univ 0) (mem_univ q.1) (h.label_ne hp)
  have hv : fderiv ℝ (reach g R) p (1, 0) =
      (rate g R q)⁻¹ • gen g (mark g q) :=
    he.unique (hm.scomp (h := tau g R p.2) p.1 (h.tau_deriv hR hp p.1))
  have hq : q.2 ≠ 0 := hp
  rw [hv, gen, smul_smul, smul_smul]
  have he : scale g q * (rate g R q)⁻¹ * (normal g (mark g q) 0)⁻¹ = R⁻¹ := by
    rw [rate]
    field_simp [(h.scale_pos hq).ne', (h.normal_pos hq).ne', hR.ne']
  exact congrArg (· • normal g (mark g q)) he

end Markable

end

/-!
## Realizing the Bondi frame

Pass from the ambient angular-coordinate description to sphere
parameters and the collar Jacobian convention.
-/

section

open Filter Physical
open Topology

local notation "Domain" => line ×ᵐ sph 2
local notation "Ambient" => line ×ᵐ flat 3

/-- Inclusion from sphere to ambient parameters. -/
def proj (p : ℝ × sph 2) : Param := (p.1, p.2.val)

lemma unit_val (n : sph 2) : rad n.val = 1 := rad_eq_one.mpr n.2
lemma proj_ne (p : ℝ × sph 2) : (proj p).2 ≠ 0 := ne_of_unit (unit_val p.2)

lemma cd_proj : Cd Domain Ambient 1 proj :=
  (cd_fst reg_line).prodMk (fun p => (sph.cd_incl 1 p.2).comp_snd p)

/-- Differential of inclusion, with values in literal ambient vectors. -/
def diffProj (p : ℝ × sph 2) (v : V 3) : Param :=
  (((vprod 1 2).symm v).1 0, sph.frame p.2 *ᵥ ((vprod 1 2).symm v).2)

private lemma proj_diff (p : ℝ × sph 2) (v : V 3) :
    (linChart Ambient).symm (jac Domain Ambient proj p *ᵥ v) = diffProj p v := by
  have hf : CdAt Domain line 1 Prod.fst p := cd_fst (N := sph 2) reg_line p
  have hs : CdAt Domain (sph 2) 1 Prod.snd p := cd_snd (M := line) (sph.reg 2 1) p
  have hi := sph.cd_incl (n := 2) 1 (Prod.snd p)
  rw [show proj = fun p => (p.1, (sph.incl ∘ Prod.snd) p) from rfl,
    jac_prodMk hf (hi.comp (M := Domain) p hs), jac_fst, jac_comp (M := Domain) p hi hs, jac_snd,
    vstack_mulVec, fstMat_mulVec, ← Matrix.mulVec_mulVec, sndMat_mulVec,
    linChart_symm_prod, ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma diffProj_first (p : ℝ × sph 2) : diffProj p (Pi.single 0 1) = (1, 0) := by
  let v := (vprod 1 2).symm (Pi.single 0 1)
  have hs : v.2 = 0 := by funext i; fin_cases i <;> rfl
  exact Prod.ext (by rfl) (show sph.frame p.2 *ᵥ v.2 = 0 from by rw [hs, Matrix.mulVec_zero])

private lemma dir_frame (n : sph 2) (v : V 2) :
    fderiv ℝ dir n.val (sph.frame n *ᵥ v) = sph.frame n *ᵥ v := by
  have hd : CdAt (flat 3) (flat 3) 1 dir (sph.incl n) :=
    (cdAt_iff_contDiffAt (flat 3) (flat 3)).mpr (contDiffAt_dir (ne_of_unit (unit_val n)))
  have he : dir ∘ sph.incl (n := 2) = sph.incl := funext fun m => dir_eq (unit_val m)
  change fderiv ℝ dir (sph.incl n) (sph.frame n *ᵥ v) = _
  rw [← jac_flat_mulVec, Matrix.mulVec_mulVec, sph.frame, ← jac_comp n hd (sph.cd_incl 1 n), he]

lemma target_proj (p : ℝ × sph 2) (v w : V 3) :
    target (proj p).2 (diffProj p v).2 (diffProj p w).2 =
      bil (sph.round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2 := by
  rw [target, proj, diffProj, diffProj, dir_frame, dir_frame, bil, sph.round,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (sph.frame p.2).transpose,
    Matrix.vecMul_transpose]

/-- Recover the coordinate-time label parameter, including normalized sphere value. -/
def decode (g : V 4 → Mat 4 4) (z : V 4) : Param :=
  (z 0, unlabel g (fly g (z 0) 0 (ang z)))

namespace Markable

variable {g : V 4 → Mat 4 4} (h : Markable g)

def lab : sph 2 ≃ₜ sph 2 where
  toFun n := ⟨label g n.val, rad_eq_one.mp
    ((h.label_rad (ne_of_unit (unit_val n))).trans (unit_val n))⟩
  invFun n := ⟨unlabel g n.val, rad_eq_one.mp
    ((h.unlabel_rad (ne_of_unit (unit_val n))).trans (unit_val n))⟩
  left_inv n := Subtype.ext (h.unlabel_label (ne_of_unit (unit_val n)))
  right_inv n := Subtype.ext (h.label_unlabel (ne_of_unit (unit_val n)))
  continuous_toFun := (continuous_iff_continuousAt.mpr fun n : sph 2 =>
    (h.label_lim (ne_of_unit (unit_val n))).contDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt).subtype_mk _
  continuous_invFun := (continuous_iff_continuousAt.mpr fun n : sph 2 =>
    (h.unlabel_lim (ne_of_unit (unit_val n))).contDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt).subtype_mk _

def stamps (R : ℝ) : Stamps where
  e := reach g R ∘ proj
  scale := scale g ∘ decode g
  lab := h.lab
  tau n := tau g R n.val

variable {z : V 4}
include h

lemma decode_unit (hz : x z = 0) : rad (decode g z).2 = 1 := by
  have hu := rad_ang (hz.trans_lt zero_lt_two)
  exact (h.unlabel_rad (fly_ne (ne_of_unit hu))).trans (fly_unit hu)

lemma decode_cd (hz : x z = 0) : ContDiffAt ℝ 3 (decode g) z := by
  have hx := hz.trans_lt zero_lt_two
  have hn := ne_of_unit (rad_ang hx)
  have ht : ContDiffAt ℝ 3 (fun w : V 4 => w 0) z := (contDiff_apply ℝ _ 0).contDiffAt
  have hf : ContDiffAt ℝ 3 (fun w => fly g (w 0) 0 (ang w)) z :=
    ((h.fly_c (mem_univ (z 0)) (mem_univ 0) hn).of_le (by decide)).comp
      (f := fun w => (w 0, (0:ℝ), ang w)) z (ht.prodMk (contDiffAt_const.prodMk (contDiffAt_ang hx)))
  exact ht.prodMk ((h.unlabel_lim (fly_ne hn)).contDiffAt.comp (g := unlabel g) z hf)

lemma decode_mark (p : Param) (hp : rad p.2 = 1) : decode g (mark g p) = p := by
  have hl := ne_of_unit hp
  rw [decode, mark, toFace_zero, ang_toFace (h.label_ne hl), h.fly_back (mem_univ _) (mem_univ _),
    dir_eq ((h.label_rad hl).trans hp), h.unlabel_label hl]

lemma mark_decode (hz : x z = 0) : mark g (decode g z) = z := by
  have hu := rad_ang (hz.trans_lt zero_lt_two)
  rw [mark, decode, h.label_unlabel (fly_ne (ne_of_unit hu)), toFace,
    dir_eq (fly_unit hu), h.fly_back (mem_univ _) (mem_univ _), ← hz, polar, sub_x_smul_ang, tx_sp]

lemma decode_e (R : ℝ) (p : ℝ × sph 2) :
    decode g ((h.stamps R).e p) = retime g R (proj p) :=
  h.decode_mark _ (unit_val p.2)

lemma scale_e (R : ℝ) (p : ℝ × sph 2) :
    (h.stamps R).scale ((h.stamps R).e p) = scale g (retime g R (proj p)) :=
  congrArg (scale g) (h.decode_e R p)

lemma x_e (R : ℝ) (p : ℝ × sph 2) : x ((h.stamps R).e p) = 0 :=
  h.mark_face (p := retime g R (proj p)) (proj_ne p)

variable {R : ℝ} (hR : 0 < R)
include hR

lemma mem_range_e (hz : x z = 0) : z ∈ range (h.stamps R).e := by
  let q := decode g z
  let p : ℝ × sph 2 := (clock g R q, ⟨q.2, rad_eq_one.mp (h.decode_unit hz)⟩)
  have he : retime g R (proj p) = q := Prod.ext (h.tau_clock hR (ne_of_unit (h.decode_unit hz))) rfl
  exact ⟨p, (congrArg (mark g) he).trans (h.mark_decode hz)⟩

private lemma cd_reach (p : ℝ × sph 2) :
    CdAt Ambient (flat 4) 1 (reach g R) (proj p) :=
  (cdAt_iff_contDiffAt Ambient (flat 4)).mpr ((h.reach_cd hR (proj_ne p)).of_le (by decide))

lemma cd_e : Cd Domain (flat 4) 1 (h.stamps R).e :=
  fun p => (h.cd_reach hR p).comp p (cd_proj p)

lemma diff_e (p : ℝ × sph 2) (v : V 3) :
    jac Domain (flat 4) (h.stamps R).e p *ᵥ v = fderiv ℝ (reach g R) (proj p) (diffProj p v) := by
  rw [show (h.stamps R).e = reach g R ∘ proj from rfl,
    jac_comp (M := Domain) p (h.cd_reach hR p) (cd_proj p), ← Matrix.mulVec_mulVec, jac_mulVec,
    proj_diff, linChart_flat]

lemma emb_e : IsEmbedding (h.stamps R).e := by
  let S := {z | x z = 0}
  let f (p : ℝ × sph 2) : S := ⟨(h.stamps R).e p, h.x_e R p⟩
  let j (z : V 4) : Param := (clock g R (decode g z), (decode g z).2)
  have hc : Continuous f := (h.cd_e hR).continuous.subtype_mk _
  have hj : Continuous (S.domRestrict j) := by
    apply ContinuousOn.domRestrict
    intro z hz
    have hd := (h.decode_cd hz).continuousAt
    exact (((h.clock_cd R (ne_of_unit (h.decode_unit hz))).continuousAt.comp hd).prodMk
      hd.snd).continuousWithinAt
  refine IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hc hj ?_)
  have he : S.domRestrict j ∘ f = proj := by
    funext p
    change (clock g R (decode g ((h.stamps R).e p)), (decode g ((h.stamps R).e p)).2) = _
    rw [h.decode_e R p]
    exact Prod.ext (h.clock_tau hR (proj_ne p) _) rfl
  rw [he]
  exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal

end Markable

private lemma collar_normal (R : ℝ) (m : Lor (flat 4)) (z : V 4) :
    (Stamps.collar R m).normal z = R⁻¹ • normal m.mat z := by
  have hj : jac (flat 4) line (fun w => x w / R) z 0 = R⁻¹ • covX z := by
    rw [show (fun w => x w / R) = R⁻¹ • x from
      funext fun w => (div_eq_mul_inv _ _).trans (mul_comm ..)]
    funext i
    have e := jac_mulVec (flat 4) line (f := R⁻¹ • x) (x := z) (Pi.single i 1)
    rw [Matrix.mulVec_single_one, linChart_line, fderiv_const_smul_field] at e
    exact congrFun e 0
  change (m.mat z)⁻¹ *ᵥ jac (flat 4) line (fun w => x w / R) z 0 = _
  rw [hj, Matrix.mulVec_smul]
  rfl

lemma Markable.valid {R : ℝ} {m : Lor (flat 4)} (h : Markable m.mat) (hR : 0 < R) :
    (h.stamps R).Valid R m where
  coord _ := rfl
  zero n := h.tau_zero hR (ne_of_unit (unit_val n))
  rest_rate ε he := by
    filter_upwards [h.clock_late R ε he] with t ht n
    change |(tau m.mat R n.val).symm t / t - R| ≤ ε
    rw [h.tau_spec hR (ne_of_unit (unit_val n))]
    exact ht _ (unit_val n)
  rest_angle ε he := by
    filter_upwards [h.mark_late ε he] with t ht n
    let e := tau m.mat R n.val
    change ‖ang (mark m.mat (e (e.symm t), n.val)) - _‖ ≤ _
    rw [OrderIso.apply_symm_apply]
    exact ht _ (unit_val n)
  frame := by
    have hu : (h.stamps R).bondi.dom = univ := eq_univ_of_forall (fun p => WithTop.coe_lt_top p.1)
    refine {
      isOpen := by rw [hu]; exact isOpen_univ
      image := ?_
      emb := (h.emb_e hR).comp IsEmbedding.subtypeVal
      cd := fun p _ => (h.cd_e hR p).cdWithinAt
      scale_pos := fun p _ => ?_
      scale_cd := fun z hz => ?_
      round := fun p _ v w => ?_
      normalization := fun p _ => ?_
    }
    · rw [hu, image_univ]
      exact Subset.antisymm (by rintro _ ⟨p, rfl⟩; exact ⟨h.x_e R p, id⟩)
        (fun _ hz => h.mem_range_e hR hz.1)
    · exact (h.scale_pos (p := retime m.mat R (proj p)) (proj_ne p)).trans_eq (h.scale_e R p).symm
    · exact ((cdAt_iff_contDiffAt (flat 4) line).mpr
        ((h.scale_cd (ne_of_unit (h.decode_unit hz.1))).comp z
          ((h.decode_cd hz.1).of_le (by decide)))).cdWithinAt
    · simp only [Stamps.bondi, Stamps.collar]
      rw [h.scale_e, h.diff_e hR, h.diff_e hR]
      exact (h.reach_round hR (proj_ne p) _ _).trans (target_proj p v w)
    · rw [collar_normal]
      simp only [Stamps.bondi]
      rw [h.scale_e, ← Matrix.mulVec_single_one, h.diff_e hR, diffProj_first]
      exact h.reach_normal hR (proj_ne p)

lemma stampable_of_markable {g : V 4 → Mat 4 4} (h : Markable g)
    (hs : ∀ z, x z = 0 → ∀ᶠ w in 𝓝 z, Lorentz (g w)) :
    Stampable g where
  air := h.toAir
  signature := hs
  stamps m hR he := by subst g; exact ⟨_, h.valid hR⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
