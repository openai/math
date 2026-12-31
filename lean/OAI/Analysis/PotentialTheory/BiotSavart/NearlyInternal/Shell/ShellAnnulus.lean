module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellDefs
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.JetScale


open OAI.Analysis.AsymptoticField AnalyticDisc
open SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

noncomputable section

namespace BiotSavart.NearlyInternal.Shell

open Set Filter Metric Function
open scoped FastCol Topology

variable [Scale]

section

def C : 𝓡 := fixed ((4 * Real.pi)⁻¹)

theorem formula (h) (x) :
    cFar h x = C * (clen x)⁻¹ * mask h x := by
  rw [cFar]
  by_cases hx : x = 0
  · simp [hx, mask, cstep_zero_of_nonpos (show (-1 : 𝓡) ≤ 0 by simp)]
  have hx' : VRep (fun i => WithLp.toLp 2 (reprSeq x i)) x := represents_reprSeq x
  have hr := (represents_fixed ((4 * Real.pi)⁻¹)).mul (hx'.clen.inv (clen_pos.mpr hx).ne')
  have hr' : Represents (fun i => newtonKernel 0 (WithLp.toLp 2 (reprSeq x i))) (C * (clen x)⁻¹) := by
    simpa [newtonKernel, mul_comm, C] using hr
  exact congrArg (· * mask h x) ((DCol.represents_lift hr'.dc_poly).eq hr')

public theorem formula_cFar (h) (x) :
    cFar h x = fixed ((4 * Real.pi)⁻¹) * (clen x)⁻¹ * cstep ((x ⬝ᵥ x) / h ^ 2 - 1) :=
  formula h x

public theorem cFar_radial (h) {x y} (he : x ⬝ᵥ x = y ⬝ᵥ y) : cFar h x = cFar h y := by
  rw [formula, formula, mask, mask, clen, clen, he]

abbrev U : Set (𝓡 × AsymptoticVector3) := Ioi 0 ×ˢ univ
abbrev F (p : 𝓡 × AsymptoticVector3) := cFar p.1 p.2
abbrev A (p : 𝓡 × AsymptoticVector3) := cAnn p.1 p.2
def rat (p : 𝓡 × AsymptoticVector3) := (p.2 ⬝ᵥ p.2) / p.1 ^ 2

theorem op : IsOpen U := isOpen_Ioi.prod isOpen_univ

theorem reg_rat : RegularOn rat U :=
  (RegularOn.id.snd.dot RegularOn.id.snd).div (RegularOn.id.fst.pow _)
    (fun _ hp => (pow_pos hp.1 _).ne')

theorem reg_mask' : RegularOn (fun p => mask p.1 p.2) U :=
  (reg_rat.sub (RegularOn.const _)).cstep

variable {r : 𝓡}

theorem regular_mask (hr : 0 < r) : Regular (mask r) := reg_mask'.holdLeft hr

theorem reg_far : RegularOn F U := by
  refine regularOn_split op.uniqueDiffOn reg_rat.ni reg_rat.ni.continuousOn one_pos ?_ ?_
  · refine (RegularOn.const 0).congr fun p hp => ?_
    change cFar _ _ = 0
    rw [cFar, mask, cstep_zero_of_nonpos, mul_zero]
    exact sub_nonpos.mpr (show rat p < 1 from hp.2).le
  · have hn : ∀ p ∈ U ∩ rat ⁻¹' Ioi 0, p.2 ≠ 0 := by
      intro p hp he
      simpa [rat, he] using (show 0 < rat p from hp.2)
    exact (((RegularOn.const C).mul ((RegularOn.id.snd.clen hn).inv
      (fun p hp => (clen_pos.mpr (hn p hp)).ne'))).mul
      (reg_mask'.mono inter_subset_left)).congr fun _ _ => formula _ _

theorem ann_eq {p} (hp : p ∈ U) :
    A p = -p.1 * dirDerivWithin univ (1, 0) F p := by
  rw [A, cAnn, deriv_as_dirDerivWithin, ← (reg_far.regAt (op.mem_nhds hp)).dirDerivWithin_left 1]

theorem reg_ann : RegularOn A U :=
  (RegularOn.id.fst.neg.mul (reg_far.cds_univ op [(1, 0)])).congr fun _ hp => ann_eq hp

public theorem regularOn_cds_cFar (vs) :
    RegularOn (fun p => cds univ vs (cFar p.1) p.2) (Ioi 0 ×ˢ univ) :=
  reg_far.sliceCds_right_prod isOpen_univ vs

public theorem regular_cFar {h} (hh : 0 < h) : Regular (cFar h) := reg_far.holdLeft hh

public theorem regular_cAnn {r} (hr : 0 < r) : Regular (cAnn r) := reg_ann.holdLeft hr

variable {x : AsymptoticVector3}

theorem mask_before (hr : 0 < r) (hx : clen x ≤ r) : mask r x = 0 := by
  apply cstep_zero_of_nonpos
  rw [sub_nonpos, div_le_one (pow_pos hr _), ← sq_clen]
  exact pow_le_pow_left₀ (clen_nonneg _) hx _

theorem mask_after (hr : 0 < r) (hx : 2 * r ≤ clen x) : mask r x = 1 := by
  apply cstep_one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos hr _), ← sq_clen]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx _)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

public theorem cFar_before (hr : 0 < r) (hx : clen x ≤ r) : cFar r x = 0 := by
  rw [cFar, mask_before hr hx, mul_zero]

public theorem cFar_after (hr : 0 < r) (hx : 2 * r ≤ clen x) :
    cFar r x = fixed ((4 * Real.pi)⁻¹) * (clen x)⁻¹ := by
  rw [formula, mask_after hr hx, mul_one]
  rfl

theorem mask_zero (hr : 0 < r) (hx : ‖x‖ < ‖r‖) : mask r x = 0 :=
  mask_before hr (col_lt hr.le (by rwa [norm_clen])).le

theorem mask_one (hr : 0 < r) (hx : ‖r‖ < ‖x‖) : mask r x = 1 :=
  mask_after hr (col_lt (clen_nonneg _) (by rwa [norm_mul, norm_ofNat_col, one_mul, norm_clen])).le

theorem mask_tail_bound (r) (x) : ‖1 - mask r x‖ ≤ 1 := by
  unfold mask
  rw [← cstep_one_sub]
  exact (cjet_cstep _).norm

theorem ann_zero (hr : 0 < r) (hx : ‖x‖ ≠ ‖r‖) : cAnn r x = 0 := by
  suffices he : (fun t => cFar t x) =ᶠ[𝓝 r] fun _ => cFar r x by
    rw [cAnn, he.deriv_eq, deriv_const, mul_zero]
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [lt_mem_nhds hr, (continuous_norm.tendsto r) (lt_mem_nhds h)] with t ht h'
    rw [cFar, cFar, mask_zero ht h', mask_zero hr h]
  · filter_upwards [lt_mem_nhds hr, (continuous_norm.tendsto r) (gt_mem_nhds h)] with t ht h'
    rw [cFar, cFar, mask_one ht h', mask_one hr h]

public theorem cds_cAnn_zero (vs) {r : 𝓡} (hr : 0 < r) {x} (hx : ‖x‖ ≠ ‖r‖) :
    cds univ vs (cAnn r) x = 0 := by
  apply cds_zero_near
  filter_upwards [(continuous_norm.tendsto x) (compl_singleton_mem_nhds hx)] with y hy
  exact ann_zero hr hy

abbrev Plane (r : 𝓡) : Set (𝓡 × AsymptoticVector3) := {v | ‖v‖ ≤ ‖r‖}

theorem plane (r : 𝓡) : MapsTo (fun v => (0, v)) {v | ‖v‖ ≤ ‖r‖} (Plane r) :=
  fun v hv => show max ‖(0 : 𝓡)‖ ‖v‖ ≤ ‖r‖ from max_le (by simp) hv

/-- First the far kernel, then pay for one radius derivative. -/
theorem jets (hr : 0 < r) (he : ‖x‖ = ‖r‖) :
    JetBound (Plane r) F (r, x) ‖r‖⁻¹ ∧ JetBound (Plane r) A (r, x) ‖r‖⁻¹ := by
  have hp := norm_pos_iff.mpr hr.ne'
  have hx : x ≠ 0 := norm_pos_iff.mp (he.symm ▸ hp)
  let P := Plane r
  have ji : JetBound P (fun p => p) (r, x) ‖r‖ :=
    JetBound.id (max_le le_rfl he.le) (fun _ h => h)
  have jr : JetBound P rat (r, x) 1 := by
    refine ((ji.snd.dot ji.snd).div (ji.fst.pow 2) (pow_ne_zero _ hr.ne')
      (by simp)).mono ?_
    rw [← sq, div_self (pow_pos hp 2).ne']
  have jm : JetBound P (fun p => mask p.1 p.2) (r, x) 1 :=
    (cjet_cstep _).comp_ball ((jr.sub (JetBound.const 1)).mono (by simp))
  have jf : JetBound P F (r, x) ‖r‖⁻¹ := by
    have jn := (ji.snd.clen hx he.ge).inv (clen_pos.mpr hx).ne' (by simpa using he.ge)
    refine ((((JetBound.const C).mul jn).mul jm).congr
      (Eventually.of_forall fun _ => formula _ _)).mono ?_
    rw [mul_one]
    exact mul_le_of_le_one_left (by positivity) (norm_fixed_le _)
  refine ⟨jf, ?_⟩
  have hv : r • ((1, 0) : 𝓡 × AsymptoticVector3) ∈ P := by
    change ‖r • _‖ ≤ ‖r‖
    simp [Prod.norm_def]
  refine ((ji.fst.neg.mul (jf.dirDerivWithin_of_smul_mem hr.ne' hv)).mono ?_).congr ?_
  · rw [mul_div_cancel₀ _ hp.ne']
  · filter_upwards [op.mem_nhds (show (r, x) ∈ U from ⟨hr, trivial⟩)] with p hp
    exact ann_eq hp

public theorem cjet_cFar (hr : 0 < r) (hx : ‖x‖ ≤ ‖r‖) :
    JetBound {v | ‖v‖ ≤ ‖r‖} (cFar r) x ‖r‖⁻¹ := by
  rcases hx.eq_or_lt with e | h
  · exact (jets hr e).1.right (plane r)
  refine ((JetBound.const 0).mono (by simp)).congr ?_
  filter_upwards [(continuous_norm.tendsto x) (gt_mem_nhds h)] with y hy
  rw [cFar, mask_zero hr hy, mul_zero]

theorem jetNorm_ann (hr : 0 < r) (x) :
    JetBound {v | ‖v‖ ≤ ‖r‖} A (r, x) ‖r‖⁻¹ := by
  by_cases he : ‖x‖ = ‖r‖
  · exact (jets hr he).2
  refine ((JetBound.const 0).mono (by simp)).congr ?_
  filter_upwards [op.mem_nhds (show (r, x) ∈ U from ⟨hr, trivial⟩),
    (isOpen_ne_fun continuous_snd.norm continuous_fst.norm).mem_nhds he] with p hp h
  exact ann_zero hp.1 h

public theorem cjet_cds_cAnn (hr : 0 < r) (vs : List AsymptoticVector3)
    (hvs : ∀ v ∈ vs, ‖v‖ ≤ 1) (x) :
    JetBound {v | ‖v‖ ≤ ‖r‖} (cds univ vs (cAnn r)) x (‖r‖ ^ (vs.length + 1))⁻¹ := by
  rw [pow_succ', mul_inv, ← div_eq_mul_inv]
  refine ((jetNorm_ann hr x).right (plane r)).cds_of_smul_mem hr.ne' vs fun v hv => ?_
  change ‖r • v‖ ≤ ‖r‖
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hvs v hv)

/-- Analytic continuation along discs of motions whose size relative to
the annular radius is controlled. No bound on the center itself. -/
public theorem disc_cds_cAnn (vs) {r : 𝓡 → 𝓡} (dr : Disc r)
    (hr : ∀ z, ‖z‖ < 1 → 0 < r z) (br : ∀ z, ‖z‖ < 1 → ‖r z‖ ≤ ‖r 0‖)
    {x : 𝓡 → AsymptoticVector3} (dx : Disc x)
    (bx : ∀ z, ‖z‖ < 1 → ‖x z - x 0‖ ≤ max ‖r 0‖ ‖x 0‖) :
    Disc (fun z => cds univ vs (cAnn (r z)) (x z)) := by
  have h0 := hr 0 (by simp)
  have hp := norm_pos_iff.mpr h0.ne'
  -- If initially beyond the sharp sphere, stays beyond it.
  rcases lt_or_ge ‖r 0‖ ‖x 0‖ with h | h
  · rw [max_eq_right h.le] at bx
    refine (Disc.const 0).congr fun z hz => (cds_cAnn_zero vs (hr z hz) ?_).symm
    have he := um_eq_of_near ((dx.norm_sub_center bx hz).trans_lt
      (mul_lt_of_lt_one_left (hp.trans h) hz))
    rw [he]
    exact ((br z hz).trans_lt h).ne'
  rw [max_eq_left h] at bx
  -- Otherwise we have uniform jets on a ball big enough to
  -- apply the analytic composition theorem.
  have g z hz := regular_cAnn (hr z hz)
  refine (Disc.cds_univ isOpen_univ
    (fun z hz => (g z hz).after ((RegularOn.const (x z)).add RegularOn.id))
    ?_ vs (mem_univ 0)).congr ?_
  case refine_2 =>
    intro z hz
    rw [(g z hz).atPoint.cdr.cds_after_const_add, add_zero]
  intro a _
  let S := ball (r 0, x 0 + a) ‖r 0‖
  have hs y (hy : y ∈ S) : y ∈ U ∧ ‖y.1‖ = ‖r 0‖ := by
    rw [mem_ball, dist_eq_norm, Prod.norm_def] at hy
    have hlt : ‖y.1 - r 0‖ < ‖r 0‖ := (le_max_left _ _).trans_lt hy
    have := col_lt h0.le (show ‖r 0 - y.1‖ < ‖r 0‖ by rwa [norm_sub_rev])
    exact ⟨⟨by simpa using this, trivial⟩, um_eq_of_near hlt⟩
  refine (dr.prodMk (dx.add (Disc.const a))).compose_cjet hp ?_
    (reg_ann.mono (fun y hy => (hs y hy).1)) (A := ‖r 0‖⁻¹) ?_
  · intro z hz
    refine max_le (um_sub (br z hz) le_rfl) ?_
    simpa using bx z hz
  · intro y hy
    rw [← (hs y hy).2]
    exact jetNorm_ann (hs y hy).1.1 y.2

end

/-! ## Regularity of far parts

Before taking limits in the shell method, everything is a convolution
with a regular kernel. We can differentiate on either side.
-/

def con (k f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :=
  spaceIntegral (fun y => k (x - y) * f y)

section

variable {k f : AsymptoticVector3 → 𝓡} (hk : Regular k) (hf : Regular f) (hc : BoundedSupport f)

theorem integrable (nk : NearlyInternal k) (nf : NearlyInternal f)
    (cf : BoundedSupport f) (x : AsymptoticVector3) :
    Spaceable (fun y => k (x - y) * f y) :=
  Spaceable.smul_left ⟨nf, cf⟩ (nk.after ((NearlyInternalOn.const x).sub NearlyInternalOn.id))

include hk in
theorem shift (a b) (x) (vs) :
    cds univ vs (fun z => b * k (z + a)) x = b * cds univ vs k (x + a) := by
  rw [(hk.after (RegularOn.id.add (RegularOn.const a))).atPoint.cdr.cds_const_mul]
  simp only [add_comm _ a]
  rw [CDR.cds_after_const_add a hk.atPoint.cdr]

theorem uniform {P : Type} {S : Set P} {f : P × AsymptoticVector3 → 𝓡} (h : UniformSupportOn f S)
    (g : P × AsymptoticVector3 → 𝓡) :
    UniformSupportOn (fun p => g p * f p) S := by
  obtain ⟨R, h⟩ := h
  exact ⟨R, fun x hx y hy => by simp [h x hx y hy]⟩

include hc in
theorem uniform' {P : Type} {S : Set P} (g : P × AsymptoticVector3 → 𝓡) :
    UniformSupportOn (fun p => g p * f p.2) S := by
  obtain ⟨R, h⟩ := hc
  exact uniform ⟨R, fun _ _ => h⟩ g

include hk hf hc

theorem cds_con_left :
    Regular (con k f) ∧ ∀ vs, cds univ vs (con k f) = con (cds univ vs k) f := by
  have hi : RegularOn (fun p => k (p.1 - p.2) * f p.2) (univ ×ˢ univ) :=
    (hk.after (RegularOn.id.fst.sub RegularOn.id.snd)).mul (hf.after RegularOn.id.snd)
  constructor
  · exact RegOn.spaceIntegral_open hi (uniform' hc _) isOpen_univ
  intro vs
  funext x
  refine (RegOn.cds_spaceIntegral_open hi (uniform' hc _) isOpen_univ (mem_univ x) vs).trans ?_
  refine congrArg spaceIntegral (funext fun y => ?_)
  simp only [sub_eq_add_neg, mul_comm _ (f y)]
  exact shift hk ..

theorem swap :
    con k f = fun x => spaceIntegral (fun y => k (-y) * f (x + y)) := by
  funext x
  simpa [con] using (spaceIntegral_translate (integrable hk.ni hf.ni hc x) x).symm

theorem cds_con_right (vs) : cds univ vs (con k f) = con k (cds univ vs f) := by
  funext x
  obtain ⟨B, hB⟩ := exists_gt ‖x‖
  have hi : RegularOn (fun p => k (-p.2) * f (p.1 + p.2)) (ball 0 B ×ˢ univ) :=
    (hk.after RegularOn.id.snd.neg).mul (hf.after (RegularOn.id.fst.add RegularOn.id.snd))
  have hs : UniformSupportOn (fun p => f (p.1 + p.2)) (ball 0 B) := by
    simpa only [add_comm] using hc.translateUniform B
  rw [swap hk hf hc, swap hk (hf.cds uniqueDiffOn_univ _) (hc.cds _)]
  refine (RegOn.cds_spaceIntegral_open hi (uniform hs _) isOpen_ball
    (mem_ball_zero_iff.mpr hB) vs).trans <| congrArg spaceIntegral (funext fun y => ?_)
  exact shift hf ..

end

theorem der {r} (hr : 0 < r) {f} (hf : Regular f) (hc : BoundedSupport f) (x) :
    deriv (fun t => cLo t f x) r = - con (cAnn r) f x / r := by
  have h : RegularOn (fun p => cFar p.1 p.2) U := reg_far
  have hk := h.comp (S := Ioi 0 ×ˢ univ) (f := fun p => (p.1, x - p.2))
    (RegularOn.id.fst.prod ((RegularOn.const x).sub RegularOn.id.snd)) (fun _ hp => ⟨hp.1, trivial⟩)
  dsimp only at hk
  have he := RegOn.cds_spaceIntegral_open (hk.mul (hf.after RegularOn.id.snd))
    (f := fun t y => cFar t (x - y) * f y)
    (uniform' hc _) isOpen_Ioi hr [1]
  simp only [cds_singleton, ← deriv_as_dirDerivWithin] at he
  rw [neg_div, div_eq_inv_mul, ← neg_mul]
  unfold con cLo
  rw [← smul_eq_mul, ← spaceIntegral_smul (integrable (regular_cAnn hr).ni hf.ni hc x)]
  rw [he]
  refine congrArg spaceIntegral (funext fun y => ?_)
  rw [smul_eq_mul]
  rw [deriv_mul_const (((hk.holdRight (mem_univ y)).regAt (lt_mem_nhds hr)).diff),
    cAnn, mul_assoc, ← inv_neg, inv_mul_cancel_left₀ (neg_ne_zero.mpr hr.ne')]

public theorem cds_cLo_eq {r} (hr : 0 < r) {f} (hf : Regular f) (hc : BoundedSupport f) (vs) (x) :
    cds univ vs (cLo r f) x =
      spaceIntegral (fun y => cds univ vs (cFar r) (x - y) * f y) :=
  congrFun ((cds_con_left (regular_cFar hr) hf hc).2 vs) x

public theorem cds_cLo {r} (hr : 0 < r) {f} (hf : Regular f) (hc : BoundedSupport f) (vs) :
    cds univ vs (cLo r f) = cLo r (cds univ vs f) :=
  cds_con_right (regular_cFar hr) hf hc vs

public theorem deriv_cds_cLo {r} (hr : 0 < r) {f} (hf : Regular f) (hc : BoundedSupport f) (vs) (x) :
    deriv (fun t => cds univ vs (cLo t f) x) r = -cShell vs f x r / r := by
  have he : (fun t => cds univ vs (cLo t f) x) =ᶠ[𝓝 r] (fun t => cLo t (cds univ vs f) x) :=
    (lt_mem_nhds hr).mono fun _ ht => congrFun (cds_cLo ht hf hc vs) x
  rw [he.deriv_eq, der hr (hf.cds uniqueDiffOn_univ _) (hc.cds _),
    ← cds_con_right (regular_cAnn hr) hf hc, (cds_con_left (regular_cAnn hr) hf hc).2 vs]
  rfl

section

variable {P : Type} {P₀} [Model P P₀] {S : Set P}
  {h : P → 𝓡} {f : P × AsymptoticVector3 → 𝓡} {x : P → AsymptoticVector3}

public theorem niOn_cds_cLo (rh : NearlyInternalOn h S) (hh : ∀ p ∈ S, 0 < h p)
    (hf : NearlyInternalOn f (S ×ˢ univ)) (hr : ∀ p ∈ S, Regular (fun y => f (p, y)))
    (hc : UniformSupportOn f S) (hx : NearlyInternalOn x S) (vs) :
    NearlyInternalOn (fun p => cds univ vs (cLo (h p) (fun y => f (p, y))) (x p)) S := by
  have hk := (regularOn_cds_cFar vs).ni.comp
    ((rh.liftLeft (t := univ)).prod (hx.liftLeft.sub NearlyInternalOn.id.snd))
    (fun _ h => ⟨hh _ h.1, trivial⟩)
  dsimp only at hk
  have := NearlyInternalOn.spaceIntegral (hk.mul hf)
    (f := fun p y => cds univ vs (cFar (h p)) (x p - y) * f (p, y)) (uniform hc _)
  exact this.congr fun p hp => cds_cLo_eq (hh _ hp) (hr _ hp) (hc.slice hp) vs (x p)

public theorem regularOn_cds_cLo [NormedAddCommGroup P] [NormedSpace 𝓡 P]
    [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]
    (hs : StarLocal S) (hu : UniqueDiffOn 𝓡 S)
    (rh : RegularOn h S) (hh : ∀ p ∈ S, 0 < h p)
    (hf : RegularOn f (S ×ˢ univ))
    (hc : UniformSupportOn f S) (hx : RegularOn x S) (vs) :
    RegularOn (fun p => cds univ vs (cLo (h p) (fun y => f (p, y))) (x p)) S := by
  have hk := (regularOn_cds_cFar vs).comp
    ((rh.liftLeft (T := univ)).prod (hx.liftLeft.sub RegularOn.id.snd))
    (fun _ h => ⟨hh _ h.1, trivial⟩)
  dsimp only at hk
  have := RegOn.spaceIntegral (hk.mul hf)
    (f := fun p y => cds univ vs (cFar (h p)) (x p - y) * f (p, y)) (uniform hc _) hs hu
  exact this.congr fun p hp => cds_cLo_eq (hh _ hp) (hf.holdLeft hp) (hc.slice hp) vs (x p)

end

public theorem regular_cLo {r} (hr : 0 < r) {f} (hf : Regular f) (hc : BoundedSupport f) :
    Regular (cLo r f) := (cds_con_left (regular_cFar hr) hf hc).1

/-! ## Limits, estimates and disc analyticity -/

variable [ColKernelTheory]

section

variable {f : AsymptoticVector3 → 𝓡} (hf : Regular f) (hc : BoundedSupport f)
variable (vs : List AsymptoticVector3) (x : AsymptoticVector3)

include hf hc

theorem lo_zero : Tendsto (fun r => cLo r f x) (𝓝[>] 0) (𝓝 (cNewton f x)) := by
  obtain ⟨B, _, b⟩ := hc.spatial_bound hf.ni
  have lim : Tendsto (fun r : 𝓡 => ‖r‖ ^ 2 * B) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun r : 𝓡 => ‖r‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : 𝓡)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using (a.pow 2).mul_const B
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  -- Far evaluation is Newton applied to a cut source missing x.
  let g y := mask r (x - y) * f y
  have hg : Regular g := ((regular_mask hr).after ((RegularOn.const x).sub RegularOn.id)).mul hf
  have cg : BoundedSupport g := hc.mul_left _
  have hp := norm_pos_iff.mpr hr.ne'
  have hx : x ∉ tsupport g := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [ball_mem_nhds x hp] with y hy
    rw [mem_ball, dist_comm, dist_eq_norm] at hy
    simp [g, mask_zero hr hy]
  have he : cNewton g x = cLo r f x := by
    have he := newtonianPotential_isCKernel.conv_off (by norm_num) hg.ni cg hx
    simpa only [cNewton, g, cLo, cFar, mul_assoc, smul_eq_mul] using he
  -- Bound difference with the full Newtonian potential by global source bound.
  have hs : support (f - g) ⊆ closedBall x ‖r‖ := by
    intro y hy
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    by_contra! h
    exact hy (by simp [g, mask_one hr h])
  rw [norm_sub_rev, ← he, ← Pi.sub_apply, ← cNewton_op.sub hf hg hc cg]
  rw [← Real.rpow_two]
  apply cNewton_op.norm (hf.sub hg) hp hs _ x (.inr rfl)
  intro y
  change ‖f y - mask r (x - y) * f y‖ ≤ B
  rw [← one_sub_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mask_tail_bound ..)).trans (b y)

public theorem low_small : Tendsto (fun r => cds univ vs (cLo r f) x)
    (𝓝[>] 0) (𝓝 (cds univ vs (cNewton f) x)) := by
  rw [cNewton_op.cds hf hc]
  refine (lo_zero (hf.cds uniqueDiffOn_univ _) (hc.cds vs) x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [cds_cLo hr hf hc]

omit [ColKernelTheory] in
theorem low_large : Tendsto (fun r => cds univ vs (cLo r f) x) atTop (𝓝 0) := by
  obtain ⟨R, h⟩ := hc.cds vs
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0, eventually_lt_norm (‖x‖ + R)] with r hr hr'
  rw [cds_cLo hr hf hc, cLo]
  have he (y) : cFar r (x - y) * cds univ vs f y = 0 := by
    rcases lt_or_ge R ‖y‖ with hy | hy
    · rw [h y hy, mul_zero]
    have hd := (norm_sub_le x y).trans_lt ((add_le_add le_rfl hy).trans_lt hr')
    rw [cFar, mask_zero hr hd, mul_zero, zero_mul]
  simp [he]

theorem high_eq {r} (hr : 0 < r) :
    cds univ vs (cHi r f) x = cds univ vs (cNewton f) x - cds univ vs (cLo r f) x :=
  (cNewton_op.reg hf hc).atPoint.cdr.cds_sub
    (regular_cLo hr hf hc).atPoint.cdr vs

omit [ColKernelTheory] in
theorem integral {a b h} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    NearlyInternalOn (fun t => cShell vs f x (t * h) / t) (uIcc a b) ∧
      intervalIntegral a b (fun t => cShell vs f x (t * h) / t) =
        cds univ vs (cLo (a * h) f) x - cds univ vs (cLo (b * h) f) x := by
  let L r := cds univ vs (cLo r f) x
  let F t := -L (t * h)
  have hl : RegularOn L (Ioi 0) := by
    obtain ⟨R, h⟩ := hc
    have := regularOn_cds_cLo (StarLocal.of_isOpen isOpen_Ioi) isOpen_Ioi.uniqueDiffOn
      RegularOn.id (fun _ hr => hr) (hf.after RegularOn.id.snd)
      ⟨R, fun _ _ => h⟩ (RegularOn.const x) vs
    exact this
  have rf : RegularOn F (Ioi 0) :=
    (hl.comp (RegularOn.id.mul (RegularOn.const h)) (fun _ ht => mul_pos ht hh)).neg
  have hs (t) (ht : 0 < t) : HasDerivAt F (cShell vs f x (t * h) / t) t := by
    have d := (hl.regAt (lt_mem_nhds (mul_pos ht hh))).diff.hasDerivAt
    rw [show deriv L (t * h) = _ from deriv_cds_cLo (mul_pos ht hh) hf hc vs x] at d
    have dm : HasDerivAt (· * h) h t := by simpa using (hasDerivAt_id' t).mul_const h
    have e := (d.comp t dm).neg
    rw [← div_div, div_mul_cancel₀ _ hh.ne', neg_div, neg_neg] at e
    exact e
  have sub : uIcc a b ⊆ Ioi 0 := fun _ ht => (lt_min ha hb).trans_le ht.1
  constructor
  · refine ((rf.cds_univ isOpen_Ioi [1]).ni.mono sub).congr fun t ht => ?_
    rw [cds_singleton, dirDerivWithin_univ]
    exact (hs t (sub ht)).deriv.symm
  · rw [intervalIntegral_eq_sub (rf.ni.mono sub) (fun t ht => (hs t (sub ht)).hasDerivWithinAt)]
    exact neg_sub_neg ..

end

omit [ColKernelTheory] in
public theorem norm_sub_cds_cLo {h k} (hh : 0 < h) (hk : h ≤ k)
    {f} (hf : Regular f) (hc : BoundedSupport f)
    {vs x B} (hn : ∀ r ∈ Icc h k, ‖cShell vs f x r‖ ≤ B) :
    ‖cds univ vs (cLo h f) x - cds univ vs (cLo k f) x‖ ≤ B := by
  obtain ⟨hi, he⟩ := integral hf hc vs x hh (hh.trans_le hk) one_pos
  simp only [mul_one] at hi he
  rw [← he]
  apply norm_intervalIntegral_le_of_center hi 0
  rw [uIcc_of_le hk]
  intro r hr
  rw [sub_zero, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hh.trans_le hr.1).ne')]
  exact hn r hr

omit [ColKernelTheory] in
public theorem norm_cds_cLo {h} (hh : 0 < h) {f} (hf : Regular f) (hc : BoundedSupport f)
    {vs x B} (hn : ∀ r ∈ Ici h, ‖cShell vs f x r‖ ≤ B) :
    ‖cds univ vs (cLo h f) x‖ ≤ B := by
  rw [← sub_zero (cds _ _ _ x)]
  refine le_of_tendsto (tendsto_const_nhds.sub (low_large hf hc vs x)).norm ?_
  filter_upwards [eventually_ge_atTop h] with b hb
  exact norm_sub_cds_cLo hh hb hf hc fun r hr => hn r hr.1

public theorem norm_cds_cHi {h} (hh : 0 < h) {f} (hf : Regular f) (hc : BoundedSupport f)
    {vs x B} (hn : ∀ r ∈ Ioc 0 h, ‖cShell vs f x r‖ ≤ B) :
    ‖cds univ vs (cHi h f) x‖ ≤ B := by
  rw [high_eq hf hc vs x hh]
  refine le_of_tendsto ((low_small hf hc vs x).sub tendsto_const_nhds).norm ?_
  filter_upwards [Ioc_mem_nhdsGT hh] with b hb
  exact norm_sub_cds_cLo hb.1 hb.2 hf hc fun r hr => hn r ⟨hb.1.trans_le hr.1, hr.2⟩

public theorem norm_cds_cNewton {f} (hf : Regular f) (hc : BoundedSupport f)
    {vs x B} (hn : ∀ r ∈ Ioi 0, ‖cShell vs f x r‖ ≤ B) :
    ‖cds univ vs (cNewton f) x‖ ≤ B := by
  refine le_of_tendsto (low_small hf hc vs x).norm ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  exact norm_cds_cLo ha hf hc fun r hr => hn r (ha.trans_le hr)

omit [ColKernelTheory] in
public theorem tendsto_mul_nhdsGT_zero {a : 𝓡} (ha : 0 < a) :
    Tendsto (· * a) (𝓝[>] 0) (𝓝[>] 0) := by
  simp only [mul_comm _ a, tendsto_iff_comap, comap_mulLeft_nhdsGT_zero ha, le_refl]

section

variable {h : 𝓡 → 𝓡} (hh : ∀ z, ‖z‖ < 1 → 0 < h z)
  {f : 𝓡 → AsymptoticVector3 → 𝓡} (hf : ∀ z, ‖z‖ < 1 → Regular (f z))
  (hc : ∀ z, ‖z‖ < 1 → BoundedSupport (f z))
  {vs : List AsymptoticVector3} {x : 𝓡 → AsymptoticVector3}

include hf hc hh

omit [ColKernelTheory] in
theorem analytic_band {a b : 𝓡} (ha : 0 < a) (hb : a ≤ b)
    (hd : ∀ t ∈ Icc a b, Disc (fun z => cShell vs (f z) (x z) (t * h z))) :
    Disc (fun z => cds univ vs (cLo (a * h z) (f z)) (x z) -
      cds univ vs (cLo (b * h z) (f z)) (x z)) := by
  have e z hz := integral (hf z hz) (hc z hz) vs (x z) ha (ha.trans_le hb) (hh z hz)
  refine (Disc.ci ?_ fun z hz => (e z hz).1).congr fun z hz => (e z hz).2
  rw [uIcc_of_le hb]
  intro t ht
  simp only [div_eq_mul_inv]
  exact (hd t ht).mul (Disc.const _)

omit [ColKernelTheory] in
public theorem disc_cds_cLo_via_shell
    (hd : ∀ t ∈ Ici 1, Disc (fun z => cShell vs (f z) (x z) (t * h z))) :
    Disc (fun z => cds univ vs (cLo (h z) (f z)) (x z)) := by
  have top : Tendsto (fun r : 𝓡 => r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  refine Disc.of_eventually_tendsto (l := 𝓝[>] (0 : 𝓡)) (f := fun r z =>
    cds univ vs (cLo (1 * h z) (f z)) (x z) -
    cds univ vs (cLo (r⁻¹ * h z) (f z)) (x z)) ?_ ?_
  · filter_upwards [top.eventually (eventually_ge_atTop 1)] with r hr
    exact analytic_band hh hf hc one_pos hr fun t ht => hd t ht.1
  · intro z hz
    rw [one_mul]
    nth_rw 2 [← sub_zero (cds univ vs (cLo (h z) (f z)) (x z))]
    exact tendsto_const_nhds.sub ((low_large (hf z hz) (hc z hz) vs (x z)).comp
      (top.atTop_mul_const (hh z hz)))

public theorem disc_cds_cHi_via_shell
    (hd : ∀ t ∈ Ioc 0 1, Disc (fun z => cShell vs (f z) (x z) (t * h z))) :
    Disc (fun z => cds univ vs (cHi (h z) (f z)) (x z)) := by
  refine Disc.of_eventually_tendsto (l := 𝓝[>] (0 : 𝓡)) (f := fun r z =>
    cds univ vs (cLo (r * h z) (f z)) (x z) -
    cds univ vs (cLo (1 * h z) (f z)) (x z)) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
    exact analytic_band hh hf hc hr.1 hr.2 fun t ht => hd t ⟨hr.1.trans_le ht.1, ht.2⟩
  · intro z hz
    rw [one_mul, high_eq (hf z hz) (hc z hz) vs (x z) (hh z hz)]
    have hm := tendsto_mul_nhdsGT_zero (hh z hz)
    exact ((low_small (hf z hz) (hc z hz) vs (x z)).comp hm).sub tendsto_const_nhds

omit hh in
public theorem disc_cds_cNewton_via_shell
    (hd : ∀ t ∈ Ioi 0, Disc (fun z => cShell vs (f z) (x z) t)) :
    Disc (fun z => cds univ vs (cNewton (f z)) (x z)) := by
  refine Disc.of_eventually_tendsto ?_
    (fun z hz => low_small (hf z hz) (hc z hz) vs (x z))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact disc_cds_cLo_via_shell (fun _ _ => hr) hf hc
    fun t ht => hd _ (mul_pos (one_pos.trans_le ht) hr)

end

end BiotSavart.NearlyInternal.Shell

namespace BiotSavart.NearlyInternal

export Shell (cFar_radial regularOn_cds_cFar regular_cFar regular_cAnn
  cFar_before cFar_after cjet_cFar cjet_cds_cAnn cds_cAnn_zero disc_cds_cAnn
  cds_cLo cds_cLo_eq deriv_cds_cLo niOn_cds_cLo regularOn_cds_cLo regular_cLo
  norm_sub_cds_cLo norm_cds_cLo norm_cds_cHi norm_cds_cNewton
  disc_cds_cLo_via_shell disc_cds_cHi_via_shell disc_cds_cNewton_via_shell
  tendsto_mul_nhdsGT_zero)

end BiotSavart.NearlyInternal

end

end OAI.Analysis.PotentialTheory
