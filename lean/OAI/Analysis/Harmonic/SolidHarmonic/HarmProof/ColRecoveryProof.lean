module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.Harmonic.SolidHarmonic.SmoothRep
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus

import OAI.Analysis.Harmonic.SolidHarmonic.Recenter
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.NearlyInternal.AsymptoticHomotopy
import OAI.Analysis.Harmonic.SolidHarmonic.Projection
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.VecDescent
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Homotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

noncomputable section

namespace SolidHarmonic.HarmProof

open AsymptoticField VJet Filter Set
open Metric hiding eball
open scoped FastNormed FastVector FastRealJet FastCol FastVJet Topology ContDiff

/-!
## Recovery of interior velocity jets

* Lift a vacuum field on a ball to representatives with exact
  vacuum in a slightly smaller ball. In fact we lift a scalar potential,
  with Newton correction for its Laplacian error.
* So exactness of the real fit in `Projection` transfers directly.
* Quantitative decay is then intrinsic: the Col Taylor and harmonic interior
  estimates. No rates or radii lost.
-/

namespace Recovery

section

variable [Scale]

theorem eopen {r} : IsOpen (eball r) :=
  isOpen_lt continuous_clen continuous_const

variable {v : AsymptoticVector3 → AsymptoticVector3}

/-! ### Line primitive -/

theorem potential (h : Vacuum v (eball 1)) :
    ∃ p, RegularOn p (eball 1) ∧ EqOn (cgrad univ p) v (eball 1) := by
  have hs : DeRham.Star (eball 1) := by
    refine ⟨eopen, ?_⟩
    intro x t hx ht
    rw [uIcc_of_le zero_le_one] at ht
    change clen _ < _
    rw [clen_smul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (clen_nonneg _) ht.2).trans_lt hx
  obtain ⟨p, hp, hd⟩ := hs.scalar h.regOn h.ccurl
  exact ⟨p, hp, fun x hx => funext fun i => by rw [cgrad, hd x hx]; simp [asymptoticUnitVec]⟩

/-! ### Lift and correct -/

variable {p : AsymptoticVector3 → 𝓡} {w : RepresentativeSequence (R3 → ℝ)}

theorem sm_lift (hp : RegularOn p (eball 1)) :
    ∃ w, SMRepOn (X := CEu 3) w p (eball 1) ∧ ∀ i, ContDiff ℝ ∞ (w i) := by
  have hp' : RegularOn (fun x : CEu 3 => p x.toVc) (eball 1) :=
    hp.comp (CEu.toVc_smooth.regOn.mono (subset_univ _)) (fun _ h => h)
  exact RegOn.exists_sMRepOn hp' ((OpenRep.Iio _).preimage (ni_clen.after CEu.toVc_smooth.regOn.ni))

omit [Scale] in
/-- Correct to an exact harmonic function on a slightly smaller ball,
at cost controlled by the Laplacian. -/
theorem correct [KernelTheory] :
    ∃ C : ℝ, ∀ w : R3 → ℝ, ContDiff ℝ ∞ w →
      ∃ u y, IsHarmonicOn u (ball 0 (9 / 10)) ∧ ‖y‖ ≤ 15 / 16 ∧
        ∀ x : R3, ‖x‖ ≤ 1 → ‖u x - w x‖ ≤ C * ‖coordLaplacian w y‖ := by
  let b : ContDiffBump (0 : R3) := ⟨9 / 10, 15 / 16, by norm_num, by norm_num⟩
  refine ⟨shellC 3 * newtonC * (2 ^ (2 : ℝ) / 2), fun w hw => ?_⟩
  have hl := contDiff_coordLaplacian hw (m := 1) (by decide)
  let f x := b x * coordLaplacian w x
  have hf : ContDiff ℝ 1 f := b.contDiff.mul hl
  have hs : Function.support f ⊆ closedBall 0 (15 / 16) :=
    (Function.support_mul_subset_left _ _).trans
      ((subset_tsupport b).trans b.tsupport_eq.le)
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hs
  have hn := contDiff_newtonianPotential_two (L := 0) hf (.inr hc)
  have hw' := hw.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall 0 (15 / 16)).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) hl.continuous.norm.continuousOn
  refine ⟨fun x => w x + newtonianPotential 0 f x, y, ?_, mem_closedBall_zero_iff.mp hy, ?_⟩
  · intro x hx
    refine ⟨(hw'.add hn).contDiffAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    rw [coordLaplacian_add hw'.contDiffAt hn.contDiffAt,
      coordLaplacian_newtonianPotential_zero_radius hf hc, Pi.neg_apply]
    simp [f, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
  · intro x hx
    rw [add_sub_cancel_left, newtonianPotential_eq_conv]
    apply (newtonCLM_bound ℝ).norm_conv_le (D := 2) (by norm_num) (by norm_num) (.inr ?_)
    · intro z _
      by_cases h : f z = 0
      · simp [h]
      unfold f
      rw [norm_mul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hm (hs h))
    · refine hs.trans (closedBall_subset_closedBall' ?_)
      rw [dist_zero_left]
      linarith only [hx]

theorem bounded {y : RepresentativeSequence R3}
    {s : RepresentativeSequence ℝ} {r : 𝓡} (hr : Represents s r)
    (hy : Ev i, ‖y i‖ ≤ s i) :
    ∃ z, VRep y z ∧ clen z ≤ r := by
  obtain ⟨z, hz⟩ := VRep.of_poly (hr.poly.mono (hy.mono fun _ h =>
    h.trans (le_abs_self _)))
  exact ⟨z, hz, hz.clen.le hr hy⟩

theorem lift_harm [KernelTheory] (hp : RegularOn p (eball 1))
    (hl : ∀ x ∈ eball 1, clap univ p x = 0) :
    ∃ u, RepOn (X := CEu 3) u p (eball 1) ∧
      ∀ i, IsHarmonicOn (u i) (ball 0 (9 / 10)) := by
  obtain ⟨w, hw, hc⟩ := sm_lift hp
  have he : SMRepOn (X := CEu 3) (fun i => coordLaplacian (w i)) (clap univ p) (eball 1) :=
    .sum fun j _ => (hw.partialDeriv eopen j).partialDeriv eopen j
  obtain ⟨C, hC⟩ := correct
  choose u y hu hy h using fun i => hC _ (hc i)
  refine ⟨u, ?_, hu⟩
  -- The correction is rapid, since at the descended witness point the Laplacian is zero.
  obtain ⟨z, hz, hzr⟩ := bounded
    ((Represents.ofNat 15).div (Represents.ofNat 16) (by norm_num)) (.of_forall hy)
  have hzb := hzr.trans_lt (by norm_num : (15 : 𝓡) / 16 < 1)
  have hell := (represents_fixed C).mul (he.repOn hzb hz).abs
  rw [hl z hzb, abs_zero, mul_zero] at hell
  intro x' x hx hr
  refine (hw.repOn hx hr).congr_rapid ((represents_zero_iff.mp hell).mono ?_)
  filter_upwards [(VRep.clen hr).lt Represents.one hx] with i hi
  exact (h i (x' i) hi.le).trans (le_abs_self _)

theorem inner' {x} (hx : x ∈ eball (4 / 5)) : x ∈ eball 1 :=
  lt_trans hx (by norm_num)

/-- Upgrade back to smooth descent by harmonic interior estimates. -/
theorem smooth [HarmTheory] (hr : RepOn (X := CEu 3) w p (eball 1))
    (h : ∀ i, IsHarmonicOn (w i) (ball 0 (9 / 10))) :
    SMRepOn (X := CEu 3) w p (eball (4 / 5)) := by
  refine ⟨?_, fun _ _ hx => hr (inner' hx)⟩
  have s : closedBall (0 : R3) (7 / 8) ⊆ ball 0 (9 / 10) :=
    closedBall_subset_ball (by norm_num)
  choose y hy hm using fun i =>
    (isCompact_closedBall 0 _).exists_isMaxOn
      (nonempty_closedBall.mpr (by norm_num : (0 : ℝ) ≤ 7 / 8))
      ((h i).analytic.continuousOn.norm.mono s)
  obtain ⟨z, hz, hzr⟩ := bounded
    ((Represents.ofNat 7).div (Represents.ofNat 8) (by norm_num))
    (.of_forall fun i => mem_closedBall_zero_iff.mp (hy i))
  have hb := (hr (hzr.trans_lt (by norm_num)) hz).poly
  intro x' x hx hrx
  refine tameAt_iff_jetAt.mpr fun k => ?_
  obtain ⟨C, -, hC⟩ := HarmInterior.fixed_radius k (show (0 : ℝ) < 1 / 16 by norm_num)
  refine ⟨_, (PolyGrowth.const C).mul hb.mag, ?_⟩
  filter_upwards [(VRep.clen hrx).lt
    ((Represents.ofNat 4).div (Represents.ofNat 5) (by norm_num)) hx] with i hi
  have a : ball (x' i) (1 / 16) ⊆ closedBall 0 (7 / 8) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
      rw [dist_zero_right]; linarith only [hi]))
  exact hC (fun _ hu => h i _ (s (a hu))) (fun _ hu => hm i (a hu))

/-- A representative suitable for reading: smooth descent of derivatives,
and potential flow in a slightly smaller ball. -/
theorem lift_vacuum [HarmTheory] [KernelTheory] (h : Vacuum v (eball 1)) :
    ∃ u, SMVOn u v (eball (4 / 5)) ∧ ∀ i, IsPotentialOn (u i) (ball 0 (4 / 5)) := by
  obtain ⟨p, hp, hd⟩ := potential h
  have hl (x) (hx : x ∈ eball 1) : clap univ p x = 0 := by
    have hn := eopen.mem_nhds hx
    rw [← (hp.regAt hn).cdiv_cgrad, cdiv_congr (hd.eventuallyEq_of_mem hn), h.cdiv x hx]
  obtain ⟨w, hr, hw⟩ := lift_harm hp hl
  have sm := smooth hr hw
  refine ⟨fun i => grad (w i), ?_, ?_⟩
  · exact (CEu.ofVc_smooth.comp_univ (.pi (sm.partialDeriv eopen))).congr
      (fun _ hx => (hd (inner' hx)).symm)
  · exact fun i x hx => (hw i x (ball_subset_ball (by norm_num) hx)).grad_pot

/-! ### Transferring derivatives -/

theorem derivatives {w} {S} (hw : SMVOn w v S) (hS : IsOpen S)
    {k} {a : Fin k → AsymptoticVector3} {b : ℕ → Fin k → R3}
    (ha : ∀ j, VRep (fun i => b i j) (a j))
    {x} (hx : x ∈ S) {x'} (hx' : VRep x' x) :
    VRep (fun i => iteratedFDeriv ℝ k (w i) (x' i) (b i))
      (cds univ (List.ofFn a) v x) := by
  rw [← cds_of_mem_nhds (hS.mem_nhds hx)]
  have hS' : IsOpen (X := CEu 3) S := hS
  have h : SMVOn _ (cds S (List.ofFn a) v) S :=
    hw.cds hS'.uniqueDiffOn (v := a) (u := b) ha
  exact h.rep hx hx'

variable {d : ℕ}

theorem read [HarmTheory] [HarmFrame] {u} (hu : SMVOn u v (eball (4 / 5)))
    (hv : ∀ i, IsPotentialOn (u i) (ball 0 (4 / 5))) (d) :
    Represents (fun i => taylor d (u i) 0) (Reader.ball.apply d v) := by
  have hf : Represents (fun i => fit d (u i)) (Reader.ball.apply d v) := by
    refine Reader.ball.represents_apply d (.of_forall fun i => ?_) (fun _ _ => hu.rep)
    exact (hv i).harm.analytic.continuousOn.mono (fun _ hx => mem_ball_zero_iff.mpr hx)
  refine hf.congr (.of_forall fun i => ?_)
  exact fit_taylor_small d (fun _ hx => hv i _ (closedBall_subset_ball (by norm_num) hx))

theorem polynomial_represents [HarmEvalTheory] {j : Col (VJet d)} {J} (h : Represents J j) :
    SMVOn (fun i => (J i).eval) (ceval j) univ :=
  (HarmEvalTheory.rep_eval d).slice_snd h

section

variable [HarmTheory] [HarmEvalTheory]

theorem high (j : Col (VJet d)) {vs : List AsymptoticVector3}
    (h : d < vs.length) (x) :
    cds univ vs (ceval j) x = 0 := by
  choose b hb using fun i => VRep.exists_rep (vs.get i)
  obtain ⟨X, hx⟩ := VRep.exists_rep x
  rw [← List.ofFn_get vs]
  refine (derivatives (polynomial_represents (represents_reprSeq j)) isOpen_univ
    (b := fun i k => b k i) hb trivial hx).eq_of_eq VRep.zero ?_
  exact holds_of_all fun i => by rw [high_deriv_eval _ h]; rfl

theorem expansion [HarmCol] (j : Col (VJet d)) (x) :
    ceval j x = ∑ n ∈ Finset.range (d + 1),
      (n.factorial : 𝓡)⁻¹ • cds univ (List.replicate n x) (ceval j) 0 := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  simpa using (regular_ceval_at_jetNorm j).taylor_le_open
    (x := 0) (t := 1) (v := x) (A := 0) isOpen_univ (d + 1)
    (fun _ _ => trivial) (fun _ _ => by rw [high j (by simp), norm_zero])

variable [HarmFrame]

theorem read_poly [HarmColShift] (j : Col (VJet d)) (e) :
    Reader.ball.apply e (ceval j) = ccut e j := by
  obtain ⟨J, h⟩ := exists_represents j
  refine (read ((polynomial_represents h).mono (subset_univ _))
    (fun _ _ _ => pot_eval _ _) e).eq_of_eq (represents_ccut e h) ?_
  exact .of_forall fun i => taylor_eval _ _

theorem unit [KernelTheory] (h : Vacuum v (eball 1)) (d)
    {vs : List AsymptoticVector3} (hk : vs.length ≤ d) :
    cds univ vs (ceval (Reader.ball.apply d v)) 0 = cds univ vs v 0 := by
  obtain ⟨u, hu, hp⟩ := lift_vacuum h
  choose b hb using fun i => VRep.exists_rep (vs.get i)
  rw [← List.ofFn_get vs]
  have hz : 0 ∈ eball (4 / 5) := by change clen 0 < _; rw [clen_zero]; norm_num
  refine (derivatives (polynomial_represents (read hu hp d)) isOpen_univ
    (b := fun i k => b k i) hb trivial VRep.zero).eq_of_eq
    (derivatives hu eopen hb hz VRep.zero) (.of_forall fun i => ?_)
  rw [deriv_taylor d (hp i _ (mem_ball_self (by norm_num))) hk]

end

/-! ### Returning to arbitrary radius -/

variable {r : 𝓡}

theorem maps (hr : 0 < r) : MapsTo (r • ·) (eball 1) (eball r) := by
  intro x hx
  change clen _ < _
  rw [clen_smul, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr hx

theorem rescale (hr : 0 < r) (h : Vacuum v (eball r)) :
    Vacuum (fun x => v (r • x)) (eball 1) := by
  refine ⟨h.regOn.comp (by fun_prop) (maps hr), fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [zero_add, h.cdiv _ (maps hr hx), smul_zero] using cdiv_on_affine v 0 r x
  · simpa only [zero_add, h.ccurl _ (maps hr hx), smul_zero] using ccurl_on_affine v 0 r x

theorem cds_scale {x : AsymptoticVector3} {s : 𝓡} (h : RegularAt v (s • x)) (vs) :
    cds univ vs (fun z => v (s • z)) x = cds univ (vs.map (s • ·)) v (s • x) :=
  h.cdr.cds_comp_clm (s • ContinuousLinearMap.id 𝓡 AsymptoticVector3) vs

variable {a A : ℝ}

theorem inner (hr : 0 < r) {x : AsymptoticVector3} (hx : ‖x‖ < ‖r‖) : x ∈ eball r :=
  col_lt (a := clen x) hr.le (by simpa)

variable [HarmCol] [HarmTheory] [HarmEvalTheory] [HarmFrame] [HarmColShift] [KernelTheory]

theorem recovered (d) (hr : 0 < r) (h : Vacuum v (eball r)) (s : 𝓡) {vs : List AsymptoticVector3}
    (hk : vs.length ≤ d) :
    cds univ vs (ceval (cin d r s v)) 0 = cds univ vs (fun x => v (s • x)) 0 := by
  let w := fun x => v (r • x)
  have he : (fun x => v (s • x)) = fun x => w ((s / r) • x) := by
    simp only [w, smul_smul, mul_div_cancel₀ _ hr.ne']
  have hf : ceval (cin d r s v) = fun x => ceval (Reader.ball.apply d w) ((s / r) • x) :=
    funext (ceval_cscale _ _)
  have hg : (s / r) • (0 : AsymptoticVector3) ∈ eball 1 := by change clen _ < _; simp
  have hw := rescale hr h
  rw [hf, he, cds_scale ((regular_ceval_at_jetNorm _).regAt univ_mem),
    cds_scale (hw.regOn.regAt (eopen.mem_nhds hg)), smul_zero,
    unit hw d (by simpa)]

/-! ### Intrinsic tail -/

attribute [local instance] ModelVectorSpace.ultraDist

omit [HarmTheory] [HarmEvalTheory] [KernelTheory] in
theorem coarse [NearlyInternal.ColKernelTheory] (d) (hr : 0 < r) (h : Vacuum v (eball r))
    (hb : ∀ y ∈ eball r, ‖v y‖ ≤ A) {x} (hx : ‖x‖ < ‖r‖) :
    JetBound (closedBall 0 ‖r‖) (fun y => v y - ceval (cin d r 1 v) y) x A := by
  have hp := norm_pos_iff.mpr hr.ne'
  have m : ball x ‖r‖ ⊆ eball r :=
    fun _ hy => inner hr (um_pass_lt (mem_ball_iff_norm.mp hy) hx)
  have hv := NearlyInternal.cjet_vacuum hp (h.regOn.mono m) (fun y hy => h.cdiv y (m hy))
    (fun y hy => h.ccurl y (m hy)) (fun y hy => hb y (m hy))

  -- Bound the raw reading, then evaluate at rescaled arguments.
  let j := Reader.ball.apply d (fun y => v (r • y))
  have hj : ‖j‖ ≤ A :=
    Reader.ball.norm_apply_le d
      ((rescale hr h).regOn.ni.mono (fun _ => Reader.clen_ball))
      (fun _ hy => hb _ (maps hr (Reader.clen_ball hy)))
  have hy {y : AsymptoticVector3} (hy : ‖y‖ ≤ ‖r‖) : ‖(1 / r) • y‖ ≤ 1 := by
    rwa [norm_smul, one_div, norm_inv, inv_mul_le_iff₀ hp, mul_one]
  have hg : JetBound (closedBall 0 ‖r‖) (ceval (cin d r 1 v)) x ‖j‖ := by
    rw [cin, funext (ceval_cscale _ _)]
    exact (cjet_ceval_unit j (hy hx.le)).comp_linear
      ((1 / r) • ContinuousLinearMap.id 𝓡 AsymptoticVector3)
      (fun _ hz => hy (mem_closedBall_zero_iff.mp hz))
  exact (hv.sub hg).mono (max_le le_rfl hj)

theorem incoming [NearlyInternal.ColKernelTheory] (d) (hr : 0 < r) (h : Vacuum v (eball r))
    (hb : ∀ y ∈ eball r, ‖v y‖ ≤ A)
    (ha : a < ‖r‖) {x} (hx : ‖x‖ ≤ a) :
    JetBound {y | ‖y‖ ≤ a} (fun y => v y - ceval (cin d r 1 v) y) x
      (A * (a / ‖r‖) ^ (d + 1)) := by
  have jet := fun {x} => coarse d hr h hb (x := x)
  refine ⟨(jet (hx.trans_lt ha)).reg, fun vs hvs => ?_⟩
  -- Also covers a = 0.
  have hf : Continuous (fun b => A * (b / ‖r‖) ^ (d + 1)) := by fun_prop
  apply ge_of_tendsto (show Tendsto _ (𝓝[>] a) _ from hf.continuousWithinAt)
  filter_upwards [Ioo_mem_nhdsGT ha] with b ht

  have bp := (norm_nonneg _).trans_lt (hx.trans_lt ht.1)
  have step {y} (hy : y ∈ closedBall (0 : AsymptoticVector3) b) : ‖y‖ < ‖r‖ :=
    (mem_closedBall_zero_iff.mp hy).trans_lt ht.2
  have hv := h.regOn.mono (fun _ hy => inner hr (step hy))
  have hg := regular_ceval_at_jetNorm (cin d r 1 v)
  refine ((hv.sub (hg.mono (subset_univ _))).tune_ball bp ht.2.le (d + 1)
    (fun _ hy => jet (step hy)) ?_ (mul_comm ..).le x
    (mem_closedBall_zero_iff.mpr (hx.trans ht.1.le))).bound vs
    (fun u hu => mem_closedBall_zero_iff.mpr (le_trans (hvs u hu) ht.1.le))
  intro us hu _
  have hz : 0 ∈ eball r := by simpa [eball]
  have hA := (norm_nonneg _).trans (hb _ hz)
  rw [(h.regOn.regAt (eopen.mem_nhds hz)).cdr.cds_sub (hg.regAt univ_mem).cdr,
    recovered d hr h 1 (Nat.lt_succ_iff.mp hu)]
  simp only [one_smul, sub_self, norm_zero]
  positivity

end

public theorem recovery [HarmTheory] [HarmEvalTheory] [HarmFrame]
    [HarmCol] [HarmColShift] [KernelTheory] [NearlyInternal.ColKernelTheory] :
    HarmColRecovery where
  represents_iteratedPartialDeriv_ceval hj hx is := by
    rw [← List.ofFn_get is, List.map_ofFn]
    refine (derivatives (polynomial_represents hj) isOpen_univ
      (b := fun _ i => unitVec (is.get i)) (fun i => vrep_unitVec _) trivial hx).congr ?_
    exact holds_of_all fun n => (iteratedPartialDeriv_ofFn _ (pot_eval _ _).contDiffAt).symm
  ext_cds {_ d j k} h := by
    have he : ceval j = ceval k := by
      funext x
      rw [expansion, expansion]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [h]
      rw [List.length_replicate]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have := congrArg (Reader.ball.apply d) he
    rwa [read_poly, read_poly, ccut_self, ccut_self] at this
  cds_cin d _ hr _ h := recovered d hr h
  cin_ceval j e _ hr s := by
    rw [cin, ← funext (ceval_cscale _ _), read_poly, ccut_cscale, cscale_cscale,
      mul_div_cancel₀ _ hr.ne']
  cin_tail d _ hr _ h _ hb _ := incoming d hr h hb

end Recovery

/-! ## Transfer of exterior expansions

We use the same transfer argument for
* globally regular outgoing velocity fields, lifted as real Biot–Savart,
* translated singular jets themselves.

Both have representatives by decaying exterior potential flows
(`Far`). We descend exterior readings and the expansion remainder.
For derivative estimates it suffices to know the pointwise estimate
throughout the sharp sphere: interior estimates then cost nothing.
-/

section

variable [Scale]

attribute [local instance] ModelVectorSpace.ultraDist

structure Far (w : RepresentativeSequence (R3 → R3)) (R : RepresentativeSequence ℝ)
    (v : AsymptoticVector3 → AsymptoticVector3) (r : 𝓡) : Prop where
  pos : 0 < r
  radius : Represents R r
  value {y : RepresentativeSequence R3} {x} (hy : VRep y x) (hx : r < clen x) :
    VRep (fun i => w i (y i)) (v x)
  decay : Ev i, Decays (w i) (R i)

variable {w : RepresentativeSequence (R3 → R3)} {R : RepresentativeSequence ℝ}
  {v : AsymptoticVector3 → AsymptoticVector3} {r : 𝓡}

theorem Far.read [HarmFrame] [HarmColShift] (hv : Far w R v r) (d) :
    Represents (fun i => readOutAt d (R i) 1 (w i)) (cout d r 1 v) := by
  have hr := hv.pos
  refine represents_cscaleOut (Represents.one.div hv.radius hr.ne') ?_ (one_div_ne_zero hr.ne')
  refine Reader.shell.represents_apply d ?_ ?_
  · filter_upwards [hv.decay, Represents.zero.lt hv.radius hr] with i hc hi
    intro x hx
    have h : R i < ‖R i • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hi.le]
      exact lt_mul_of_one_lt_right hi ((by norm_num : (1 : ℝ) ≤ 21 / 20).trans_lt hx.1)
    exact ((hc.pot _ h).cd2.continuousAt.comp
      (continuousAt_id.const_smul (R i))).continuousWithinAt
  · intro y x hx hy
    refine hv.value (hy.smul hv.radius) ?_
    rw [clen_smul, abs_of_pos hr]
    exact lt_mul_of_one_lt_right hr ((by norm_num : (1 : 𝓡) ≤ 21 / 20).trans_lt hx.1)

theorem far_len {x : AsymptoticVector3} (hx : ‖r‖ < ‖x‖) : r < clen x :=
  col_lt (clen_nonneg _) (by simpa)

section

variable [HarmShift] [HarmFrame] [HarmCol] [HarmColShift]

theorem Far.tail (hv : Far w R v r) (d)
    {A : ℝ} (hb : ∀ y, ‖y‖ = ‖r‖ → ‖v y‖ ≤ A)
    {x} (hx : ‖r‖ < ‖x‖) :
    ‖v x - couter (cout d r 1 v) x‖ ≤ A * (‖r‖ / ‖x‖) ^ (d + 4) := by
  obtain ⟨C, hC, hc⟩ := exterior_tail d
  have hr := hv.radius
  obtain ⟨y, hy⟩ := holds_exists.mp
    (((Represents.zero.lt hr hv.pos).and hv.decay).mono
      fun _ hi => hc hi.1 le_rfl one_pos hi.2)

  -- Descend the witness y and identify its radius.
  have hylen : Represents (fun i => ‖y i‖) (r * (6 / 5)) := by
    have k : Represents (fun _ => 6 / 5) (6 / 5 : 𝓡) :=
      (Represents.ofNat 6).div (Represents.ofNat 5) (by norm_num)
    exact (hr.mul k).congr (hy.mono fun _ hi => hi.1.symm)
  obtain ⟨z, hz⟩ := VRep.of_poly (hylen.poly.mono (.of_forall fun _ => le_abs_self _))
  have hzlen := hz.clen.eq hylen
  have hz₁ : r < clen z := hzlen.symm ▸ lt_mul_of_one_lt_right hv.pos (by norm_num)
  have hz₂ : ‖z‖ = ‖r‖ := by rw [← norm_clen, hzlen]; simp [norm_mul, norm_div]

  -- Transfer the estimate.
  obtain ⟨X, hX⟩ := VRep.exists_rep x
  have hx₁ := far_len hx
  have hx₂ : 2 * r < clen x := far_len (by simpa [norm_mul])
  have hp := hv.pos.trans hx₁
  have hout : VRep (fun i => (readOutAt d (R i) 1 (w i)).outer (X i))
      (couter (cout d r 1 v) x) :=
    represents_couter (hv.read d) hX (clen_pos.mp hp)
  have hl := ((hv.value hX hx₁).sub hout).clen
  have hu := ((represents_fixed C).mul (hv.value hz hz₁).clen).mul
    ((hr.div hX.clen hp.ne').pow (d + 4))
  have hm := norm_mono (clen_nonneg _) (hl.le hu
    ((hy.and (((Represents.ofNat 2).mul hr).lt hX.clen hx₂)).mono fun i hi => by
      simpa using hi.1.2 _ hi.2.le))
  rw [norm_clen, norm_mul, norm_mul, norm_fixed hC.ne', one_mul, norm_clen,
    norm_pow, norm_div, norm_clen] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (hb z hz₂) (by positivity))

theorem Far.jetNorm [NearlyInternal.ColKernelTheory] (hv : Far w R v r) (d)
    {A : ℝ} (hb : ∀ y, ‖y‖ = ‖r‖ → ‖v y‖ ≤ A)
    (hf : Vacuum v {x | ‖r‖ < ‖x‖})
    {x} (hx : ‖r‖ < ‖x‖) :
    JetBound {z | ‖z‖ ≤ ‖x‖} (fun y => v y - couter (cout d r 1 v) y) x
      (A * (‖r‖ / ‖x‖) ^ (d + 4)) := by
  have he {y} (hy : y ∈ ball x ‖x‖) : ‖y‖ = ‖x‖ := um_eq_of_near (mem_ball_iff_norm.mp hy)
  have hr {y} (hy : y ∈ ball x ‖x‖) : ‖r‖ < ‖y‖ := (he hy).symm ▸ hx
  have hn {y} (hy : y ∈ ball x ‖x‖) : y ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hr hy))
  let j := cout d r 1 v
  obtain ⟨hg, hd, hc⟩ := hf
  have hf : RegularOn (couter j) (ball x ‖x‖) :=
    (regularOn_couter d).comp ((RegularOn.const j).prod RegularOn.id) (fun _ hy => hn hy)
  have hg' := hg.mono (show ball x ‖x‖ ⊆ _ from fun _ hy => hr hy)
  rw [um_box_eq]
  refine NearlyInternal.cjet_vacuum ((norm_nonneg _).trans_lt hx) (hg'.sub hf) ?_ ?_ ?_
  · intro y hy
    have h := isOpen_ball.mem_nhds hy
    rw [(hg'.regAt h).cdiv_sub (hf.regAt h), hd y (hr hy), cdiv_couter j (hn hy), sub_self]
  · intro y hy
    have h := isOpen_ball.mem_nhds hy
    rw [(hg'.regAt h).ccurl_sub (hf.regAt h), hc y (hr hy), ccurl_couter j (hn hy), sub_self]
  · intro y hy
    simpa only [he hy] using hv.tail d hb (hr hy)

end

theorem Far.shift [HarmFrame] [HarmShift] [HarmColShift] (hv : Far w R v r) (d)
    {p s} (hs : clen p + r ≤ s) :
    cout d s 1 (fun x => v (p + x)) = ctranslateOut p (cout d r 1 v) := by
  have hR := hv.radius
  have hr := hv.pos
  obtain ⟨p', hp⟩ := VRep.exists_rep p
  have hs' := (add_pos_of_nonneg_of_pos (clen_nonneg _) hr).trans_le hs
  obtain ⟨S₀, hS₀⟩ := exists_represents s
  let S := fun i => max (‖p' i‖ + R i) (S₀ i)
  have hS : Represents S s := by
    simpa only [max_eq_right hs] using (hp.clen.add hR).max hS₀
  have hf : Far (fun i x => w i (p' i + x)) S (fun x => v (p + x)) s :=
    ⟨hs', hS, fun {_ x} hy hx => hv.value (hp.add hy) (by
      have h := clen_sub_le (p + x) p
      rw [add_sub_cancel_left] at h
      linarith only [hx, h, hs]),
    hv.decay.mono fun _ hi => decays_shift hi (le_max_left ..)⟩
  refine (hf.read d).eq_of_eq (represents_ctranslateOut hp (hv.read d)) ?_
  filter_upwards [Represents.zero.lt hR hr, hv.decay] with i hi hi'
  exact read_shift d hi hi' (le_max_left ..)

/-! ### Singular jets -/

section Singular

variable [HarmShift] [HarmCol]
variable {p : AsymptoticVector3} {d : ℕ}

omit [HarmShift] [HarmCol] in
theorem singular_ne {x : AsymptoticVector3} (h : clen p < clen x) : p + x ≠ 0 := by
  intro he
  rw [eq_neg_of_add_eq_zero_left he, clen_neg] at h
  exact lt_irrefl _ h

theorem singular {j : Col (VJet d)} {j' : RepresentativeSequence (VJet d)}
    {p' : RepresentativeSequence R3}
    (hj : Represents j' j) (hp : VRep p' p) (hR : Represents R r) (hr : clen p < r) :
    Far (fun i x => (j' i).outer (p' i + x)) R (fun x => couter j (p + x)) r := by
  have hs := hp.clen.lt hR hr
  refine ⟨(clen_nonneg _).trans_lt hr, hR, ?_, ?_⟩
  · intro y x hy hx
    exact represents_couter hj (hp.add hy) (singular_ne (hr.trans hx))
  · filter_upwards [hs] with i hi
    exact decays_shift (decays_outer _) (by simpa using hi.le)

variable [HarmColShift] [HarmFrame]

theorem singular_shift (j : Col (VJet d)) (e) (hr : clen p < r) :
    cout e r 1 (fun x => couter j (p + x)) = ctranslateOut p (ccut e j) := by
  obtain ⟨j', hj⟩ := exists_represents j
  obtain ⟨p', hp⟩ := VRep.exists_rep p
  obtain ⟨R, hR⟩ := exists_represents r
  refine ((singular hj hp hR hr).read e).eq_of_eq
    (represents_ctranslateOut hp (represents_ccut e hj)) ?_
  filter_upwards [hp.clen.lt hR hr] with i hi
  exact read_outer_shift _ _ hi

theorem singular_tail [NearlyInternal.ColKernelTheory] (j : Col (VJet d)) (hp : ‖p‖ < 1)
    {x} (hx : 1 < ‖x‖) :
    JetBound {z | ‖z‖ ≤ ‖x‖} (fun y => couter j (p + y) - couter (ctranslateOut p j) y) x
      (‖j‖ * ‖x‖⁻¹ ^ (d + 4)) := by
  have hr : clen p < 1 :=
    col_lt zero_le_one (by simpa)
  obtain ⟨j', hj⟩ := exists_represents j
  obtain ⟨p', hp'⟩ := VRep.exists_rep p
  have hv := singular hj hp' Represents.one hr
  have hn (y) (hy : ‖(1 : 𝓡)‖ < ‖y‖) : p + y ≠ 0 :=
    singular_ne (hr.trans (far_len hy))
  have hg : RegularOn (fun y => couter j (p + y)) {y | ‖(1 : 𝓡)‖ < ‖y‖} := by
    exact (regularOn_couter d).comp
      ((RegularOn.const j).prod ((RegularOn.const p).add RegularOn.id)) (fun y hy => hn y hy)
  have he' := singular_shift j d hr
  rw [ccut_self] at he'
  rw [← he', ← one_div, ← norm_one (α := 𝓡)]
  refine hv.jetNorm d ?_ ⟨hg, ?_, ?_⟩ (by simpa)
  · intro y hy
    rw [norm_one] at hy
    exact (cjet_couter_unit j ((um_add_eq_right (hp.trans_eq hy.symm)).trans hy)).norm
  · intro y hy
    simpa only [one_smul, cdiv_couter j (hn y hy)] using cdiv_on_affine (couter j) p 1 y
  · intro y hy
    simpa only [one_smul, ccurl_couter j (hn y hy)] using ccurl_on_affine (couter j) p 1 y

end Singular

/-! ### Globally regular outgoing fields -/

theorem compact {f : AsymptoticVector3 → AsymptoticVector3} (hs : ∀ x, r < clen x → f x = 0) :
    BoundedSupport f :=
  ⟨‖r‖, fun x hx => hs x (far_len hx)⟩

theorem of_cBs [NearlyInternal.ColKernelTheory]
    {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f)
    (hs : ∀ x, r < clen x → f x = 0) (hd : cdiv univ f = 0) :
    Outgoing (NearlyInternal.cBs f) r := by
  have hc := compact hs
  refine ⟨NearlyInternal.cBs_op.reg hf hc, NearlyInternal.cdiv_cBs hf hc, ?_, ?_⟩
  · rwa [NearlyInternal.ccurl_cBs hf hc, NearlyInternal.cLeray_of_cdiv_zero hf hc hd]
  · exact NearlyInternal.cBs_tendsto hf hc

/-- Representative velocity fields, with exact decay and potential
flow outside a representative radius. -/
theorem representative [KernelTheory] [NearlyInternal.ColKernelTheory]
    (hv : Outgoing v r) (hr : 0 < r) :
    ∃ w R, Far w R v r := by
  obtain ⟨R, hR⟩ := exists_represents r
  obtain ⟨F, _, _, hg, h⟩ := NearlyInternal.RegOn.exists_packet_ball (hv.reg.ccurl_univ isOpen_univ)
    hr hR hv.curl (funext fun _ => (hv.reg.regAt univ_mem).cdiv_ccurl)
  let g i := VectorCalculus.curl (bogCurl 0 (R i) (F i))
  refine ⟨fun i => biotSavart 0 (g i), R, hr, hR, ?_, ?_⟩
  · suffices NearlyInternal.Conv.SpatialRepVec
      (fun i => biotSavart 0 (g i)) v from fun _ _ hy _ => this trivial hy
    rw [NearlyInternal.eq_cBs hv.reg hv.div rfl (compact hv.curl) hv.decay]
    -- Euclidean reps → product reps
    have hh : NearlyInternal.Conv.SpatialRepVec g (ccurl univ v) :=
      fun x y _ hx => hg (x := fun i => WithLp.toLp 2 (x i)) (z := CEu.ofVc y) trivial hx
    refine NearlyInternal.cBs_rep hh ?_ (h.mono fun _ hi => hi.1.continuous)
    obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp hR.poly
    refine ⟨a, ?_⟩
    filter_upwards [h, ha] with i hi hi'
    exact hi.2.1.trans (closedBall_subset_closedBall ((le_abs_self _).trans hi'))
  · filter_upwards [Represents.zero.lt hR hr, h] with i hi hi'
    exact biotSavart_decays hi hi'.1 hi'.2.1 hi'.2.2

end

variable [HarmFrame] [HarmShift] [KernelTheory]
    [NearlyInternal.ColKernelTheory] [HarmColShift]

public theorem outgoing [HarmCol] : HarmColOutgoing where
  outgoing_cBs := of_cBs
  cout_shift d _ _ hr _ hv _ hs := by
    obtain ⟨_, _, h⟩ := representative hv hr
    exact h.shift d hs
  cout_indep d r R hr v hv hR s := by
    rw [cout_rescale d R, cout_rescale d r s]
    congr 1
    obtain ⟨_, _, h⟩ := representative hv hr
    simpa only [zero_add, ctranslateOut_zero] using
      h.shift d (show clen 0 + r ≤ R by rwa [clen_zero, zero_add])
  cout_tail d r hr v hv A hb x hx := by
    obtain ⟨_, _, h⟩ := representative hv hr
    exact h.jetNorm d hb
      ⟨hv.reg.mono (subset_univ _), fun _ _ => congrFun hv.div _,
        fun _ hy => hv.curl _ (far_len hy)⟩ hx
  cout_couter_shift j e _ _ h := singular_shift j e h
  cout_couter j e r hr s := by
    rw [cout_rescale]
    congr 1
    simpa only [zero_add, ctranslateOut_zero] using
      singular_shift j e (show clen 0 < r by rwa [clen_zero])
  ctranslateOut_tail j _ h := singular_tail j h

end SolidHarmonic.HarmProof

end

end OAI.Analysis.Harmonic
