module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Harmonic interior jets and div-curl reconstruction

Sharp derivative estimates for nearly-internal calculus.
No loss of radius or norm is needed. Also, a Liouville principle
and its application to identifying velocities from vorticity.

For the interior estimate: extend the harmonic function boundedly
from a closed sub-ball of radius `R`, multiply by a cutoff `η`, and write

```
Δ (η f) = div (2 f ∇η) - f Δη.
```

Negative Newton recovers `η f`; the kernel estimates of order zero
and order one then give `‖∇f‖ ≤ A/R` at the center. Take `R` to the
full radius, then iterate.
-/

open OAI.Analysis.AsymptoticField SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

public section

namespace BiotSavart.NearlyInternal

open Bornology Set Metric Filter
open scoped Topology FastCol

section
variable [Scale] {η f : AsymptoticVector3 → 𝓡} {x : AsymptoticVector3} {r R A : ℝ}

private theorem clap_mul_aux (hη : Regular η) (hf : Regular f)
    (h : ∀ y, η y * clap univ f y = 0) :
    clap univ (fun y => η y * f y) =
      cdiv univ (fun y => (f y + f y) • cgrad univ η y) -
        (fun y => f y * clap univ η y) := by
  funext y
  have h₁ : RegularAt η y := hη.regAt univ_mem
  have h₂ : RegularAt f y := hf.regAt univ_mem
  have hg : cgrad univ (fun z => η z * f z) =
      fun z => f z • cgrad univ η z + η z • cgrad univ f z := by
    funext z i
    simp only [cgrad, (hη.regAt univ_mem).cdr.dirDerivWithin_mul (hf.regAt univ_mem).cdr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm _ (f z)]
  rw [Pi.sub_apply, ← (h₁.mul h₂).cdiv_cgrad, hg,
    (h₂.smul h₁.cgrad).cdiv_add (h₁.smul h₂.cgrad),
    h₂.cdiv_smul h₁.cgrad, h₁.cdiv_smul h₂.cgrad, (h₂.add h₂).cdiv_smul h₁.cgrad,
    h₁.cdiv_cgrad, h₂.cdiv_cgrad, h₂.cdr.dirDerivWithin_add h₂.cdr, h]
  rw [← cgrad_dotProduct _ η, dotProduct_comm, cgrad_dotProduct]
  ring

private theorem kernel_estimate [ColKernelTheory] (hR : 0 < R)
    {F : AsymptoticVector3 → AsymptoticVector3} {g : AsymptoticVector3 → 𝓡}
    (h : clap univ f = cdiv univ F - g)
    (hf : Regular f) (hF : Regular F) (hg : Regular g)
    (cf : BoundedSupport f) (cF : BoundedSupport F)
    (cg : Function.support g ⊆ closedBall x R)
    (aF : ∀ y, ‖F y‖ ≤ A) (ag : ∀ y, ‖g y‖ ≤ A / R) :
    ‖cgrad univ f x‖ ≤ A := by
  have cg' : BoundedSupport g :=
    BoundedSupport.iff_isBounded.mpr (isBounded_closedBall.subset cg)
  have eq : f = fun y => cNewton g y - cNewtonDiv F y := by
    have e := cNewton_clap hf cf
    rw [h, cNewton_op.sub (hF.cdiv uniqueDiffOn_univ) hg (cF.cdiv univ) cg',
      cNewton_cdiv hF cF] at e
    exact (neg_eq_iff_eq_neg.mp e.symm).trans (neg_sub ..)
  rw [eq, ((cNewton_op.reg hg cg').regAt univ_mem).cgrad_sub
    ((cNewtonDiv_op.reg hF cF).regAt univ_mem)]
  refine um_sub ?_ (cgrad_cNewtonDiv_op.contraction hF cF aF x)
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (aF x))).mpr fun i => ?_
  rw [cgrad, dirDerivWithin_cNewton hg cg']
  exact ((cPDNewton_op i).norm hg hR cg ag x (.inr rfl)).trans_eq (by
    rw [Real.rpow_one, mul_div_cancel₀ _ hR.ne'])

private theorem jetNorm_grad_coordLaplacian (hR : 0 < R)
    (hj : JetBound {v | ‖v‖ ≤ R} η x 1) :
    ‖cgrad univ η x‖ ≤ 1 / R ∧ ‖clap univ η x‖ ≤ 1 / R / R := by
  have j : JetBound (closedBall 0 R) η x 1 :=
    hj.mono_set (fun _ => mem_closedBall_zero_iff.mp)
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa only [cgrad, norm_asymptoticUnitVec,
      one_mul] using (j.dirDerivWithin_ball hR (asymptoticUnitVec i)).norm
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    simpa only [norm_asymptoticUnitVec, one_mul] using ((j.dirDerivWithin_ball hR
      (asymptoticUnitVec i)).dirDerivWithin_ball hR (asymptoticUnitVec i)).norm

variable [ColKernelTheory]

private theorem grad_estimate_global (hR : 0 < R) (hf : Regular f)
    (h : ∀ y ∈ closedBall x R, clap univ f y = 0)
    (hA : ∀ y, ‖f y‖ ≤ A) :
    ‖cgrad univ f x‖ ≤ A / R := by
  obtain ⟨η, hη, hj, hs, h1⟩ := exists_ballCut x hR
  have hh (y) : η y * clap univ f y = 0 := by
    by_cases hy : η y = 0
    · rw [hy, zero_mul]
    · rw [h y (hs hy), mul_zero]
  have hgerm : f =ᶠ[𝓝 x] fun y => η y * f y :=
    (eventually_mem_set.mpr (ball_mem_nhds x hR)).mono fun y hy => by simp only [h1 y hy, one_mul]
  have cη : BoundedSupport η :=
    BoundedSupport.iff_isBounded.mpr (isBounded_closedBall.subset hs)
  rw [cgrad_congr hgerm]
  apply kernel_estimate hR (clap_mul_aux hη hf hh) (hη.mul hf)
    ((hf.add hf).smul (hη.cgrad uniqueDiffOn_univ))
    (hf.mul (hη.clap uniqueDiffOn_univ))
    (cη.mul_right _) ((cη.cgrad univ).smul_left _)
  · intro y hy
    have hy' : y ∈ Function.support (clap univ η) :=
      (mul_ne_zero_iff.mp hy).2
    have : y ∈ tsupport η := tsupport_clap_subset univ η (subset_closure hy')
    exact closure_minimal hs isClosed_closedBall this
  · intro y
    exact (norm_smul_le_of_le (um_add (hA y) (hA y))
      (jetNorm_grad_coordLaplacian hR (hj y)).1).trans_eq
      (by rw [← mul_div_assoc, mul_one])
  · intro y
    exact (norm_mul_le_of_le (hA y) (jetNorm_grad_coordLaplacian hR (hj y)).2).trans_eq
      (by rw [← mul_div_assoc, ← mul_div_assoc, mul_one])

private theorem grad_estimate (hr : 0 < r) (hf : RegularOn f (ball x r))
    (h : ∀ y ∈ ball x r, clap univ f y = 0)
    (hA : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    ‖cgrad univ f x‖ ≤ A / r := by
  have ht : Tendsto (fun t => A / t) (𝓝[<] r) (𝓝 (A / r)) :=
    tendsto_const_nhds.div nhdsWithin_le_nhds hr.ne'
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hr] with R hR
  obtain ⟨S, hRS, hSr⟩ := exists_between hR.2
  -- Clip the argument of `f` to extend boundedly.
  obtain ⟨p, hp, hm, heq⟩ := exists_ballClip x (hR.1.trans hRS)
  have pmem (y) : p y ∈ ball x r := closedBall_subset_ball hSr (hm y)
  let g := f ∘ p
  have hg : Regular g := hf.comp hp (fun _ _ => pmem _)
  have he (y) (hy : y ∈ closedBall x R) : g =ᶠ[𝓝 y] f := by
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hRS hy)] with z hz
    simp [g, heq z hz]
  rw [← cgrad_congr (he x (mem_closedBall_self hR.1.le))]
  exact grad_estimate_global hR.1 hg
    (fun y hy => (clap_congr (he y hy)).trans (h y (closedBall_subset_ball hR.2 hy)))
    (fun y => hA _ (pmem y))

/-- Interior estimate up to the full radius.

As usual `RegularOn` here requires joint NI on the ball. Having `RegularAt` at
every point wouldn't be enough for harmonic interior estimates! -/
theorem cjet_harmonic (hr : 0 < r) {f : AsymptoticVector3 → 𝓡} (hf : RegularOn f (ball x r))
    (h : ∀ y ∈ ball x r, clap univ f y = 0)
    (hA : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    JetBound (closedBall 0 r) f x A := by
  refine ⟨hf.regAt (ball_mem_nhds _ hr), fun vs hvs => ?_⟩
  induction vs generalizing x with
  | nil => exact hA x (mem_ball_self hr)
  | cons v vs ih =>
    -- Lower derivatives are bounded by `A`, not just here but throughout the ball ...
    have hB : ∀ y ∈ ball x r, ‖cds univ vs f y‖ ≤ A := by
      intro y hy
      rw [IsUltrametricDist.ball_eq_of_mem hy] at hf h hA
      exact ih hf h hA (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
    -- ... and harmonic themselves.
    have h' (y) (hy : y ∈ ball x r) : clap univ (cds univ vs f) y = 0 := by
      have nh := isOpen_ball.mem_nhds hy
      rw [← (hf.regAt nh).cds_clap]
      exact cds_zero_near ((eventually_mem_set.mpr nh).mono h) _
    have est := grad_estimate hr (hf.cds_univ isOpen_ball vs) h' hB
    have hv := mem_closedBall_zero_iff.mp (hvs v (List.mem_cons_self ..))
    rw [cds_cons, ← cgrad_dotProduct]
    exact (norm_dotProduct_le ..).trans
      ((mul_le_mul est hv (norm_nonneg _) ((norm_nonneg _).trans est)).trans_eq
        (div_mul_cancel₀ _ hr.ne'))

theorem cjet_harmonic_vector (hr : 0 < r)
    {f : AsymptoticVector3 → AsymptoticVector3} (hf : RegularOn f (ball x r))
    (h : ∀ y ∈ ball x r, clap univ f y = 0)
    (hA : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    JetBound (closedBall 0 r) f x A := by
  apply JetBound.pi ((norm_nonneg _).trans (hA x (mem_ball_self hr)))
  intro i
  refine cjet_harmonic hr (hf.apply i) ?_ (fun y hy => (norm_le_pi_norm ..).trans (hA y hy))
  intro y hy
  rw [(hf.regAt (isOpen_ball.mem_nhds hy)).clap_apply, h y hy, Pi.zero_apply]

theorem cjet_vacuum (hr : 0 < r) {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularOn f (ball x r))
    (hdiv : ∀ y ∈ ball x r, cdiv univ f y = 0)
    (hcurl : ∀ y ∈ ball x r, ccurl univ f y = 0)
    (hA : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    JetBound (closedBall 0 r) f x A := by
  refine cjet_harmonic_vector hr hf (fun y hy => ?_) hA
  have nh := isOpen_ball.mem_nhds hy
  exact (hf.regAt nh).clap_vacuum
    ((eventually_mem_set.mpr nh).mono fun z hz => ⟨hdiv z hz, hcurl z hz⟩)

/-! ### Liouville principle -/

/-- A bounded, entire harmonic function is constant. -/
theorem liouville_harmonic (hf : Regular f) (hh : ∀ x, clap univ f x = 0)
    (hA : ∀ x, ‖f x‖ ≤ A) (x y) : f x = f y := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto (tendsto_id.const_div_atTop (‖x - y‖ * A)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [mul_div_assoc]
  refine hf.lip_of_cjet isOpen_univ (fun _ _ => trivial) hr fun z _ => ?_
  exact cjet_harmonic hr (hf.mono (subset_univ _)) (fun _ _ => hh _) (fun _ _ => hA _)

end

variable [Scale] {v w : AsymptoticVector3 → AsymptoticVector3}

/-- Liouville with decay. Here boundedness follows by near-internality. -/
theorem liouville_harmonic_decay [ColKernelTheory] {f : AsymptoticVector3 → 𝓡}
    (hf : Regular f) (hh : ∀ x, clap univ f x = 0)
    (ht : Tendsto f (cobounded AsymptoticVector3) (𝓝 0)) (x) : f x = 0 := by
  have hb : Bornology.IsBounded {y | ‖f y‖ ≤ 1}ᶜ := by
    rw [Bornology.isBounded_compl_iff]
    exact (ht.eventually (closedBall_mem_nhds 0 one_pos)).mono (fun _ => mem_closedBall_zero_iff.mp)
  obtain ⟨B, -, hB⟩ := NearlyInternal.exists_bound hf.ni hb
  have hA (y) : ‖f y‖ ≤ max 1 B :=
    if hy : ‖f y‖ ≤ 1 then le_max_of_le_left hy else le_max_of_le_right (hB y hy)
  have : (cobounded AsymptoticVector3).NeBot := NormedSpace.cobounded_neBot 𝓡 _
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (liouville_harmonic hf hh hA x)) ht

variable [ColKernelTheory]

theorem liouville_vacuum (hv : Regular v) (hd : cdiv univ v = 0) (hc : ccurl univ v = 0)
    (ht : Tendsto v (cobounded AsymptoticVector3) (𝓝 0)) (x) : v x = 0 := by
  funext i
  refine liouville_harmonic_decay (hv.apply i) (fun z => ?_) (tendsto_pi_nhds.mp ht i) x
  have reg := hv.regAt (univ_mem (f := 𝓝 z))
  rw [reg.clap_apply, reg.clap_vacuum, Pi.zero_apply]
  exact .of_forall fun _ => ⟨congrFun hd _, congrFun hc _⟩

theorem div_curl_unique (hv : Regular v) (hw : Regular w) (hd : cdiv univ v = cdiv univ w)
    (hc : ccurl univ v = ccurl univ w)
    (ht : Tendsto (v - w) (cobounded AsymptoticVector3) (𝓝 0)) : v = w := by
  rw [← sub_eq_zero]
  change (fun x => v x - w x) = _
  refine funext (liouville_vacuum (hv.sub hw) ?_ ?_ ht)
  · funext x
    rw [(hv.regAt univ_mem).cdiv_sub (hw.regAt univ_mem), hd, sub_self, Pi.zero_apply]
  · funext x
    rw [(hv.regAt univ_mem).ccurl_sub (hw.regAt univ_mem), hc, sub_self, Pi.zero_apply]

/-! ### Decay and reconstruction -/

theorem cBs_tendsto (hv : Regular v) (hc : BoundedSupport v) :
    Tendsto (cBs v) (cobounded AsymptoticVector3) (𝓝 0) := by
  obtain ⟨A, -, hA⟩ := hc.spatial_bound hv.ni
  obtain ⟨D, hD, hs⟩ := hc.isBounded.subset_closedBall_lt 0 0
  have ht := tendsto_dist_right_cobounded_atTop (0 : AsymptoticVector3)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (((tendsto_pow_atTop (n := 2) (by decide)).comp ht).const_div_atTop (D ^ 3 * A))
  filter_upwards [ht.eventually (eventually_gt_atTop D)] with x hx
  exact cBs_decay hv hD hs hA hx

variable {ω : AsymptoticVector3 → AsymptoticVector3}

/-- Identify induced velocity. The vorticity has bounded support;
velocity need only tend to zero at infinity. -/
theorem eq_cBs (hv : Regular v) (hd : cdiv univ v = 0) (he : ccurl univ v = ω)
    (hc : BoundedSupport ω) (ht : Tendsto v (cobounded AsymptoticVector3) (𝓝 0)) :
    v = cBs ω := by
  subst ω
  have hf : Regular (ccurl univ v) := hv.ccurl uniqueDiffOn_univ
  have hz : cdiv univ (ccurl univ v) = 0 :=
    funext fun x => (hv.regAt univ_mem).cdiv_ccurl
  refine div_curl_unique hv (cBs_op.reg hf hc) ?_ ?_ ?_
  · rw [hd, cdiv_cBs hf hc]
  · rw [ccurl_cBs hf hc, cLeray_of_cdiv_zero hf hc hz]
  · exact sub_self (0 : AsymptoticVector3) ▸ ht.sub (cBs_tendsto hf hc)

end BiotSavart.NearlyInternal

end

end OAI.Analysis.PotentialTheory
