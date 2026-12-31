module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Integration by parts and Leray reciprocity for compact sources

For two regular real sources `f`, `g` of bounded support, write
`Lf=f+∇uf`, `Lg=g+∇ug` for Leray projections. Then
`f·Lg−Lf·g = div(ug Lf−uf Lg)`.
Although this divergence has bounded support, the flux need not.
Apply cutoff IBP and send the cutoff to infinity (sharp norm).
-/

open OAI.Analysis.AsymptoticField SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

namespace BiotSavart.NearlyInternal

open Filter Set Topology Metric
open scoped FastCol

variable [Scale]

/-! ### Fluxes at infinity -/

theorem spaceIntegral_cdiv_bounded {d : ℕ} {f : AsymptoticVector d → AsymptoticVector d}
    (hf : Regular f) (hc : BoundedSupport f) : spaceIntegral (cdiv univ f) = 0 := by
  have h i : Spaceable (dirDerivWithin univ (asymptoticUnitVec i) f) :=
    ⟨(hf.cd uniqueDiffOn_univ _).ni, hc.cd _⟩
  unfold cdiv
  rw [spaceIntegral_sum (fun i _ => (h i).of_support ((h i).ni.apply i)
    (fun _ e => congrFun e i))]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact (spaceIntegral_clm (h i) (ContinuousLinearMap.proj i)).trans
    (by rw [spaceIntegral_dirDerivWithin hf hc, map_zero])

/-- Decay kills the cutoff flux, quantitatively. -/
lemma boundary_flux {R : ℝ} (hR : 0 < R) {χ} (hχ : BallMask (0 : AsymptoticVector3) R χ)
    {j : AsymptoticVector3 → AsymptoticVector3} (hj : Regular j) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, R ≤ ‖x‖ → ‖x‖ ^ 3 * ‖j x‖ ≤ C) :
    ‖spaceIntegral (fun x => χ x * cdiv univ j x)‖ ≤ C / R := by
  have w : Spaceable χ := ⟨hχ.reg.ni, R, fun _ => hχ.vanishes⟩
  have a := hχ.reg.smul hj
  have b := (w.smul_right hj.ni).supp
  have s : Spaceable (fun x => χ x * cdiv univ j x) := w.smul_right (hj.cdiv uniqueDiffOn_univ).ni
  have t := Spaceable.mk (a.cdiv uniqueDiffOn_univ).ni (b.cdiv _)
  rw [← sub_zero (spaceIntegral _), ← spaceIntegral_cdiv_bounded a b,
    ← spaceIntegral_sub s t]
  refine norm_spaceIntegral_le_of_center (s.sub t) 0 fun x => ?_
  rw [sub_zero, (hχ.reg.regAt univ_mem).cdiv_smul (hj.regAt univ_mem),
    ← sub_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
  rcases lt_or_ge ‖x‖ R with hx | hx
  · have e : χ =ᶠ[𝓝 x] fun _ => 1 :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ => hχ.one
    rw [dirDerivWithin_congr_near e, dirDerivWithin_const, norm_zero, mul_zero]
    positivity
  · have d := ((hχ.jetNorm x).dirDerivWithin_of_ball_subset hR
      (fun _ => mem_closedBall_zero_iff.mp) (j x)).norm
    trop [h x hx, d, hR]

lemma BallMask.spaceIntegral_mul_eq {R : ℝ} {χ} (hχ : BallMask (0 : AsymptoticVector3) R χ)
    {f : AsymptoticVector3 → 𝓡} (hs : ∀ x, R ≤ ‖x‖ → f x = 0) :
    spaceIntegral (fun x => χ x * f x) = spaceIntegral f := by
  refine congrArg spaceIntegral (funext fun x => ?_)
  rcases lt_or_ge ‖x‖ R with hx | hx
  · rw [hχ.one hx, one_mul]
  · rw [hs x hx, mul_zero]

/-- If only the divergence has bounded support, decay suffices. -/
theorem spaceIntegral_cdiv_decay {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f)
    (hc : BoundedSupport (cdiv univ f)) {a C : ℝ} (n : 0 ≤ C)
    (fade : ∀ x, a < ‖x‖ → ‖x‖ ^ 3 * ‖f x‖ ≤ C) :
    spaceIntegral (cdiv univ f) = 0 := by
  obtain ⟨b, hb⟩ := hc
  by_contra nz
  let m := ‖spaceIntegral (cdiv univ f)‖
  have p : 0 < m := norm_pos_iff.mpr nz
  obtain ⟨R, hr⟩ := exists_gt (max (max a b) (max 0 (C / m)))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at hr
  obtain ⟨⟨ra, rb⟩, r0, r⟩ := hr
  obtain ⟨χ, hχ⟩ := exists_ballMask (0 : AsymptoticVector3) r0
  have w := boundary_flux r0 hχ hf n fun x hx => fade x (ra.trans_le hx)
  rw [BallMask.spaceIntegral_mul_eq hχ (fun x hx => hb x (rb.trans_le hx))] at w
  trop [p, r0, r, w]

/-! ### Compactly supported sources -/

open Matrix

private lemma curl_dot (f : AsymptoticVector3 → AsymptoticVector3) (x y) :
    ccurl univ f x ⬝ᵥ y = ∑ i, (dirDerivWithin univ (asymptoticUnitVec i) f x ⨯₃ y) i := by
  simp [ccurl, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

theorem RegAt.cdiv_cross {f g : AsymptoticVector3 → AsymptoticVector3}
    {x} (hf : RegularAt f x) (hg : RegularAt g x) :
    cdiv univ (fun y => f y ⨯₃ g y) x =
      ccurl univ f x ⬝ᵥ g x - f x ⬝ᵥ ccurl univ g x := by
  rw [dotProduct_comm (f x), curl_dot, curl_dot, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hf.cdr.dirDerivWithin_cross hg.cdr, ← cross_anticomm _ (f x)]
    rfl

lemma spaceable_dot {f g : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f) (hg : Regular g)
    (hc : BoundedSupport f) :
    Spaceable (fun x => f x ⬝ᵥ g x) :=
  ⟨(hf.dot hg).ni, hc.of_support (fun _ e => by rw [e, zero_dotProduct])⟩

theorem spaceIntegral_ccurl_dot {f g : AsymptoticVector3 → AsymptoticVector3}
    (hf : Regular f) (hg : Regular g) (hc : BoundedSupport f) :
    spaceIntegral (fun x => ccurl univ f x ⬝ᵥ g x) =
      spaceIntegral (fun x => f x ⬝ᵥ ccurl univ g x) := by
  have hr := spaceIntegral_cdiv_bounded (hf.cross hg) (hc.of_support (fun _ e => by simp [e]))
  rw [← sub_eq_zero, ← spaceIntegral_sub
    (spaceable_dot (hf.ccurl uniqueDiffOn_univ) hg (hc.ccurl _))
    (spaceable_dot hf (hg.ccurl uniqueDiffOn_univ) hc)]
  exact (congrArg spaceIntegral (funext fun x =>
    (RegAt.cdiv_cross (hf.regAt (x := x) univ_mem) (hg.regAt univ_mem)).symm)).trans hr

theorem spaceIntegral_cgrad_sol' {g : AsymptoticVector3 → 𝓡}
    {u : AsymptoticVector3 → AsymptoticVector3} (hg : Regular g) (hu : Regular u)
    (hc : BoundedSupport (fun x => g x • u x)) (hd : cdiv univ u = 0) :
    spaceIntegral (fun x => cgrad univ g x ⬝ᵥ u x) = 0 := by
  rw [← spaceIntegral_cdiv_bounded (hg.smul hu) hc]
  apply congrArg spaceIntegral
  funext x
  rw [(hg.regAt Filter.univ_mem).cdiv_smul (hu.regAt Filter.univ_mem), hd,
    Pi.zero_apply, mul_zero, add_zero, cgrad_dotProduct]

theorem spaceIntegral_cgrad_solution {g : AsymptoticVector3 → 𝓡}
    {u : AsymptoticVector3 → AsymptoticVector3} (hg : Regular g) (hu : Regular u)
    (hc : BoundedSupport g) (hd : cdiv univ u = 0) :
    spaceIntegral (fun x => cgrad univ g x ⬝ᵥ u x) = 0 :=
  spaceIntegral_cgrad_sol' hg hu (hc.of_support (fun _ e => by simp [e])) hd

/-! ### Reciprocity -/

variable [ColKernelTheory]

private lemma decay {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : Regular f) (hc : BoundedSupport f) :
    ∃ D C : ℝ, 0 ≤ C ∧ ∀ x, D < ‖x‖ →
      ‖x‖ ^ 3 * ‖cLeray f x‖ ≤ C ∧ ‖cNewtonDiv f x‖ ≤ C := by
  obtain ⟨D, PD, s⟩ := hc.isBounded.subset_closedBall_lt 0 0
  obtain ⟨A, p, a⟩ := hc.spatial_bound hf.ni
  exact ⟨D, max (D ^ 3 * A) (D ^ (1 : ℝ) * A), by positivity, fun x hx =>
    ⟨le_max_of_le_left (by
      apply (le_div_iff₀' (pow_pos (PD.trans hx) _)).mp
      simpa using cLeray_decay (𝕜 := ℝ) hf PD s a (x := x) (by simpa)),
    le_max_of_le_right ((cNewtonDiv_op (𝕜 := ℝ)).norm hf PD s a x (.inl (by norm_num)))⟩⟩

omit [ColKernelTheory] in
private lemma frame_grad (f : AsymptoticVector3 → AsymptoticVector3) (x) :
    cgrad univ (cNewtonDiv f) x = cLeray f x - f x := by
  exact (add_sub_cancel_left (f x) _).symm

theorem cLeray_adjoint {f g : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f) (hg : Regular g)
    (hc : BoundedSupport f) (hd : BoundedSupport g) :
    spaceIntegral (fun x => cLeray f x ⬝ᵥ g x) =
      spaceIntegral (fun x => f x ⬝ᵥ cLeray g x) := by
  let J x := cNewtonDiv f x • cLeray g x - cNewtonDiv g x • cLeray f x
  have u := (cNewtonDiv_op (𝕜 := ℝ)).reg hf hc
  have v := (cNewtonDiv_op (𝕜 := ℝ)).reg hg hd
  have l := (cLeray_op (𝕜 := ℝ)).reg hf hc
  have m := (cLeray_op (𝕜 := ℝ)).reg hg hd
  have a := u.smul m
  have b := v.smul l
  have r : Regular J := a.sub b

  have e : cdiv univ J = fun x => g x ⬝ᵥ cLeray f x - f x ⬝ᵥ cLeray g x := by
    funext x
    rw [(a.regAt univ_mem).cdiv_sub (b.regAt univ_mem),
      RegularAt.cdiv_smul (u.regAt univ_mem) (m.regAt univ_mem),
      RegularAt.cdiv_smul (v.regAt univ_mem) (l.regAt univ_mem),
      cdiv_cLeray (𝕜 := ℝ) hf hc, cdiv_cLeray (𝕜 := ℝ) hg hd,
      Pi.zero_apply, mul_zero, mul_zero, add_zero, add_zero,
      ← cgrad_dotProduct, frame_grad, ← cgrad_dotProduct, frame_grad,
      sub_dotProduct, sub_dotProduct,
      dotProduct_comm (cLeray g x)]
    abel
  have s := spaceable_dot hg l hd
  have t := spaceable_dot hf m hc
  simp_rw [dotProduct_comm (cLeray f _)]
  rw [← sub_eq_zero, ← spaceIntegral_sub s t, ← e]
  obtain ⟨D, A, pa, da⟩ := decay hf hc
  obtain ⟨E, B, pb, db⟩ := decay hg hd
  refine spaceIntegral_cdiv_decay r (e.symm ▸ (s.sub t).supp) (a := max D E)
    (mul_nonneg pa pb) fun x hx => ?_
  rw [max_lt_iff] at hx
  unfold J
  trop [da x hx.1, db x hx.2]

end BiotSavart.NearlyInternal

end

end OAI.Analysis.PotentialTheory
