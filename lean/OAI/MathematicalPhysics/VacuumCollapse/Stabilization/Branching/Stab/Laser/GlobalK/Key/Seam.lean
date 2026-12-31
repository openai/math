module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key

/-!
# Lane transport and the seam

Uniqueness for amplitude and phase messages on one side: once the section
fixes the data, ODE uniqueness along the lane fixes them everywhere
(on the aperture). Also conversion of the transport operators to the
ODEs used away from the focus.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Port
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section

variable (K : Key)

/-- Eulerian point of the shared section. -/
def seam (i : Fin K.count) (s : Half) (l : Label) : V 4 :=
  K.fleet.place i l (K.fleet.seam i s)

/-- Ratio LC symbol to raised metric. -/
def psScale (x : V 4) : ℝ := (-(K.fleet.g x)⁻¹ 0 0)⁻¹

/-- `τ`-coefficient in amplitude transport. -/
def tc (x : V 4) : ℝ := (K.lc x).tc (K.fleet.k x)

/-- Matrix ODE rate for Eulerian lane amplitudes. -/
def rate (x : V 4) := (K.lc x).phaseRate (jCov K.fleet.phase x)

end

namespace Core
open SmoothBranching.Extensions

variable {K : Key} (G : K.Core) {x : V 4} {T : ℝ} {i : Fin K.count}
  {s : Half} {l : Label} {τ : ℝ}

include G

/-! ## Regularity and normalization -/

theorem psym_eq (hx : x ∈ K.zone) :
    (K.lc x).a = K.psScale x • (K.fleet.g x)⁻¹ := by
  rw [psScale, G.metric hx]
  exact Reduced.psym_decode _

theorem psScale_pos (hx : x ∈ K.zone) : 0 < K.psScale x :=
  inv_pos.mpr (neg_pos.mpr (by
    rw [G.metric hx]
    exact ((Reduced.sliced_decode _).mpr (G.base_good hx)).inv_neg))

theorem psScale_cd (hx : x ∈ K.zone) : ContDiffAt ℝ ∞ K.psScale x := by
  have hd : (K.fleet.g x).det ≠ 0 := by
    rw [G.metric hx]
    exact ((Reduced.sliced_decode _).mpr (G.base_good hx)).det_ne
  exact (((G.geometry.smoothD.g hx).matrix_inv hd).matrix_elem 0 0).neg.inv
    (inv_pos.mp (G.psScale_pos hx)).ne'

theorem lc_cd (hx : x ∈ K.zone) : ContDiffAt ℝ ∞ K.lc x :=
  ((Reduced.form_smoothAt (G.base_good hx)).lin (z := K.state x)).comp (f := K.state) x
    ((G.param_cd hx).prodMk (j2_cd (G.base_cd hx) (by decide)))

theorem vec_eq (hx : x ∈ K.zone) (k : V 4) :
    (K.lc x).vec k = (2 * K.psScale x) • (-((K.fleet.g x)⁻¹ *ᵥ k)) := by
  have hs : (K.lc x).a.IsSymm := (G.base_good hx).goodA.1.isSymm
  rw [LC.vec_eq _ hs, G.psym_eq hx, Matrix.smul_mulVec, smul_smul, neg_mul, neg_smul,
    smul_neg]

theorem tc_pos (hx : x ∈ K.zone) (hl : x ∈ K.fleet.lanes) : 0 < K.tc x := by
  rw [tc, LC.tc, G.vec_eq hx]
  exact mul_pos (mul_pos (by norm_num) (G.psScale_pos hx)) (G.geometry.nullVec_pos hl)

theorem k_cd (hx : x ∈ K.zone) (hl : x ∈ K.fleet.lanes) : ContDiffAt ℝ ∞ K.fleet.k x :=
  (j1_cd (G.geometry.smoothD.phase hl hx) (by decide)).snd

theorem vel_eq (hx : x ∈ K.zone) :
    (K.lc x).vel (K.fleet.k x) = K.fleet.velocity x := by
  rw [LC.vel, LC.tc, G.vec_eq hx, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul,
    inv_smul_smul₀ (mul_ne_zero (by norm_num) (G.psScale_pos hx).ne')]
  rfl

theorem tc_cd (hx : x ∈ K.zone) (hl : x ∈ K.fleet.lanes) : ContDiffAt ℝ ∞ K.tc x :=
  (LC.tc_cd (I := SymIx) (K := ℝ)).contDiffAt.comp (f := fun x => (K.lc x, K.fleet.k x)) x
    ((G.lc_cd hx).prodMk (G.k_cd hx hl))

theorem rate_cd (hx : x ∈ K.zone) (hl : x ∈ K.fleet.lanes) : ContDiffAt ℝ ∞ K.rate x :=
  (LC.phaseRate_cd (z := (K.lc x, jCov K.fleet.phase x)) (G.tc_pos hx hl).ne').comp
    (f := fun x => (K.lc x, jCov K.fleet.phase x)) x
    ((G.lc_cd hx).prodMk ((G.k_cd hx hl).prodMk
      (hess_cd (G.geometry.smoothD.phase hl hx) (by decide))))

/-! ## Differentiation along a lane -/

theorem phase_deriv (hp : K.fleet.Pass i s l τ) (hx : K.fleet.place i l τ ∈ K.zone)
    {f : PhaseFn} (hf : DifferentiableAt ℝ f (K.fleet.place i l τ)) :
    HasDerivAt (fun t => f (K.fleet.place i l t))
      (-(K.tc (K.fleet.place i l τ))⁻¹ * K.D K.fleet.phase f (K.fleet.place i l τ)) τ := by
  have h := hf.hasFDerivAt.comp_hasDerivAt τ (G.geometry.place_deriv hp)
  rw [← G.vel_eq hx, LC.vel, map_smul, fderiv_apply_eq_sum_pd] at h
  rw [D, neg_mul_neg]
  exact h

theorem amp_deriv (hp : K.fleet.Pass i s l τ) (hx : K.fleet.place i l τ ∈ K.zone)
    {f : MeanFn} (hf : DifferentiableAt ℝ f (K.fleet.place i l τ)) :
    let x := K.fleet.place i l τ
    HasDerivAt (fun t => f (K.fleet.place i l t))
      (K.rate x *ᵥ f x + (K.tc x)⁻¹ •
        (K.lc x).transport (jCov K.fleet.phase x) (j1 f x)) τ := by
  dsimp only
  have h := hf.hasFDerivAt.comp_hasDerivAt τ (G.geometry.place_deriv hp)
  rw [← G.vel_eq hx, fderiv_apply_eq_sum_pd] at h
  have ht := (G.tc_pos hx hp.on.lanes).ne'
  rw [LC.transport_eq_rate]
  case h => exact ht
  set x := K.fleet.place i l τ
  change HasDerivAt _ (K.rate x *ᵥ f x + (K.tc x)⁻¹ • (K.tc x • (_ - K.rate x *ᵥ f x))) τ
  rw [inv_smul_smul₀ ht, add_sub_cancel]
  exact h

end Core

section

variable {w : WaveFn} {x : V 4} {θ : ℝ}

theorem theta_deriv (h : DifferentiableAt ℝ w (x, θ)) :
    HasDerivAt (fun t => w (x, t)) (dTheta w (x, θ)) θ :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun t => (x,t)) θ
    ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ))

theorem wave_transport (K : Key) (φ : PhaseFn)
    (h : DifferentiableAt ℝ (dTheta w) (x, θ)) :
    K.W φ w (x, θ) =
      (K.lc x).transport (jCov φ x) (j1 (fun y => dTheta w (y, θ)) x) := by
  have hf := h.hasFDerivAt.comp (f := fun y => (y, θ)) x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _))
  unfold W
  apply congrArg
  refine Prod.ext rfl (funext fun i => ?_)
  change dSpace i (dTheta w) (x, θ) = fderiv ℝ (dTheta w ∘ fun y => (y, θ)) x _
  rw [hf.fderiv]
  rfl

end

namespace Core

variable {K : Key} (G : K.Core) {x : V 4} {T : ℝ} {i : Fin K.count}
  {s : Half} {l : Label} {τ : ℝ}

include G

theorem wave_deriv (hp : K.fleet.Pass i s l τ) (hx : K.fleet.place i l τ ∈ K.zone)
    {w : WaveFn} {θ : ℝ} (hw : ContDiffAt ℝ ∞ w (K.fleet.place i l τ, θ)) :
    let x := K.fleet.place i l τ
    HasDerivAt (fun t => dTheta w (K.fleet.place i l t, θ))
      (K.rate x *ᵥ dTheta w (x, θ) + (K.tc x)⁻¹ • K.W K.fleet.phase w (x, θ)) τ := by
  dsimp only
  have h := (cd_dTheta hw (m := ∞) (by decide)).differentiableAt (by decide)
  rw [wave_transport _ _ h]
  exact G.amp_deriv hp hx
    (h.comp (f := fun x => (x, θ)) _ (differentiableAt_id.prodMk (differentiableAt_const _)))

/-! ## The seam -/

private theorem top (hT : K.Range T) : T ≤ K.fleet.maxT :=
  hT.2.le.trans (mul_le_mul_of_nonneg_right (by norm_num) G.geometry.L_pos.le)

theorem seam_on (i) (s) (hl : l ∈ K.fleet.labels) : K.fleet.On i s l (K.seam i s l) :=
  (G.geometry.seam_pass _ _ hl).on

theorem seam_overlap (i) (s) (hT : K.Range T) (hl : l ∈ K.fleet.labels) :
    K.seam i s l ∈ K.overlap i T :=
  let h := G.geometry.seam_place i s hl
  ⟨K.fleet.diamond_mono i hT.1 h.2, h.1⟩

theorem overlap_zone (hT : K.Range T) : K.overlap i T ⊆ K.zone :=
  fun _ hx => G.geometry.diamond i (K.fleet.diamond_mono i (G.top hT) hx.1)

theorem seam_cd (i) (s) (hl : l ∈ K.fleet.labels) :
    ContDiffAt ℝ ∞ (K.seam i s) l :=
  have hx := G.geometry.diamond i (K.fleet.diamond_mono i G.geometry.eight
    (G.geometry.seam_diamond i s hl))
  (G.geometry.smoothD.place (G.geometry.seam_pass _ _ hl) hx).comp
    (f := fun l => (l, K.fleet.seam i s)) l (contDiffAt_id.prodMk contDiffAt_const)

theorem seam_tame (i) (s) (β : Budget) {l : Hy Label} (hl : Ev (K.fleet.size l < 12)) :
    AllJetAt β 1 (K.seam i s) l :=
  AllJetAt.of_compact (K.fleet.compact_labels G.geometry.width_pos 12)
    (fun z (h : K.fleet.size z ≤ 12) => G.seam_cd i s (lt_of_le_of_lt h (by norm_num))) (hl.mono fun h => h.le)

theorem phase_germ (ha : K.fleet.On i s l x)
    (hx : x ∈ K.fleet.diamond i K.fleet.maxT) :
    K.fleet.phase =ᶠ[𝓝 x] K.fleet.φ i s := by
  filter_upwards [G.geometry.near_on ha,
    (G.geometry.diamond_open i le_rfl).mem_nhds hx] with y ha hy
  exact G.geometry.phase_eq ha hy

/-! ## Uniqueness -/

theorem overlap_segment (hT : K.Range T) (ha : K.fleet.On i s l x)
    (hx : x ∈ K.overlap i T) (hτ : τ ∈ uIcc (K.fleet.seam i s) (x 0)) :
    K.fleet.Pass i s l τ ∧ K.fleet.place i l τ ∈ K.overlap i T := by
  have hs := G.seam_on i s ha.small
  have hs' := G.seam_overlap i s hT ha.small
  have hm : τ ∈ uIcc (K.seam i s l 0) (x 0) := hτ
  exact ⟨G.geometry.segment hs.toPass ha.toPass hm,
    G.geometry.through_diamond hs ha hm (G.top hT) hs'.1 hx.1,
    G.geometry.through_exterior hs ha hm hs'.2 hx.2⟩

theorem phase_unique (hT : K.Range T) {β γ : Budget} {f g : Hy PhaseFn}
    (hf : BoundedOn β (K.overlap i T ∩ K.lane i s 12) f)
    (hg : BoundedOn γ (K.overlap i T ∩ K.lane i s 12) g)
    (he : Ev (∀ x ∈ K.overlap i T ∩ K.lane i s 10,
      K.D K.fleet.phase f x = K.D K.fleet.phase g x))
    (hs : Ev (∀ l, K.fleet.size l < 10 → f (K.seam i s l) = g (K.seam i s l))) :
    Ev (EqOn f g (K.overlap i T ∩ K.lane i s 10)) := by
  filter_upwards [hf.smooth, hg.smooth, he, hs] with k hf hg he hs
  rintro x ⟨hx, l, ha, hl⟩
  rw [← ha.eq]
  let p := K.fleet.place i l
  refine unique_linear_ode (γ := fun t => f (p t)) (δ := fun t => g (p t))
    (b := fun t => -(K.tc (p t))⁻¹ * K.D K.fleet.phase f (p t)) (A := fun _ => 0)
    isPreconnected_uIcc continuousOn_const ?_ ?_
    (left_mem_uIcc (a := K.fleet.seam i s)) (hs l hl) right_mem_uIcc
  all_goals
    intro t ht
    obtain ⟨hp, hpt⟩ := G.overlap_segment hT ha hx ht
    have hz := G.overlap_zone hT hpt
    have hm : p t ∈ K.overlap i T ∩ K.lane i s 12 := ⟨hpt, l, hp.on, hl.trans (by norm_num)⟩
    rw [zero_apply, zero_add]
  · exact (G.phase_deriv hp hz ((hf _ hm).differentiableAt (by decide))).hasDerivWithinAt
  · rw [he _ ⟨hpt, l, hp.on, hl⟩]
    exact (G.phase_deriv hp hz ((hg _ hm).differentiableAt (by decide))).hasDerivWithinAt

omit G in
private theorem theta_unique {v w : WaveFn}
    (hv : ∀ θ, ContDiffAt ℝ ∞ v (x, θ))
    (hw : ∀ θ, ContDiffAt ℝ ∞ w (x, θ))
    (hvm : circleMean (fun θ => v (x, θ)) = 0)
    (hwm : circleMean (fun θ => w (x, θ)) = 0)
    (hd : ∀ θ, dTheta v (x, θ) = dTheta w (x, θ)) (θ : ℝ) :
    v (x, θ) = w (x, θ) := by
  have dv t := theta_deriv ((hv t).differentiableAt (by decide))
  have dw t := theta_deriv ((hw t).differentiableAt (by decide))
  have hz t : HasDerivAt (fun s => v (x, s) - w (x, s)) 0 t := by
    have h := (dv t).sub (dw t)
    rw [hd, sub_self] at h
    exact h
  have he : (fun t => v (x, t) - w (x, t)) = fun _ => v (x, θ) - w (x, θ) :=
    funext fun t => is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt)
      (fun u => (hz u).deriv) t θ
  apply sub_eq_zero.mp
  rw [← circleMean_const (v (x, θ) - w (x, θ)), ← he,
    circleMean_sub (continuous_iff_continuousAt.mpr (fun t => (dv t).continuousAt))
      (continuous_iff_continuousAt.mpr (fun t => (dw t).continuousAt)),
    hvm, hwm, sub_self]

omit G in
private theorem wave_off {T : ℝ} {β : Budget} {n : ℕ} {w : Hy WaveFn}
    (hw : K.WaveAt i T n β s w) :
    Ev (∀ z : V 4 × ℝ, z.1 ∈ K.overlap i T → z.1 ∉ K.lane i s 10 → w z = 0) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hn => ?_
  by_contra! h
  obtain ⟨l, hl, ha⟩ := hw.support z hz (ev_not.mpr h)
  have hm : Ev (K.fleet.size l < 10) :=
    hl.ev ((isOpen_lt (K.fleet.cd_size (m := ∞)).continuous continuous_const).mem_nhds
      (show K.fleet.size 0 < 10 by simp [Fleet.size]))
  apply ev_not.mp hn
  filter_upwards [ha, hm] with k ha hm using ⟨l, ha, hm⟩

theorem wave_unique (hT : K.Range T) {n m : ℕ} {β γ : Budget} {v w : Hy WaveFn}
    (hv : K.WaveAt i T n β s v) (hw : K.WaveAt i T m γ s w)
    (he : Ev (∀ z : V 4 × ℝ, z.1 ∈ K.overlap i T ∩ K.lane i s 10 →
      K.W K.fleet.phase v z = K.W K.fleet.phase w z))
    (hs : Ev (∀ l, K.fleet.size l < 10 →
      ∀ θ, v (K.seam i s l, θ) = w (K.seam i s l, θ))) :
    Ev (EqOn v w {z | z.1 ∈ K.overlap i T}) := by
  obtain ⟨_, hvm⟩ := hv.musical
  obtain ⟨_, hwm⟩ := hw.musical
  filter_upwards [wave_off hv, wave_off hw, hv.regular.smooth, hw.regular.smooth,
    hvm, hwm, he, hs] with k hov how hv hw hvm hwm he hs
  rintro ⟨x, θ⟩ hx
  by_cases h : x ∉ K.lane i s 10
  · rw [hov _ hx h, how _ hx h]
  obtain ⟨l, ha, hl⟩ := not_not.mp h
  refine theta_unique (fun _ => hv _ hx) (fun _ => hw _ hx)
    (hvm x hx).mean (hwm x hx).mean ?_ θ
  intro θ
  have heq : dTheta v (K.seam i s l, θ) = dTheta w (K.seam i s l, θ) := by
    have hm : (K.seam i s l, θ).1 ∈ K.overlap i T := G.seam_overlap i s hT ha.small
    have hder := theta_deriv ((hv (K.seam i s l, θ) hm).differentiableAt (by decide))
    rw [funext (hs l hl)] at hder
    exact hder.unique (theta_deriv ((hw _ hm).differentiableAt (by decide)))
  rw [← ha.eq]
  let p := K.fleet.place i l
  refine unique_linear_ode (γ := fun t => dTheta v (p t, θ)) (δ := fun t => dTheta w (p t, θ))
    (A := fun t => mulVecB (K.rate (p t)))
    (b := fun t => (K.tc (p t))⁻¹ • K.W K.fleet.phase v (p t, θ))
    isPreconnected_uIcc ?_ ?_ ?_ (left_mem_uIcc (a := K.fleet.seam i s)) heq right_mem_uIcc
  all_goals
    intro t ht
    obtain ⟨hp, hpt⟩ := G.overlap_segment hT ha hx ht
    have hz := G.overlap_zone hT hpt
  · exact (mulVecB.continuous.continuousAt.comp
      ((G.rate_cd hz hp.on.lanes).continuousAt.comp
        (G.geometry.place_deriv hp).continuousAt)).continuousWithinAt
  · exact (G.wave_deriv hp hz (hv (p t, θ) hpt)).hasDerivWithinAt
  · rw [he _ ⟨hpt, l, hp.on, hl⟩]
    exact (G.wave_deriv hp hz (hw (p t, θ) hpt)).hasDerivWithinAt

/-! ## Chart normalization -/

theorem jacmat_chart_det (i) {z} (hz : z ∈ dia K.fleet.maxT) :
    (jacmat (K.fleet.chart i) z).det ≠ 0 := by
  rw [← tx_sp z]
  exact (G.geometry.axis i _ (dia_time hz)).place_det (sp z)

theorem jacmat_inverse (hx : x ∈ K.fleet.diamond i K.fleet.maxT) :
    jacmat (K.fleet.toChart i) x = (jacmat (K.fleet.chart i) (K.fleet.toChart i x))⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [G.geometry.left_inv i hz]
  rw [← tx_sp z]
  exact (G.geometry.axis i _ (dia_time hz)).locate_jacmat (sp z)

theorem chart_psym (i t) (ht : |t| < K.fleet.maxT) :
    let x := K.fleet.center i t
    let J := jacmat (K.fleet.toChart i) x
    J * Reduced.psym (K.base x) * Jᵀ = K.psScale x • eta 4 := by
  have hz : tx t (0 : V 3) ∈ dia K.fleet.maxT := by simpa [dia] using ht
  have hx : K.fleet.center i t ∈ K.fleet.diamond i K.fleet.maxT :=
    ⟨_, hz, K.fleet.chart_center ..⟩
  have hs : Reduced.psym (K.base (K.fleet.center i t)) = _ :=
    G.psym_eq (G.geometry.diamond i hx)
  have he : K.fleet.toChart i (K.fleet.center i t) = tx t 0 := by
    rw [← K.fleet.chart_center, G.geometry.left_inv i hz]
  dsimp only
  rw [G.jacmat_inverse hx, he, hs, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev,
    ← mul_assoc]
  have ho := G.geometry.chart_ortho i t ht
  rw [pull] at ho
  rw [ho, inv_eta]

end Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
