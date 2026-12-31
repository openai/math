module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabCuspSlotAligning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Instantaneous optics on cusp lenses

Following Hc4, V.F2–3. TT screen algebra and smooth operations for the
indicial rank-two channel on each instantaneous slice, its behavior
under changes of frame scale and phase; and the divergence identity
identifying the comoving generator with Eulerian ray transport in the
appropriate density. Also, the pointwise splitting argument that converts
gauge and constraint decay estimates to a slow-fast decomposition
on two-sided time. Part of TransportAPI.
-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Stabilization
open SmoothBranching SmoothBranching.Cusp

open Stabilization.Branching.Frame SmoothBranching.Frame _root_.Set _root_.Filter SmoothBranching.Weyl Stabilization.Branching.WJ SmoothBranching.WJ Stabilization.Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

variable {θ : Turf} {w : View θ}

/-! ## Instantaneous screen algebra -/

open EAlg.Reduced SmoothBranching.Bichar
open _root_.Matrix

section
variable (h : w.Fine)
include h

theorem ray_ne : w.frame.ray.2 ≠ 0 := h.ok.normal_ne 0

theorem phase : Wav (EAlg.mat w.g) w.ζ := wav_spec h.good (ray_ne h)

theorem ζ_ne : w.ζ ≠ 0 := by
  intro e
  have hn := (phase h).neg
  rw [e, mulVec_zero] at hn
  exact lt_irrefl _ hn

theorem qnull : quadChar (body w.u) w.ζ = 0 := (phase h).null

theorem screen_ok : IsScreen w.g w.ζ w.screen :=
  let pos := h.ok.screen_pos h.good
  ⟨fun i => (pos.trans i).wav_dot _, pos.gram⟩

theorem mixed_neg : w.mixed < 0 := by
  rw [View.mixed, psym, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr h.good.den_pos) (phase h).neg

theorem jac_pos : 0 < w.jac := mul_pos h.ok.c_pos h.ok.positive.det

theorem thick_pos : 0 < w.thick :=
  Real.sqrt_pos_of_pos (mul_pos (jac_pos h) (neg_pos.mpr (mixed_neg h)))

theorem volume_pos : 0 < dvol w.g * den w.u :=
  mul_pos (dvol_pos h.good.det_ne) h.good.den_pos

theorem rho_pos : 0 < w.ρ :=
  mul_pos (mul_pos (thick_pos h) (Real.exp_pos _)) (Real.sqrt_pos_of_pos (volume_pos h))

theorem lor_gauge : w.lor * w.gauge = 0 :=
  sC_sJ_zero h.good (qnull h)

theorem lor_J : w.lor * w.J = 0 := by
  rw [View.J, Matrix.mul_add, ← Matrix.mul_assoc, lor_gauge h, Matrix.zero_mul, add_zero,
    View.bare, View.lor, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    sC_proj1 h.good (ζ_ne h) (qnull h), Matrix.zero_mul, Matrix.zero_mul, smul_zero]

theorem proj2_J : proj2 w.u w.ζ * w.J = 0 := by
  change (backC w.u w.ζ * w.lor) * _ = _
  rw [Matrix.mul_assoc, lor_J h, Matrix.mul_zero]

theorem π_gauge : w.π * w.gauge = 0 := by
  rw [View.π, View.gauge, Matrix.smul_mul, Matrix.mul_assoc, lift_sJ h.good, ← Matrix.mul_assoc,
    screen_symGauge (screen_ok h).trans, Matrix.zero_mul, smul_zero]

theorem back_gauge : w.back * w.gauge = 1 := backJ_sJ h.good (ζ_ne h)

theorem back_J : w.back * w.J = w.Z := by
  have he : w.back * proj0 w.u w.ζ = w.back := by
    change _ * (w.gauge * w.back) = _
    rw [← Matrix.mul_assoc, back_gauge h, Matrix.one_mul]
  have hz : w.back * proj1 w.u w.ζ = 0 := by
    rw [← he, Matrix.mul_assoc, proj01 h.good (ζ_ne h) (qnull h), Matrix.mul_zero]
  rw [View.J, Matrix.mul_add, ← Matrix.mul_assoc, back_gauge h, Matrix.one_mul, View.bare,
    Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz,
    Matrix.zero_mul, Matrix.zero_mul, smul_zero, zero_add]

theorem π_J : w.π * w.J = 1 := by
  let p := (lift w.u)⁻¹ * polar w.g w.screen
  have hp : lift w.u * p = polar w.g w.screen := by
    rw [show p = (lift w.u)⁻¹ * _ from rfl, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (lift_det h.good)), Matrix.one_mul]
  have hl : w.lor * p = 0 := by
    rw [View.lor, sC, Matrix.mul_assoc, hp]
    exact (screen_ok h).lorenz_polar h.good.det_ne
  have hz : proj2 w.u w.ζ * p = 0 := by
    change (backC w.u w.ζ * w.lor) * p = _
    rw [Matrix.mul_assoc, hl, Matrix.mul_zero]
  have hj : proj1 w.u w.ζ * p = p - w.gauge * w.back * p := by
    rw [proj1, Matrix.sub_mul, hz, sub_zero, Matrix.sub_mul, Matrix.one_mul]; rfl
  rw [View.J, Matrix.mul_add, ← Matrix.mul_assoc, π_gauge h, Matrix.zero_mul, add_zero,
    View.bare, Matrix.mul_smul, Matrix.mul_assoc, ← show p = (lift w.u)⁻¹ * _ from rfl, hj,
    Matrix.mul_sub, ← Matrix.mul_assoc _ _ p, ← Matrix.mul_assoc _ w.gauge, π_gauge h, Matrix.zero_mul,
    Matrix.zero_mul, sub_zero, View.π, Matrix.smul_mul, Matrix.mul_assoc, hp,
    (screen_ok h).screen_polar, inv_smul_smul₀ (rho_pos h).ne']

theorem gauge_of (v : Ten ℝ) (hl : w.lor *ᵥ v = 0) (hπ : w.π *ᵥ v = 0) :
    w.gauge *ᵥ w.back *ᵥ v = v := by
  have hv : lorenz w.g w.ζ *ᵥ lift w.u *ᵥ v = 0 := by rw [mulVec_mulVec]; exact hl
  obtain ⟨z,hz⟩ := (screen_ok h).decompose h.good.det_ne (ζ_ne h) (qnull h) hv
  rw [View.π, smul_mulVec, ← mulVec_mulVec, smul_eq_zero] at hπ
  rw [hπ.resolve_left (rho_pos h).ne', mulVec_zero, add_zero] at hz
  let G := EAlg.mat w.g
  let x := G⁻¹ *ᵥ z
  have hx : G *ᵥ x = z := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv G (isUnit_iff_ne_zero.mpr h.good.det_ne), one_mulVec]
  have hlift : lift w.u *ᵥ v = lift w.u *ᵥ w.gauge *ᵥ x := by
    rw [View.gauge, mulVec_mulVec, lift_sJ h.good, ← mulVec_mulVec, hz, ← hx]
    rfl
  have he := congrArg ((lift w.u)⁻¹ *ᵥ ·) hlift
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (lift_det h.good)),
    one_mulVec, one_mulVec] at he
  rw [he, mulVec_mulVec _ w.back, back_gauge h, one_mulVec]

theorem gram : w.Jᵀ * tt w.u * w.J = (w.ρ ^ 2)⁻¹ • 1 := by
  have hv (x) : lorenz w.g w.ζ *ᵥ lift w.u *ᵥ w.J *ᵥ x = 0 := by
    rw [mulVec_mulVec]
    change w.lor *ᵥ w.J *ᵥ x = _
    rw [mulVec_mulVec, lor_J h, zero_mulVec]
  have he (x) : EAlg.screen w.screen *ᵥ lift w.u *ᵥ w.J *ᵥ x = w.ρ⁻¹ • x := by
    have hp : w.π *ᵥ w.J *ᵥ x = x := by rw [mulVec_mulVec, π_J h, one_mulVec]
    rw [View.π, smul_mulVec, ← mulVec_mulVec] at hp
    conv_rhs => rw [← hp, inv_smul_smul₀ (rho_pos h).ne']
  have hh (x y) : x ⬝ᵥ (w.Jᵀ * tt w.u * w.J) *ᵥ y =
      x ⬝ᵥ ((w.ρ ^ 2)⁻¹ • (1 : Mat 2 2)) *ᵥ y := by
    have hs := (screen_ok h).dewitt_dot h.good.det_ne (ζ_ne h) (qnull h) (hv x) (hv y)
    rw [he, he] at hs
    simp only [tt, ← mulVec_mulVec, smul_mulVec, one_mulVec]
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_smul, dotProduct_mulVec, vecMul_transpose]
    change (dvol w.g)⁻¹ • ((lift w.u *ᵥ w.J *ᵥ x) ⬝ᵥ dewitt w.g *ᵥ _) = _
    rw [hs, smul_eq_mul, inv_mul_cancel_left₀ (dvol_pos (g := w.g) h.good.det_ne).ne']
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  apply ext_of_mulVec_single
  intro j
  funext i
  simpa only [single_dotProduct, one_mul] using hh (Pi.single i 1) (Pi.single j 1)

theorem facts : w.LiftFacts :=
  ⟨mixed_neg h, jac_pos h, thick_pos h, rho_pos h, screen_ok h, lor_gauge h, lor_J h, proj2_J h,
    gram h, π_gauge h, π_J h, back_gauge h, back_J h, gauge_of h⟩

end

theorem cd_jac : ContDiffAt ℝ ∞ View.jac w := by
  have d : ContDiffAt ℝ ∞ View.frame w := contDiffAt_snd.fst.fst
  exact (Slot.contDiff_c.comp_contDiffAt w d).mul
    (Slot.contDiff_A.comp_contDiffAt w d).matrix_det

theorem cd_Z : ContDiffAt ℝ ∞ View.Z w :=
  contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp
    (contDiffAt_pi.mp ((contDiffAt_id (x := w)).snd.fst.snd.fst) i) j

theorem smooth (h : w.Fine) : w.Smooth := by
  have df : ContDiffAt ℝ ∞ View.frame w := contDiffAt_snd.fst.fst
  have du : ContDiffAt ℝ ∞ View.u w := contDiffAt_snd.snd
  have dg : ContDiffAt ℝ ∞ View.g w := body_cd du
  have dm := EAlg.mat.contDiff.comp_contDiffAt w dg
  have dz :=
    (cd_wav h.good (ray_ne h)).slotComp (dm.prodMk (Slot.cd_ray df h.ok).snd) rfl
  change ContDiffAt ℝ ∞ View.ζ w at dz
  have ds :=
    (Slot.cd_screen h.ok h.good).slotComp (df.prodMk dm) rfl
  change ContDiffAt ℝ ∞ View.screen w at ds
  have dx :=
    contDiffAt_pi.mp ((psym_cd du h.good).matrix_mulVec dz) 0
  change ContDiffAt ℝ ∞ View.mixed w at dx
  have dt :=
    (cd_jac.mul dx.neg).sqrt (mul_pos (jac_pos h) (neg_pos.mpr (mixed_neg h))).ne'
  change ContDiffAt ℝ ∞ View.thick w at dt
  have dv := ((dvol_cd dg h.good.det_ne).mul (den_cd du h.good)).sqrt (volume_pos h).ne'
  have dr := (dt.mul
    (sizeL.contDiff.comp_contDiffAt w du).exp).mul dv
  change ContDiffAt ℝ ∞ View.ρ w at dr
  have db := (dr.inv (rho_pos h).ne').smul
    (((proj1_cd du dz h.good (ζ_ne h)).matrix_mul
      ((lift_cd du).matrix_inv (lift_det h.good))).matrix_mul (polar_cd dg ds))
  change ContDiffAt ℝ ∞ View.bare w at db
  have dp := dr.smul ((screen_cd ds).matrix_mul (lift_cd du))
  have dj := db.add ((sJ_cd du dz h.good).matrix_mul cd_Z)
  exact ⟨dz, ds, sC_cd du dz h.good, sJ_cd du dz h.good, backJ_cd du dz h.good (ζ_ne h),
    dx, dt, dr, dp, dj⟩

/-! ## Dilation of the screen, phase, and density -/

theorem normal_dilate {a : ℕ} {s : Slot a} {d : Rates} (hs : s.OK) (hd : d.normsOK) :
    (s.dilate d).normal 0 = d.κ⁻¹ • s.normal 0 := by
  let z := s.dilate d
  have ho := hs.dilate hd
  let L : V 3 →L[ℝ] V 3 := ContinuousLinearMap.mul ℝ _ d.speed
  have he : z.X = s.X ∘ L := funext (s.dilate_X d)
  have hf := (s.diff_X (L 0)).hasFDerivAt.comp 0 L.hasFDerivAt
  rw [← he, map_zero] at hf
  have hk : 0 < d.κ := hd 0
  have ha (v) : z.normal 0 ⬝ᵥ z.DX 0 *ᵥ v = (d.κ⁻¹ • s.normal 0) ⬝ᵥ z.DX 0 *ᵥ v := by
    have hx : z.DX 0 *ᵥ v = s.DX 0 *ᵥ (L v) := by
      rw [Slot.DX, jacmat_mulVec, hf.fderiv, Slot.DX, jacmat_mulVec]; rfl
    have h₁ := ho.normal_dot 0 v
    have h₂ := hs.normal_dot 0 (L v)
    rw [sp_zero] at h₁ h₂
    change z.normal 0 ⬝ᵥ z.DX 0 *ᵥ v = _ at h₁
    rw [h₁, hx, smul_dotProduct, h₂]
    exact (inv_mul_cancel_left₀ hk.ne' (v 0)).symm
  funext i
  have hh := ha ((z.DX 0)⁻¹ *ᵥ Pi.single i 1)
  rwa [mulVec_mulVec, mul_nonsing_inv _ (ho.unit_DX 0), one_mulVec,
    dotProduct_single, dotProduct_single, mul_one, mul_one] at hh

theorem slope_dilate {a : ℕ} {s : Slot a} {d : Rates} (hs : s.OK) (hd : d.normsOK) :
    (s.dilate d).slope = s.slope := by
  have he := congrArg sp (normal_dilate hs hd)
  rw [Slot.sp_normal, Slot.dilate_c, sp_smul, Slot.sp_normal, _root_.mul_inv_rev, smul_smul] at he
  have hk : 0 < d.κ := hd 0
  exact smul_right_injective _ (mul_ne_zero (inv_ne_zero hk.ne') (inv_ne_zero hs.c_pos.ne')) he

theorem screen_rot (e : Spin.Pair) (x : ℝ) :
    EAlg.screen (Spin.rot e (Spin.cis x)) = Rotate.R (-(2*x)) * EAlg.screen e := by
  have e₀ : Spin.rot e (Spin.cis x) 0 = Real.cos x • e 0 + Real.sin x • e 1 := by
    simp [Spin.rot, Spin.vec, Spin.cis]
  have e₁ : Spin.rot e (Spin.cis x) 1 = -Real.sin x • e 0 + Real.cos x • e 1 := by
    simp [Spin.rot, Spin.vec, Spin.cis]
  have he (h : Ten ℝ) : e 1 ⬝ᵥ EAlg.mat h *ᵥ e 0 = e 0 ⬝ᵥ EAlg.mat h *ᵥ e 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_mat h).eq, dotProduct_comm]
  apply ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, screen_mulVec, screen_mulVec]
  funext i
  conv_rhs => rw [mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [e₀,e₁, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, he, two_mul, Real.sin_add, Real.cos_add,
    -neg_smul] <;> ring

theorem recalibrate (h : w.Fine) {d : Rates} (hd : d.normsOK) {v : View θ} {c : ℝ}
    (hf : v.frame = w.frame.dilate d) (hu : v.u = w.u + c • scale) :
    v.lor = d.κ⁻¹ • w.lor ∧
    v.π = ((Real.exp c * Real.sqrt (d.b 0 * d.b 1)) • Rotate.R (-(2*d.ω))) * w.π := by
  have hk : 0 < d.κ := hd 0
  have hb : 0 < d.b 0 * d.b 1 := mul_pos (hd 1) (hd 2)
  have hg : body v.u = body w.u := by rw [hu, body_shift]
  have eg : v.g = w.g := hg
  have ei : invG v.u = invG w.u := by rw [invG, hg]; rfl
  have ed : den v.u = den w.u := by rw [den, ei]; rfl
  have el : lift v.u = lift w.u := by rw [hu, lift_shift]
  have ez : v.ζ = d.κ⁻¹ • w.ζ := by
    rw [View.ζ, hf, Slot.ray, eg]
    dsimp only
    rw [normal_dilate h.ok hd, wav_smul _ _ (inv_nonneg.mpr hk.le)]; rfl
  constructor
  · rw [View.lor, ez, sC_smul, sC, hg, el]; rfl
  have em : v.mixed = d.κ⁻¹ * w.mixed := by
    rw [View.mixed, ez, psym, ei, ed, mulVec_smul, Pi.smul_apply, smul_eq_mul]; rfl
  have ej : v.jac = (d.b 0 * d.b 1) * d.κ * w.jac := by
    simp [View.jac, hf, det_mul]
    ring
  have et : v.thick = Real.sqrt (d.b 0 * d.b 1) * w.thick := by
    rw [View.thick, View.thick, em, ej, ← Real.sqrt_mul hb.le]
    congr 1
    field_simp
  have er : v.ρ = (Real.exp c * Real.sqrt (d.b 0 * d.b 1)) * w.ρ := by
    rw [View.ρ, View.ρ, et, eg, ed, hu, size_shift, Real.exp_add]
    ring
  have es : v.screen = Spin.rot w.screen (Spin.cis d.ω) := by
    rw [View.screen, hf, eg, Slot.screen, slope_dilate h.ok hd, Slot.dilate_spin,
      Frame.screen_add]
    rfl
  rw [View.π, er, es, screen_rot, el, Matrix.mul_assoc, View.π,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Integrate the precomposition tangent by a line of dilations. -/
theorem dial_frame {a : ℕ} (ha : 1 ≤ a) {s u : Slot a} (h : s.OK) {d : Rates}
    (hd : ∀ x, (s.pre u).X x = d.speed * x) (hs : u.spin = d.ω) :
    HasDerivAt (fun t : ℝ => s.dilate (unitNorms + t • d)) u 0 := by
  let D (t : ℝ) := unitNorms + t • d
  have e : (D 0).speed = 1 := by
    rw [show D 0 = unitNorms by simp [D]]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  let f (t) := s.dilate (D t)
  have hc : ContDiffAt ℝ 1 f 0 :=
    Slot.cd_dilate contDiffAt_const (cd_affine ..)
  have hf := (hc.differentiableAt (by simp)).hasDerivAt
  suffices hr : deriv f 0 = u by exact hr ▸ hf
  apply Slot.ext_X
  · funext x
    have hg : HasDerivAt (fun t => (D t).speed * x) (d.speed * x) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      change HasDerivAt (fun t => (D t).speed i * x i) _ _
      have hh : HasDerivAt (fun t => (D t).speed i) (d.speed i) 0 := by
        cases i using Fin.cases with
        | zero => exact hd_line unitNorms.κ d.κ
        | succ j => exact hd_line (unitNorms.b j) (d.b j)
      exact hh.mul_const _
    have hdx := d_comp (s.diff_X x) hg (by rw [e, one_mul])
    rw [← jacmat_mulVec] at hdx
    have hx := h.DX_mul_pre ha u x
    rw [hd] at hx
    rw [← hx]
    exact hd_eq (lin_hasDerivAt (Slot.lin_X x) hf) hdx (.of_forall fun t => s.dilate_X ..)
  · rw [hs]
    exact (lin_hasDerivAt Slot.lin_spin hf).unique ((hd_line unitNorms.ω d.ω).const_add s.spin)

theorem dial_weight (d : Rates) (c : ℝ) :
    let D (t : ℝ) := unitNorms + t • d
    HasDerivAt (fun t =>
      (Real.exp (t*c) * Real.sqrt ((D t).b 0 * (D t).b 1)) • Rotate.R (-(2*(D t).ω)))
      (View.change c d) 0 := by
  intro D
  have e : D 0 = unitNorms := by simp [D]
  have eb (i) : (D 0).b i = 1 := by rw [e]; rfl
  have ew : (D 0).ω = 0 := by rw [e]; rfl
  have hb (i) : HasDerivAt (fun t => (D t).b i) (d.b i) 0 := hd_line _ _
  have hw : HasDerivAt (fun t => (D t).ω) d.ω 0 := hd_line _ _
  have hz : (D 0).b 0 * (D 0).b 1 ≠ 0 := by simp [eb]
  have hr := (Rotate.hasDerivAt_R (-(2*(D 0).ω))).scomp 0 (hw.const_mul 2).neg
  have he := ((((hasDerivAt_id' 0).mul_const c).exp).mul (((hb 0).mul (hb 1)).sqrt hz)).smul hr
  simp [Function.comp_def, eb, ew] at he
  rw [View.change, sub_eq_add_neg, add_comm]
  exact he

theorem dial_detect {M : Mat 10 2} {c d}
    (hm : w.π * M = -View.change c d) (hs : ∀ i, d.speed i = 0) (hz : M = 0) :
    c = 0 ∧ d.ω = 0 := by
  have eb (i) : d.b i = 0 := hs i.succ
  rw [hz, Matrix.mul_zero] at hm
  have h₁ := congrArg (fun z : Mat 2 2 => z 0 0) hm.symm
  have h₂ := congrArg (fun z : Mat 2 2 => z 1 0) hm.symm
  simp [View.change, eb] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem dial (hθ : θ.Valid) (h : w.Fine) {v : View θ} {d : Rates} {c : ℝ}
    (hu : v.u = c • scale) (hd : ∀ x, (w.frame.pre v.frame).X x = d.speed * x)
    (hs : v.frame.spin = d.ω) : w.DialFacts v c d := by
  let D (t : ℝ) := unitNorms + t • d
  let z (t : ℝ) : View θ :=
    (w.r + t • v.r, (w.frame.dilate (D t), w.q.wave + t • v.q.wave), w.u + t • v.u)
  have hz : HasDerivAt z v 0 :=
    (hd_line w.r _).prodMk (((dial_frame ((by decide : 1 ≤ 2).trans (room hθ).1)
      h.ok hd hs).prodMk (hd_line w.q.wave _)).prodMk (hd_line w.u _))
  have e : z 0 = w := by simp [z, D, Slot.dilate_unit]
  let weight (t : ℝ) :=
    (Real.exp (t*c) * Real.sqrt ((D t).b 0 * (D t).b 1)) • Rotate.R (-(2*(D t).ω))
  have hw : HasDerivAt weight (View.change c d) 0 := dial_weight d c
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), w.lor * (z t).J = 0 ∧ (z t).π * (z t).J = 1 ∧
      (z t).π = weight t * w.π := by
    have hok : (D 0).normsOK := by simpa [D] using unitNorms_OK
    have hf : (z 0).Fine := by rwa [e]
    filter_upwards [hz.continuousAt.eventually hf.eventually,
      (hd_line _ _).continuousAt.eventually hok.eventually] with t ht ho
    have he : (z t).u = w.u + (t*c) • scale := by
      change w.u + t • v.u = _
      rw [hu, smul_smul]
    have hr := recalibrate h ho (v := z t) rfl he
    have hl := lor_J ht
    rw [hr.1, Matrix.smul_mul, smul_eq_zero] at hl
    exact ⟨hl.resolve_left (inv_ne_zero (ho 0).ne'), π_J ht, hr.2⟩
  have hp := (smooth h).cd_π.slotHD hz e
  have hj := (smooth h).cd_J.slotHD hz e
  have pe := hd_eq hp (hw.matrix_mul (hasDerivAt_const _ w.π)) (hn.mono fun _ h => h.2.2)
  rw [Matrix.mul_zero, add_zero] at pe
  have pj := hd_eq (hp.matrix_mul hj) (hasDerivAt_const _ 1) (hn.mono fun _ h => h.2.1)
  rw [pe, e, Matrix.mul_assoc, π_J h, Matrix.mul_one] at pj
  have me := eq_neg_of_add_eq_zero_right pj
  refine ⟨pe, ?_, me, dial_detect me⟩
  have he := hd_eq ((hasDerivAt_const _ w.lor).matrix_mul hj) (hasDerivAt_const _ 0)
    (hn.mono fun _ h => h.1)
  rwa [Matrix.zero_mul, zero_add] at he

/-! ## Piola calculation

We apply the divergence transformation just to the flux vector
obtained by contracting the principal coefficient against the phase.
This turns the Hessian term of the pushed operator into exactly the
missing contribution to the Eulerian divergence.
-/

namespace Piola

variable {n : ℕ}

def divergence (v : V n → V n) (x : V n) := (jacmat v x).trace

theorem jac_symm {f : V n → V n} {x : V n} (hf : ContDiffAt ℝ 2 f x) (u v : V n) :
    fderiv ℝ (jacmat f) x u *ᵥ v = fderiv ℝ (jacmat f) x v *ᵥ u := by
  have hd := (hf.jacmat (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by simp)
  have he := ((matCL n n).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [show ⇑(matCL n n) ∘ jacmat f = fderiv ℝ f from funext (matCL_jacmat f)] at he
  have hs := hf.isSymmSndFDerivAt (by simp) u v
  rw [he] at hs
  exact hs

theorem piola {f v e : V n → V n} {x : V n} (hf : ContDiffAt ℝ 2 f x)
    (hdet : (jacmat f x).det ≠ 0)
    (hv : DifferentiableAt ℝ v x) (hd : DifferentiableAt ℝ e (f x))
    (he : ∀ᶠ y in 𝓝 x, e (f y) = jacmat f y *ᵥ v y) :
    divergence e (f x) = divergence v x +
      fderiv ℝ (det ∘ jacmat f) x (v x) / (jacmat f x).det := by
  have hj := (hf.jacmat (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by simp)
  have hm : jacmat e (f x) * jacmat f x =
      fderiv ℝ (jacmat f) x (v x) + jacmat f x * jacmat v x := by
    have he' : e ∘ f =ᶠ[𝓝 x] fun y => jacmat f y *ᵥ v y := he
    rw [← jacmat_comp hd (hf.differentiableAt (by simp)), he'.jacmat_eq]
    apply ext_of_mulVec_single
    intro j
    rw [jacmat_mulVec, add_mulVec, jac_symm hf (v x), ← mulVec_mulVec, jacmat_mulVec v]
    exact pd_matrix_mulVec hj hv
  have ht := congrArg (fun A => ((jacmat f x)⁻¹ * A).trace) hm
  rw [← Matrix.mul_assoc, trace_mul_cycle, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mul, trace_add] at ht
  unfold divergence
  rw [ht, ((differentiable_det _).hasFDerivAt.comp x hj.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, fderiv_det_apply_of_ne_zero hdet,
    mul_div_cancel_left₀ _ hdet, add_comm]

variable {I : Type} {l : V 4 → LC I ℝ} {x : V 4} {g : V 4 → V 4}

def ph (g : V 4 → V 4) (x : V 4) : V 4 := fun i => pd i g x 1

def flux (l : V 4 → LC I ℝ) (g : V 4 → V 4) (x : V 4) : V 4 :=
  (l x).a *ᵥ ph g x

theorem ph_eq : ph g x = (jacmat g x)ᵀ *ᵥ Pi.single 1 1 := by
  rw [mulVec_single_one]
  rfl

theorem diff_ph (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (ph g) x := by
  rw [show ph g = _ from funext fun x => ph_eq]
  exact ((hg.jacmat (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt
    (by simp)).matrix_transpose.matrix_mulVec (differentiableAt_const _)

theorem diff_flux (hg : ContDiffAt ℝ 2 g x)
    (hl : DifferentiableAt ℝ (fun z => (l z).a) x) :
    DifferentiableAt ℝ (flux l g) x :=
  hl.matrix_mulVec (diff_ph hg)

/-- The comoving subprincipal numerator is obtained from the divergence
of a single Eulerian current. The Hessian terms cancel. -/
theorem numerator [DecidableEq I] (hg : ContDiffAt ℝ 2 g x)
    (hl : DifferentiableAt ℝ (fun z => (l z).a) x) :
    (LC.divA l x ⬝ᵥ ph g x) • 1 - (∑ i, ph g x i • (l x).b i) =
      divergence (flux l g) x • 1 - ((l x).push (j2 g x)).b 1 := by
  have hd := diff_ph hg
  have he (i j) : pd i (ph g) x j = hess g x i j 1 := by
    rw [← pd_apply hd]
    exact pd_apply ((hg.pd j (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by simp)) 1
  have hdiv : divergence (flux l g) x =
      LC.divA l x ⬝ᵥ ph g x + boxJet (l x).a (hess g x) 1 := by
    unfold flux
    simp only [divergence, trace, diag_apply, jacmat_apply, pd_matrix_mulVec hl hd,
      Pi.add_apply, Finset.sum_add_distrib]
    simp only [mulVec, dotProduct, LC.divA, boxJet, Finset.sum_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, he]
    rw [Finset.sum_comm]
  rw [hdiv, add_smul]
  exact (add_sub_add_right_eq_sub _ _ _).symm

end Piola

/-! ## Classical regularity along the channel

Everything except the lifting correction itself (and laws referencing it)
ignores the wave slots; this matters since no regularity of those slots is
needed for alignment or its estimates. We canonically reset them in lens
reads.
-/

variable {i : Input θ} {T : Set ℝ} {t : ℝ}

def blank (i : Input θ) := i.setWave 0

def base (i : Input θ) := (blank i).view

def baseJ (i : Input θ) (t : ℝ) := (base i t).J

theorem blank_lamp (h : i.Lamp T) : (blank i).Lamp T := lamp_setWave h _

theorem base_fine (h : i.Lamp T) (ht : t ∈ T) : (base i t).Fine :=
  (at_of (blank_lamp h).toBase ht).fine

theorem J_eq (i : Input θ) (t) : i.J t = baseJ i t + i.gauge t * i.Z t := by
  have hz : (base i t).Z = 0 := rfl
  rw [baseJ, View.J, hz, Matrix.mul_zero, add_zero]
  rfl

theorem cd_lens_blank (h : i.Lamp T) (ht : t ∈ T) {n : ℕ} (hn : 2+n ≤ buffer θ) :
    ContDiffAt ℝ 2 ((blank i).lens n) t := by
  have hq : ContDiffAt ℝ ((2:ℕ):ℕ∞ω) (blank i).q t :=
    (h.fclass _ ht).prodMk contDiffAt_const
  have hd := Input.cd_lens ((at_of (blank_lamp h).toBase ht).c hn) hq
  simpa only [Nat.cast_ofNat] using hd

theorem diff_base (hθ : θ.Valid) (h : i.Lamp T) (ht : t ∈ T) :
    DifferentiableAt ℝ (base i) t := by
  have h₀ := buffer_room hθ
  have hc := Lens.cd_view.comp_contDiffAt t (cd_lens_blank h ht (n := 0) (by omega))
  simp only [Function.comp_def, Input.view_lens] at hc
  exact hc.differentiableAt (by simp)

def volume (i : Input θ) (t : ℝ) := (i.view t).jac
def mixcoeff (i : Input θ) (t : ℝ) := (i.view t).mixed
def phaseCurve (i : Input θ) (t : ℝ) := (i.view t).ζ
def rhoCurve (i : Input θ) (t : ℝ) := (i.view t).ρ

structure Walk (i : Input θ) (t : ℝ) : Prop where
  volume : DifferentiableAt ℝ (SlotDesk.volume i) t
  mix : DifferentiableAt ℝ (mixcoeff i) t
  factor : DifferentiableAt ℝ i.kFactor t
  phase : DifferentiableAt ℝ (phaseCurve i) t
  rho : DifferentiableAt ℝ (rhoCurve i) t
  lor : DifferentiableAt ℝ i.lor t
  gauge : DifferentiableAt ℝ i.gauge t
  back : DifferentiableAt ℝ i.back t
  π : DifferentiableAt ℝ i.π t
  bare : DifferentiableAt ℝ (baseJ i) t

theorem factor_pos (h : At i t) : 0 < i.kFactor t :=
  mul_pos (Real.exp_pos _) (thick_pos h.fine)

theorem walk (hθ : θ.Valid) (h : i.Lamp T) (ht : t ∈ T) : Walk i t := by
  have hd := diff_base hθ h ht
  have hc := smooth (base_fine h ht)
  have djac := ((cd_jac (w := base i t)).differentiableAt (by simp)).comp t hd
  have dmixed := (hc.cd_mixed.differentiableAt (by simp)).comp t hd
  have dthick := (hc.cd_thick.differentiableAt (by simp)).comp t hd
  have dζ := (hc.cd_ζ.differentiableAt (by simp)).comp t hd
  have dρ := (hc.cd_ρ.differentiableAt (by simp)).comp t hd
  have dlor := (hc.cd_lor.differentiableAt (by simp)).comp t hd
  have dgauge := (hc.cd_gauge.differentiableAt (by simp)).comp t hd
  have dback := (hc.cd_back.differentiableAt (by simp)).comp t hd
  have dπ := (hc.cd_π.differentiableAt (by simp)).comp t hd
  have dJ := (hc.cd_J.differentiableAt (by simp)).comp t hd
  have dfac := Real.differentiableAt_exp.mul dthick
  exact ⟨djac, dmixed, dfac, dζ, dρ, dlor, dgauge, dback, dπ, dJ⟩

theorem log_factor (hi : At i t) (hw : Walk i t) :
    deriv i.kFactor t / i.kFactor t =
      1 + (deriv (volume i) t / volume i t + deriv (mixcoeff i) t / mixcoeff i t)/2 := by
  have hp : 0 < volume i t := jac_pos hi.fine
  have hm : mixcoeff i t < 0 := mixed_neg hi.fine
  have hz := mul_pos hp (neg_pos.mpr hm)
  let s := Real.sqrt (volume i t * -mixcoeff i t)
  have hs : s ^ 2 = volume i t * -mixcoeff i t := Real.sq_sqrt hz.le
  have hs' : 0 < s := Real.sqrt_pos_of_pos hz
  have hd := (Real.hasDerivAt_exp t).mul
    ((hw.volume.hasDerivAt.mul hw.mix.hasDerivAt.neg).sqrt hz.ne')
  rw [hw.factor.hasDerivAt.unique hd]
  change (Real.exp t * s + Real.exp t *
    ((deriv (volume i) t * -mixcoeff i t + volume i t * -deriv (mixcoeff i) t)/(2*s)))
    / (Real.exp t * s) = _
  field_simp [hm.ne]
  rw [hs]
  ring

namespace Piola

def pole (i : Input θ) (x : V 4) : V 4 :=
  (i.alc x).a *ᵥ Pi.single 1 1

theorem pole_entry (i : Input θ) (x j) : pole i x j = (i.alc x).a j 1 := by
  rw [pole, mulVec_single_one]
  rfl

theorem pole_tip (h : i.AlignedSlice t) :
    pole i (tx t 0) = mixcoeff i t • Pi.single 0 1 := by
  funext j
  rw [pole_entry, Pi.smul_apply]
  cases j using Fin.cases with
  | zero =>
    rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    exact h.mixed
  | succ j =>
    rw [Pi.single_eq_of_ne j.succ_ne_zero, smul_zero]
    cases j using Fin.cases with
    | zero => exact h.pattern.vv
    | succ j => exact h.pattern.mixed j

theorem divergence_tip (hT : Span T) (ha : ∀ t ∈ T, i.AlignedSlice t) (ht : t ∈ T)
    (hw : Walk i t)
    (hp : DifferentiableAt ℝ (pole i) (tx t 0)) :
    divergence (pole i) (tx t 0) = deriv (mixcoeff i) t + 2 * i.r.κ * mixcoeff i t +
      (i.r.b 0 + i.r.b 1) * mixcoeff i t := by
  have ha₀ := ha _ ht
  have hm : (i.alc (tx t 0)).a 0 1 = mixcoeff i t := ha₀.mixed
  have hdp (j) : DifferentiableAt ℝ (fun y => pole i y j) (tx t 0) :=
    differentiableAt_pi.mp hp j
  have h₀ : pd 0 (pole i) (tx t 0) 0 = deriv (mixcoeff i) t := by
    rw [← pd_apply hp]
    exact hd_agree hT ht (hasDerivAt_tx_left (hdp 0)) hw.mix.hasDerivAt
      (fun _ hx => (pole_entry ..).trans (ha _ hx).mixed)
  have hs (j : Fin 3) : pd j.succ (pole i) (tx t 0) j.succ =
      pd j (fun y => (i.alc (tx t y)).a j.succ 1) 0 := by
    rw [← pd_apply hp, ← pd_tx_right (hdp j.succ)]
    simp only [pole_entry]
  have h₁ : pd (0:Fin 3).succ (pole i) (tx t 0) (0:Fin 3).succ = 2 * i.r.κ * mixcoeff i t := by
    rw [hs, ← hm]; exact ha₀.pattern.radial
  have h₂ (j : Fin 2) : pd j.succ.succ (pole i) (tx t 0) j.succ.succ = i.r.b j * mixcoeff i t := by
    rw [hs, ha₀.pattern.diag, hm, ite_eq_left rfl]
  change ∑ j : Fin 4, pd j (pole i) (tx t 0) j = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two, h₀, h₁, h₂, h₂]
  ring

variable {I : Type} {l : V 4 → LC I ℝ}

theorem chart_tip : chart i.frame (tx t 0) = i.tip t :=
  chart_tx _ _ _

theorem det_tip (hd : DifferentiableAt ℝ i.frame t) :
    (jacmat (chart i.frame) (tx t 0)).det = volume i t := by
  rw [jac_chart_tx hd.hasDerivAt, Slot.det_Xjet]
  rfl

theorem pole_flux {y : V 4} (he : (l (chart i.frame y)).a = (i.lc (chart i.frame y)).a) :
    pole i y = jacmat (unchart i.frame) (chart i.frame y) *ᵥ
      flux l (unchart i.frame) (chart i.frame y) := by
  simp only [pole, flux, alc_a, ph_eq, he, mulVec_mulVec, Matrix.mul_assoc]

theorem pole_flux_inv {y : V 4} (hd : DifferentiableAt ℝ i.frame (y 0)) (ho : (i.frame (y 0)).OK)
    (he : (l (chart i.frame y)).a = (i.lc (chart i.frame y)).a) :
    flux l (unchart i.frame) (chart i.frame y) = jacmat (chart i.frame) y *ᵥ pole i y := by
  rw [pole_flux he, mulVec_mulVec, jac_chart hd.hasDerivAt, jac_unchart hd.hasDerivAt ho,
    mul_nonsing_inv _ (ho.unit_Xjet ..), one_mulVec]

theorem div_flux (hT : Span T) (ha : ∀ t ∈ T, i.AlignedSlice t)
    (hc : ∀ t ∈ T, ContDiffAt ℝ 2 i.frame t) (ht : t ∈ T) (ho : (i.frame t).OK)
    (hw : Walk i t) (hd : DifferentiableAt ℝ (fun y => (l y).a) (i.tip t))
    (he : ∀ᶠ y in 𝓝 (i.tip t), (l y).a = (i.lc y).a) :
    divergence (flux l (unchart i.frame)) (i.tip t) = deriv (mixcoeff i) t +
      2 * i.r.κ * mixcoeff i t + (i.r.b 0 + i.r.b 1) * mixcoeff i t +
      mixcoeff i t * deriv (volume i) t / volume i t := by
  let f := chart i.frame
  let g := unchart i.frame
  let x := tx t (0:V 3)
  let J := det ∘ jacmat f
  have hf : ContDiffAt ℝ 2 f x := cd_chart (hc t ht)
  have hg : ContDiffAt ℝ 2 g (f x) := cd_unchart (hc t ht) ho
  have hdet (s) (hs : s ∈ T) : J (tx s 0) = volume i s :=
    det_tip ((hc s hs).differentiableAt (by simp))
  have hJ : DifferentiableAt ℝ J x :=
    ((hf.jacmat (by norm_num : 1+1 ≤ (2:ℕ∞ω))).matrix_det).differentiableAt (by simp)
  have hJ₀ : pd 0 J x = deriv (volume i) t :=
    hd_agree hT ht (hasDerivAt_tx_left hJ) hw.volume.hasDerivAt hdet
  have hJp : fderiv ℝ J x (pole i x) = mixcoeff i t * deriv (volume i) t := by
    dsimp only [x]
    rw [pole_tip (ha t ht), map_smul, ← hJ₀]; rfl
  have hn : (jacmat f x).det ≠ 0 := by
    rw [show (jacmat f x).det = volume i t from hdet t ht]
    exact (mul_pos ho.c_pos ho.positive.det).ne'
  rw [← show f x = i.tip t from chart_tip] at he hd ⊢
  have hfv := diff_flux hg hd
  have hfd := hf.differentiableAt (by simp)
  have hev := hf.continuousAt.eventually he
  have hp : DifferentiableAt ℝ (pole i) x := by
    have hj := (hg.jacmat (by norm_num : 1+1 ≤ (2:ℕ∞ω))).differentiableAt (by simp)
    exact ((hj.matrix_mulVec hfv).comp x hfd).congr_of_eventuallyEq
      (hev.mono fun _ h => pole_flux h)
  rw [piola hf hn hp hfv ?_, divergence_tip hT ha ht hw hp, hJp,
    show (jacmat f x).det = volume i t from hdet t ht]
  have ht₀ : Tendsto (fun z => z 0) (𝓝 x) (𝓝 t) := (continuous_apply 0).continuousAt
  filter_upwards [ht₀.eventually ((hc t ht).eventually (by simp)),
    ht₀.eventually ((hc t ht).continuousAt.eventually ho.eventually), hev]
      with y hy ho he
  exact pole_flux_inv (hy.differentiableAt (by simp)) ho he

private theorem rate_arith [DecidableEq I] (b : Matrix I I ℝ) {w : ℝ} (hw : w ≠ 0)
    (dw v dv : ℝ) (r : Rates) :
    (2*w)⁻¹ • ((dw + 2*r.κ*w + (r.b 0 + r.b 1)*w + w*dv/v) • 1 - b) =
      r.κ • 1 - (2*w)⁻¹ • b - r.drift • 1 + (1 + (dv/v + dw/w)/2) • 1 := by
  have he : (2*w)⁻¹ * (dw + 2*r.κ*w + (r.b 0 + r.b 1)*w + w*dv/v) =
      r.κ - r.drift + (1 + (dv/v + dw/w)/2) := by
    rw [mul_div_assoc w]
    generalize dv/v = u
    unfold Rates.drift
    field_simp
    ring
  rw [smul_sub, smul_smul, he, add_smul, sub_smul]
  abel

theorem rateId [DecidableEq I] [InstantAPI] (hθ : θ.Valid) (hT : Span T) (h : i.Lamp T) (ht : t ∈ T)
    (he : ∀ᶠ y in 𝓝 (i.tip t), (l y).a = (i.lc y).a) :
    i.RateId l t := by
  have ha : ∀ t ∈ T, i.AlignedSlice t := fun _ hx => aligned hθ h hx
  have hc : ∀ t ∈ T, ContDiffAt ℝ 2 i.frame t := fun _ hx => by simpa using h.fclass _ hx
  have hi := at_of h.toBase ht
  have hw := walk hθ h ht
  have hn : 1+2 ≤ buffer θ := by have := room hθ; unfold buffer; omega
  have hd' : DifferentiableAt ℝ (fun y => (i.lc y).a) (i.tip t) :=
    (hi.cd_twins_tip hn).fst.fst.differentiableAt (by simp)
  have hd := hd'.congr_of_eventuallyEq (f₁ := fun y => (l y).a) he
  have hew : (i.al l (tx t 0)).w = mixcoeff i t := by
    rw [mixcoeff, ← (ha t ht).mixed]
    simp only [LC.w, Input.alc, Input.al, chart_tip, LC.a_push, he.self_of_nhds]
  have hm : ((l (i.tip t)).a *ᵥ (i.view t).ζ) 0 = mixcoeff i t := by
    rw [he.self_of_nhds, lc_psym]; rfl
  have hz : (i.view t).ζ = ph (unchart i.frame) (i.tip t) := by
    rw [ph_eq]; exact (ha t ht).phase
  have hg : ContDiffAt ℝ 2 (unchart i.frame) (i.tip t) := cd_unchart (hc t ht) hi.ok
  unfold Input.RateId
  dsimp only
  rw [LC.rate, LC.R, LC.redR, hm, hz, numerator hg hd,
    div_flux hT ha hc ht hi.ok hw hd he, hew, log_factor hi hw]
  rw [Input.al, chart_tip]
  exact rate_arith _ (mixed_neg hi.fine).ne ..

end Piola

/-! ## The slow readout

The sharp forward input is decay on pure gauge and decay after the
Lorenz projection. To get decay off the TT lift one can simply split
once at a midpoint:

* Resolve the field into a lifted piece, pure gauge and a bounded
  multiple of its Lorenz component.
* The last piece has already decayed on the first half; pure gauge
  decays on the second half.
* Thus extracting TT at midpoint is a good approximation to the
  whole transport (with rotation). The estimate persists at
  *all* later endpoints, giving convergence as well.
-/

theorem by_amp {m n : ℕ} {s : ℝ} {b : ℝ → Mat m m} {f : ℝ → Mat m n}
    (hT : IsPreconnected T) (hb : ContinuousOn b T)
    (hf : ∀ t ∈ T, HasDerivAt f (b t * f t) t) (hs : s ∈ T) (ht : t ∈ T) :
    Micro.ampAlong b s t * f s = f t := by
  apply ext_of_mulVec_single
  intro j
  let v : V n := Pi.single j 1
  rw [← mulVec_mulVec]
  refine Micro.ampAlong_mulVec hT hb (g := fun t => f t *ᵥ v) ?_ hs ht
  intro t ht
  have h := (hf t ht).matrix_mulVec (hasDerivAt_const t v)
  rw [mulVec_zero, add_zero, ← mulVec_mulVec] at h
  exact h.hasDerivWithinAt

theorem rot_hdr (r : Rates) (s t : ℝ) :
    HasDerivAt (fun t => r.rot (t-s)) (r.spin * r.rot (t-s)) t := by
  have h := (r.hasDerivAt_rot (t-s)).scomp t ((hasDerivAt_id' t).sub_const s)
  rw [one_smul] at h
  rw [Rates.spin, Matrix.smul_mul]
  exact h

theorem spin_amp {m : ℕ} {s : ℝ} {r : Rates} {b : ℝ → Mat m m} {f : ℝ → Mat m 2}
    (hT : IsPreconnected T) (hb : ContinuousOn b T)
    (hf : ∀ t ∈ T, HasDerivAt f (b t * f t - f t * r.spin) t) (hs : s ∈ T) (ht : t ∈ T) :
    Micro.ampAlong b s t * f s = f t * r.rot (t-s) := by
  have hh (u) (hu : u ∈ T) := (hf u hu).matrix_mul (rot_hdr r s u)
  simp only [Matrix.sub_mul, Matrix.mul_assoc, sub_add_cancel] at hh
  simpa using by_amp hT hb hh hs ht

theorem rot_step (r : Rates) (s t u : ℝ) : r.rot (s-t) * r.rot (t-u) = r.rot (s-u) := by
  rw [← r.rot_add, sub_add_sub_cancel]

def recover (w : View θ) : Mat 10 4 :=
  (1 - w.J * w.π) * backC w.u w.ζ

def remnant (w : View θ) : Mat 4 10 :=
  w.back * (1 - w.J * w.π - recover w * w.lor)

theorem cd_recover (h : w.Fine) : ContDiffAt ℝ ∞ recover w := by
  have s := smooth h
  have hc := backC_cd (u := View.u) contDiffAt_snd.snd s.cd_ζ h.good (ζ_ne h)
  exact (contDiffAt_const.sub (s.cd_J.matrix_mul s.cd_π)).matrix_mul hc

theorem cd_remnant (h : w.Fine) : ContDiffAt ℝ ∞ remnant w :=
  let s := smooth h
  s.cd_back.matrix_mul ((contDiffAt_const.sub (s.cd_J.matrix_mul s.cd_π)).sub
    ((cd_recover h).matrix_mul s.cd_lor))

theorem resolve (h : w.Fine) :
    w.J * w.π + w.gauge * remnant w + recover w * w.lor = 1 := by
  let k := 1 - w.J * w.π
  have hl : w.lor * k = w.lor := by
    rw [show k = 1 - _ from rfl, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, lor_J h, Matrix.zero_mul, sub_zero]
  have hp : w.π * k = 0 := by
    rw [show k = 1 - _ from rfl, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, π_J h, Matrix.one_mul, sub_self]
  have hr : w.lor * backC w.u w.ζ = 1 := sC_backC h.good (ζ_ne h)
  have he : w.gauge * remnant w = k - recover w * w.lor := by
    apply ext_of_mulVec_single
    intro j
    rw [remnant, ← mulVec_mulVec, ← mulVec_mulVec]
    change w.gauge *ᵥ w.back *ᵥ (k - recover w * w.lor) *ᵥ _ = _
    apply gauge_of h
    · rw [mulVec_mulVec, Matrix.mul_sub, hl, ← Matrix.mul_assoc, recover]
      change (w.lor - w.lor * (k * _) * w.lor) *ᵥ _ = _
      rw [← Matrix.mul_assoc, hl, hr, Matrix.one_mul, sub_self, zero_mulVec]
    · rw [mulVec_mulVec, Matrix.mul_sub, hp, ← Matrix.mul_assoc, recover]
      change (0 - w.π * (k * _) * w.lor) *ᵥ _ = _
      rw [← Matrix.mul_assoc, hp, Matrix.zero_mul, Matrix.zero_mul, sub_self, zero_mulVec]
  rw [he]
  unfold k
  abel

variable {C D : ℝ}

theorem mat_bound {m n k : ℕ} {A : Mat m n} {B : Mat n k} {x y : ℝ}
    (ha : ‖A‖ ≤ x) (hb : ‖B‖ ≤ y) : ‖A * B‖ ≤ n * x * y := by
  have : 0 ≤ x := (norm_nonneg _).trans ha
  apply (norm_mat_mul_le A B).trans
  gcongr

theorem cool_mono (h : i.Cool C) (he : C ≤ D) : i.Cool D :=
  ⟨h.cont_R, h.cont_cwR, fun s t l => (h.K_bound s t l).trans he,
    fun s t l => (h.redR_bound s t l).trans (by gcongr),
    fun s t l => (h.cw_bound s t l).trans (by gcongr),
    fun s t l => (h.lor_decay s t l).trans (by gcongr),
    fun s t l => (h.gauge_decay s t l).trans (by gcongr)⟩

/-- Inputs to the splitting argument. -/
structure Sharp (i : Input θ) (C : ℝ) : Prop extends i.Cool C where
  nonneg : 0 ≤ C
  fast_lor (s t) : s ≤ t → ‖i.lor t * i.K s t‖ ≤ C * Real.exp (-20 * (t-s))
  fast_gauge (s t) : s ≤ t → ‖i.K s t * i.gauge s‖ ≤ C * Real.exp (-20 * (t-s))

structure Channel (i : Input θ) (C D : ℝ) : Prop extends Sharp i C where
  fine (t : ℝ) : (i.view t).Fine
  lift : i.LiftLaw univ
  nn : 0 ≤ D
  recov (t : ℝ) : ‖recover (i.view t)‖ ≤ D
  rem (t : ℝ) : ‖remnant (i.view t)‖ ≤ D
  bπ (t : ℝ) : ‖i.π t‖ ≤ D
  bJ (t : ℝ) : ‖i.J t‖ ≤ D

def peek (i : Input θ) (s t : ℝ) := i.r.rot (s-t) * i.π t * i.K s t

namespace Channel

def tailC (C D : ℝ) := 80 * C^2 * D
def peekC (C D : ℝ) := 20 * D * tailC C D

variable (h : Channel i C D) {s u r : ℝ}
include h

theorem K_J (s t) : i.K s t * i.J s = i.J t * i.r.rot (t-s) :=
  spin_amp isPreconnected_univ h.cont_R.continuousOn h.lift (mem_univ _) (mem_univ _)

theorem extract (t) : i.π t * i.J t = 1 := π_J (h.fine t)

theorem peek_norm (he : s ≤ t) : ‖peek i s t‖ ≤ 20 * D * C :=
  (mat_bound (mat_bound (i.r.norm_rot_le _) (h.bπ t)) (h.K_bound s t he)).trans (by apply le_of_eq; push_cast; ring)

/-- Split the field at the midpoint u; estimate persists to any t at least
as far afterwards. -/
theorem tail (hs : s ≤ u) (ht : u-s ≤ t-u) :
    ‖i.K s t - i.J t * i.r.rot (t-s) * peek i s u‖ ≤ tailC C D * Real.exp (-20*(u-s)) := by
  have hu : u ≤ t := by linarith
  let A := i.K s u
  let B := i.K u t
  let w := i.view u
  have hA : ‖A‖ ≤ C := h.K_bound s u hs
  have hB : ‖B‖ ≤ C := h.K_bound u t hu
  have hG : ‖B * i.gauge u‖ ≤ C * Real.exp (-20*(u-s)) := by
    have := h.nonneg
    exact (h.fast_gauge _ _ hu).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) this)
  have hr : i.J u * i.π u + i.gauge u * remnant w + recover w * i.lor u = 1 :=
    resolve (h.fine u)
  have hj : B * (i.J u * i.π u) * A = i.J t * i.r.rot (t-s) * peek i s u := by
    rw [peek, ← Matrix.mul_assoc B, show B * i.J u = _ from h.K_J _ _]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (i.J t) (i.r.rot (t-s)), rot_step]
  have he : i.K s t = B * (1 : Mat 10 10) * A := by
    rw [Matrix.mul_one]
    exact (h.toCool.K_mul s u t).symm
  rw [he, ← hr, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hj,
    add_assoc, add_sub_cancel_left, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B,
    Matrix.mul_assoc (B * recover w)]
  refine (norm_add_le _ _).trans ((add_le_add
    (mat_bound (mat_bound hG (h.rem u)) hA)
    (mat_bound (mat_bound hB (h.recov u)) (h.fast_lor _ _ hs))).trans ?_)
  apply le_of_eq
  unfold tailC
  push_cast
  ring

theorem peek_tail (hs : s ≤ u) (ht : u-s ≤ t-u) :
    dist (peek i s t) (peek i s u) ≤ peekC C D * Real.exp (-20*(u-s)) := by
  have he :
      peek i s t - peek i s u = i.r.rot (s-t) * i.π t *
        (i.K s t - i.J t * i.r.rot (t-s) * peek i s u) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (i.J t), h.extract, Matrix.mul_one,
      rot_step, sub_self, Rates.rot_zero, Matrix.one_mul]
    rfl
  rw [dist_eq_norm, he]
  refine (mat_bound (mat_bound (i.r.norm_rot_le _) (h.bπ t)) (h.tail hs ht)).trans ?_
  apply le_of_eq
  unfold peekC
  push_cast
  ring

omit h in
theorem vanishes (s : ℝ) :
    Tendsto (fun t => Real.exp (-20*(t-s))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp (f := fun t => -20*(t-s))
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (s-b/20)] with t ht
  linarith

theorem tends (s : ℝ) : Tendsto (peek i s) atTop (𝓝 (i.slow s)) := by
  have hc : Cauchy (map (peek i s) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have he := (vanishes s).const_mul (peekC C D)
    rw [mul_zero] at he
    obtain ⟨u, hs, hu⟩ := ((eventually_ge_atTop s).and
      (he.eventually (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨Metric.ball (peek i s u) (ε/2), ?_, ?_⟩
    · rw [mem_map]
      filter_upwards [eventually_ge_atTop (u-s+u)] with t ht
      exact Metric.mem_ball.mpr ((h.peek_tail hs (by linarith)).trans_lt hu)
    · intro x hx y hy
      exact (dist_triangle_right x y (peek i s u)).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_eq (add_halves ε))
  obtain ⟨x, hx⟩ := CompleteSpace.complete hc
  rw [show i.slow s = x from Tendsto.limUnder_eq (g := peek i s) hx]
  exact hx

theorem limit_tail (hs : s ≤ u) :
    ‖peek i s u - i.slow s‖ ≤ peekC C D * Real.exp (-20*(u-s)) := by
  rw [← dist_eq_norm, dist_comm]
  apply le_of_tendsto ((h.tends s).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (u-s+u)] with t ht
  exact h.peek_tail hs (by linarith)

theorem slow_J (s : ℝ) : i.slow s * i.J s = 1 := by
  apply tendsto_nhds_unique ((h.tends s).matrix_mul tendsto_const_nhds)
  refine tendsto_const_nhds.congr fun t => ?_
  rw [peek, Matrix.mul_assoc, h.K_J, ← Matrix.mul_assoc, Matrix.mul_assoc _ (i.π t),
    h.extract, Matrix.mul_one, rot_step, sub_self, Rates.rot_zero]

theorem slow_K (s t : ℝ) : i.slow t * i.K s t = i.r.rot (t-s) * i.slow s := by
  apply tendsto_nhds_unique ((h.tends t).matrix_mul tendsto_const_nhds)
  refine (tendsto_const_nhds.matrix_mul (h.tends s)).congr fun u => ?_
  rw [peek, peek, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rot_step,
    Matrix.mul_assoc _ (i.K t u), h.toCool.K_mul]

theorem cont : Continuous i.slow := by
  have hk : Continuous (i.K 0) :=
    continuous_iff_continuousAt.mpr fun t => (h.toCool.K_hdr 0 t).continuousAt
  have he (t) : i.K 0 t * i.K t 0 = 1 := by rw [h.toCool.K_mul, i.K_self]
  have hi := hk.matrix_inv (fun t => (isUnit_det_of_right_inverse (he t)).ne_zero)
  have hr : Continuous (fun t => i.r.rot (t-0)) :=
    continuous_iff_continuousAt.mpr fun _ => (rot_hdr ..).continuousAt
  refine ((hr.matrix_mul (continuous_const (y := i.slow 0))).matrix_mul hi).congr fun t => ?_
  rw [inv_eq_right_inv (he t), ← h.slow_K, Matrix.mul_assoc, he, Matrix.mul_one]

theorem slow_gauge (s : ℝ) : i.slow s * i.gauge s = 0 := by
  have ht : Tendsto (fun t => ‖peek i s t * i.gauge s‖) atTop _ :=
    ((h.tends s).matrix_mul tendsto_const_nhds).norm
  have he := (vanishes s).const_mul (20 * D * C)
  rw [mul_zero] at he
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto ht he
  filter_upwards [eventually_ge_atTop s] with t hs
  rw [peek, Matrix.mul_assoc]
  refine (mat_bound (mat_bound (i.r.norm_rot_le _) (h.bπ t)) (h.fast_gauge _ _ hs)).trans ?_
  apply le_of_eq
  push_cast
  ring

theorem slow_lor (s : ℝ) (v : Ten ℝ) (hv : i.lor s *ᵥ v = 0) :
    i.slow s *ᵥ v = i.π s *ᵥ v := by
  have hr : i.J s * i.π s + i.gauge s * remnant (i.view s) + recover (i.view s) * i.lor s = 1 :=
    resolve (h.fine s)
  have he := congrArg (fun z => (i.slow s * z) *ᵥ v) hr
  rw [Matrix.mul_one, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc, h.slow_J, Matrix.one_mul, ← Matrix.mul_assoc, h.slow_gauge,
    Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, add_mulVec,
    ← mulVec_mulVec, hv, mulVec_zero, add_zero] at he
  exact he.symm

def price (C D : ℝ) := max C (max (20*D*C) (tailC C D + 4*D*peekC C D))

theorem split : i.Split (price C D) := by
  refine ⟨cool_mono h.toCool (le_max_left ..), ?_, h.cont, h.slow_J, h.slow_K,
    h.K_J, h.slow_lor, fun s t hs => ?_⟩
  · intro s
    apply le_of_tendsto (h.tends s).norm
    exact (eventually_ge_atTop s).mono fun t ht =>
      (h.peek_norm ht).trans ((le_max_left ..).trans (le_max_right ..))
  let u := (s+t)/2
  have hu : s ≤ u := by unfold u; linarith
  have ha := h.tail hu (show u-s ≤ t-u by unfold u; linarith)
  have hb := mat_bound (mat_bound (h.bJ t) (i.r.norm_rot_le (t-s))) (h.limit_tail hu)
  rw [Matrix.mul_sub] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (i.J t * i.r.rot (t-s) * peek i s u) _).trans
    ((add_le_add ha hb).trans ?_)
  have hp : tailC C D + 4*D*peekC C D ≤ price C D :=
    (le_max_right ..).trans (le_max_right ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  rw [show -20*(u-s) = -10*(t-s) by unfold u; ring]
  apply le_of_eq
  push_cast
  ring

theorem periodic [InstantAPI] (hθ : θ.Valid) (hi : i.Lamp univ) {P}
    (hp : i.Periodic P) : Function.Periodic i.slow P := by
  have hr (t) : i.R (t+P) = i.R t := by
    have hT : Span (univ : Set ℝ) := ⟨convex_univ, nontrivial_univ⟩
    rw [← (sliceRead hθ hT hi (mem_univ (t+P))).R, ← (sliceRead hθ hT hi (mem_univ t)).R,
      ← i.lens_shift, hp.shift_eq]
  have hk (s t) : i.K (s+P) (t+P) = i.K s t := by
    have hd (u) (_ : u ∈ (univ : Set ℝ)) : HasDerivAt (fun t => i.K (s+P) (t+P))
        (i.R u * i.K (s+P) (u+P)) u := by
      rw [← hr u]
      exact (h.toCool.K_hdr _ _).comp_add_const
    have he := by_amp isPreconnected_univ h.cont_R.continuousOn hd (mem_univ s) (mem_univ t)
    rw [i.K_self, Matrix.mul_one] at he
    exact he.symm
  intro s
  refine tendsto_nhds_unique ((h.tends (s+P)).comp (tendsto_atTop_add_const_right atTop P tendsto_id))
    ((h.tends s).congr ?_)
  intro t
  simp only [Function.comp_def, id_eq, peek, add_sub_add_right_eq_sub, Input.π, hk]
  rw [← i.view_shift, hp.shift_eq]

end Channel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk
