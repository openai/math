module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPersonalize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.Form.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsProducts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

/-!
# Estimates and identities for the tied action

First we complete the estimates on raw forms (physical representation
of the Hessian, personalized source and reflection invariance).
This uses in particular that the nonlinear part of the Hessian
in raw variables is given through the phase extraction map by a
pointwise matrix.

Next come expansion, differentiation and estimates for the gradient
after the change of variables. We have exact expansions from the
polynomial calculus of `Root.Polar` (the multilinear expressions
involved are linear in each slot everywhere). We use expansions
in the weak formulation, with estimates on the separate terms
given elsewhere, but it is also useful that we can work with the full
gradient. The gradient vector makes it easy to prove locality and
bounds from those of the raw gradient, and we show the bandwidth
transfer too.

Compare ADS X flat (action after quadratic change of variables),
Y setup (functional estimates, including locality).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.Form

set_option autoImplicit false

public section
noncomputable section

section
open scoped Extensions.Matrix

open Micro RM Action Ultra Leak Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Tests and bandwidth -/

section
variable [Request] [Design] [Scene]

section
variable {x t : Hy RawField}

omit [Request] [Design] [Scene] in
private theorem bar_cost {b : Budget} {B : Hy ℝ} (ht : OBall b 1 t B) :
    OBall b 1 (cbar t) B :=
  let ⟨_, p, c⟩ := ht; ⟨_, p.mono (fun h => h.cbar .one), c⟩

/-- Cost in the order (vector, test). -/
theorem test_cost {a b : Hy ℝ} (ht : OBall faint 1 t b) (hx : OBall faint 1 x a) :
    ‖cbra t x‖ ≲[faint] a * b := by
  simpa only [cbra, mul_comm] using RBall.pair_one (bar_cost ht) hx

theorem test_near [GalaxyAPI] [BaseAPI] {i : HPane} (h : Agree x 0 i) (hn : Near t i)
    (hx : OBall coarse 1 x 1) (ht : OBall coarse 1 t 1) : ‖cbra t x‖ ≺[coarse] 1 := by
  have e : (fun [UIdx] => cbar t) = (fun [UIdx] => barOp t) :=
    funext fun _ => funext fun i => cbar_apply t i
  have hn' : Near (cbar t) i := e.symm ▸ hn.bar
  have p := h.pair hn' (by simpa only [sub_zero] using hx) (bar_cost ht)
  simpa only [sub_zero, cbra] using p

end

private theorem provePass [ConAPI] [RoughAPI] [BandAPI] [ZAPI] (l p : Hy ℝ) : Pass l p := by
  constructor
  · intro I _ A x y hx hA hy
    exact Band.mulY hy hx () (hA.mono_budget (Budget.base_le _)) (by price [])
  · intro I _ A x y hx hA hy
    exact Band.mulY_adj hy hx () (hA.mono_budget (Budget.base_le _)) (by price [])

end

/-! ## Pointwise formula for the Hessian -/

variable [RawKit]

section
variable [Period] [RawStation] [StationAPI]

private theorem phase_maps : MMaps 1 1 projectPhase := by
  simpa using RawStation.phase.maps 0

variable [BaseAPI]

private theorem phase_rep {x} (hx : Fits 1 x) :
    CRep (projectPhase x) (realizePhase x) :=
  .to_fn (phase_maps.maps.ap hx)

variable [RawBasic] [StagePt] [CoeffLiving]
    {z : ESU → Arr Ix.Phase} {v h t : RawField}

private theorem hessian (bg : Background pump)
    (hz : CRep (projectPhase v) z)
    (hp : MemLp (fun p => powMatrix p (z p)) ⊤ cylVol)
    (hh : Fits 1 h) (ht : Fits 1 t) :
    rawB v h t = cbra (projectPhase t)
      (matrixOp (fun p => powMatrix p (z p)) (projectPhase h)) := by
  have hm := (phase_rep hh).mat
    (powMatrix_per (CoeffLiving.tri_per bg) CoeffLiving.quart_per hz.per) hp
  have ht' := phase_rep ht
  have he : realizePhase v =ᵐ[cylVol] z := hz.toFn_ae.filter_mono (ae_mono cylVol_le)
  let out := fun p => powMatrix p (z p) *ᵥ realizePhase h p
  have hi : Integrable (fun p => realizePhase t p ⬝ᵥ out p) cylVol := by
    unfold dotProduct
    exact integrable_finsetSum _ fun _ _ => (ht'.memLp.eval _).integrable_mul (hm.memLp.eval _)
  have he' : (fun p => realizePhase t p ⬝ᵥ
      (powMatrix p (realizePhase v p) *ᵥ realizePhase h p)) =ᵐ[cylVol]
      (fun p => realizePhase t p ⬝ᵥ out p) := by
    filter_upwards [he] with p e
    rw [e]
  have cb : cbar (projectPhase t) = barOp (projectPhase t) :=
    funext fun p => cbar_apply _ p
  rw [rawB_physical, hintegral_eq _ (hi.congr he'.symm), integral_congr_ae he',
    cbra, cb, ht'.bar.pair_eq hm]
  simp only [out, star_star]

private theorem hessian_selfEnergy (bg : Background pump)
    (hz : CRep (projectPhase v) z) (hp : MemLp z ⊤ cylVol)
    (hh : Fits 1 h) (ht : Fits 1 t) :
    rawB v h t = cbra t (selfEnergy z h) := by
  have he := powMatrix_memLp (CoeffLiving.tri_memLp bg) CoeffLiving.quart_memLp hp
  have hm := mmaps_matrixOp he
  have hs : MMaps 1 1 projectPhase† := by simpa only [inv_one] using phase_maps.dag
  have hc : projectPhase (cbar t) = cbar (projectPhase t) := by
    have hc := cbarMat_ap_cbar (.of_mmaps phase_maps ht)
    rwa [RawBasic.phase_bar] at hc
  rw [hessian bg hz he hh ht, selfEnergy, hs.mul_ap (hm.mul phase_maps) hh,
    hm.mul_ap phase_maps hh, cbra, ← hc, phase_maps.law (ht.cbar .one), cbra]
  rw [inv_one]
  exact hm.maps.ap (phase_maps.maps.ap hh)

end

theorem personalize [RawStation] [StationAPI] [BaseAPI] [RawBasic] [CoeffLiving] :
    PersonalizeAPI where
  var {_ _ _} bg {v} hv {z} hz hb {w} hw := by
    have hz' : CRep (projectPhase ((1 / 2 : ℂ) • v)) ((1 / 2 : ℂ) • z) := by
      rw [map_smul]
      exact hz.smul _
    rw [rawVar_eq_blend, hessian_selfEnergy bg hz hb hv hw,
        hessian_selfEnergy bg hz' (hb.const_smul _) hv hw]
    simp only [induced, linear_cbra.two.map_sub, linear_cbra.two.map_add,
      linear_cbra.two.map_smul, smul_eq_mul]
    ring

/-! ## Reflection on raw forms -/

section
variable [Period] [BaseAPI] [RawStation] [StationAPI] [RawBasic] [MirrorOK]

private theorem phase_wall {x} (hx : Fits 1 x) :
    realizePhase (reflectState .wall x) =ᵐ[cylVol]
      fun p => viaPhaseMat .wall p.2 *ᵥ realizePhase x (Reflection.wall.map p) := by
  have h := MirrorOK.phase.rep .wall (phase_rep hx)
  rw [← (MirrorOK.phase.mbd _).maps.mul_ap phase_maps hx, ← RawBasic.phase_reflect,
      phase_maps.mul_ap (MirrorOK.state.mbd _).maps hx] at h
  exact h.toFn_ae.filter_mono (ae_mono cylVol_le)

end

omit [RawKit] in
private theorem hintegral_wall [Period] {f g : ESU → ℂ} (hf : Integrable f cylVol)
    (hg : g =ᵐ[cylVol] (fun p => f (Reflection.wall.map p))) :
    hintegral cylVol g = hintegral cylVol f := by
  have m := cylVol_reflection .wall
  rw [hintegral_eq _ (((m.integrable_comp hf.1).mpr hf).congr hg.symm),
    hintegral_eq _ hf, integral_congr_ae hg, ← integral_map m.measurable.aemeasurable,
    m.map_eq]
  rw [m.map_eq]
  exact hf.1

omit [RawKit] in
private theorem off_wall [Period] : ∀ᵐ p ∂cylVol, ESU.z p ≠ 0 := by
  have h : ∀ᵐ p ∂volESU, ESU.z p ≠ 0 := by simpa [ae_iff] using SlabLaw.vol_wall
  exact ae_mono cylVol_le h

/-! ## The raw form estimates -/

variable [Request] [Design] [Scene] [Stage]
  [BaseAPI] [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BandAPI] [ZAPI]
  [StationAPI] [RawBasic] [RawCost] [ExtractionCost] [RawStation]
  [CoeffLiving] [StageOK] [MirrorOK]

theorem makeRaw : RawFormAPI where
  tri_integrable := tri_integrable
  quart_integrable := quart_integrable
  rawTri_swap := .of_forall rawTri_swap
  rawQuart_swap_left := .of_forall rawQuart_swap_left
  rawQuart_swap_right := .of_forall rawQuart_swap_right
  cubic_swap01 := .of_forall cubic_swap01
  cubic_swap12 := .of_forall cubic_swap12
  quartic_swap01 := .of_forall quartic_swap01
  quartic_swap12 := .of_forall quartic_swap12
  quartic_swap23 := .of_forall quartic_swap23
  rawB_swap := .of_forall rawB_swap
  rawTri_wall hx hy hz := by
    filter_upwards [StageOK.background, hx.l2, hy.l2, hz.l2, tri_integrable hx hy hz]
      with _ bg wx wy wz h
    unfold rawTri
    refine hintegral_wall h ?_
    filter_upwards [off_wall, phase_wall wx, phase_wall wy, phase_wall wz] with p hp e f g
    rw [e, f, g]
    exact RawBasic.tri_reflect bg.inversion .wall hp ..
  rawQuart_wall hx hy hz ht := by
    filter_upwards [hx.l2, hy.l2, hz.l2, ht.l2, quart_integrable hx hy hz ht]
      with _ wx wy wz wt h
    unfold rawQuart
    refine hintegral_wall h ?_
    filter_upwards [phase_wall wx, phase_wall wy, phase_wall wz, phase_wall wt]
      with p e f g j
    rw [e, f, g, j]
    exact RawBasic.quart_reflect ..
  cubic_crude hx hy ht hc := by
    have h := test_cost hc (cubic_motif (k := 0) hx hy).ball
    have e := ((cubic_cbra hx.conorm hy.conorm).and ht.l2).mono
      (fun hh => congrArg norm (hh.1 _ hh.2))
    price [h, e]
  cubic_near_zero hx hy ht h hn := by
    have b := (cubic_motif (k := 0) hx hy).ball
    simp only [one_mul] at b
    have h := test_near (cubic_vanish hx hy h) hn b ht.ball
    have e := ((cubic_cbra hx.conorm hy.conorm).and ht.conorm.l2).mono
      (fun hh => congrArg norm (hh.1 _ hh.2))
    price [h, e]
  cubic_bw hx hy :=
    ⟨_, cubic_band (provePass _ _) hx hy, fun _ ht =>
      ((cubic_cbra hx.conorm hy.conorm).and ht.l2).mono fun hh => hh.1 _ hh.2⟩
  quartic_crude hx hy hz ht hc := by
    have h := test_cost hc (quartic_motif (k := 0) hx hy hz).ball
    have e := ((quartic_cbra hx.conorm hy.conorm hz.conorm).and ht.l2).mono
      (fun hh => congrArg norm (hh.1 _ hh.2))
    price [h, e]
  quartic_near_zero hx hy hz ht h hn := by
    have b := (quartic_motif (k := 0) hx hy hz).ball
    simp only [one_mul] at b
    have h := test_near (quartic_vanish hx hy hz h) hn b ht.ball
    have e := ((quartic_cbra hx.conorm hy.conorm hz.conorm).and ht.conorm.l2).mono
      (fun hh => congrArg norm (hh.1 _ hh.2))
    price [h, e]
  quartic_bw hx hy hz :=
    ⟨_, quartic_band (provePass _ _) hx hy hz, fun _ ht =>
      ((quartic_cbra hx.conorm hy.conorm hz.conorm).and ht.l2).mono fun hh => hh.1 _ hh.2⟩
  rawB_pow hv hh ht hpow := by
    filter_upwards [StageOK.background, hv.l2, hh.l2, ht.l2, hpow] with _ bg wv wh wt hp
    exact hessian bg (phase_rep wv) hp wh wt

end

section

open Micro RM Action Null Ultra Leak

/-! ## Polynomial calculus -/

section
variable [RawKit]

section
variable [Period] [StagePt]

variable [raw : RawBasic]
include raw

/-- Variation in both inputs: from the first input one gets the full
Hessian (pump and raw perturbation). -/
private theorem var_stroke [KitPt] (F) {v t : ℂ → RawField} {v' t'}
    (hv : Stroke 0 v v') (ht : Stroke 0 t t') :
    Stroke 0 (fun z => rawVar F (v z) (t z))
      (cbra (t 0) (opK v') + rawB (v 0) v' (t 0) + rawVar F (v 0) t') := by
  simp only [rawVar_eq, rawB_eq]
  have hb := linear_cbra.stroke ht ((hv.linear (linear_ap (T := opK))).sub (.const F))
  have hc := (linear_cubic.stroke hv hv ht).mul 3
  have hq := (linear_quartic.stroke hv hv hv ht).mul 4
  rw [cubic_swap01 v' (v 0) (t 0)] at hc
  rw [quartic_swap01 v' (v 0) (v 0) (t 0), quartic_swap12 (v 0) v' (v 0) (t 0)] at hq
  simp only [sub_zero] at hb
  convert (hb.add hc).add hq using 1
  ring

end

variable [Request] [Design] [Scene] [Null.Tie] [UIdx] [Horizon]

/-! ## Differentiation for the tied variable -/

section
omit [RawKit]
variable {u : ℂ → RawField} {h : RawField}

private theorem tie_stroke (hu : Stroke 0 u h) (t) :
    Stroke 0 (fun z => tie (u z) t) (tie h t) :=
  hu.linear linear_tie.one

private theorem tieDeriv_stroke (hu : Stroke 0 u h) (t) :
    Stroke 0 (fun z => tieDeriv (u z) t) ((2 : ℂ) • tie h t) := by
  simpa only [tieDeriv, zero_add] using (Stroke.const t).add ((tie_stroke hu t).smul 2)

private theorem tie_diag_stroke [TieAPI] (hu : Stroke 0 u h) :
    Stroke 0 (fun z => tie (u z) (u z)) ((2 : ℂ) • tie (u 0) h) := by
  have k := linear_tie.stroke hu hu
  rw [TieAPI.tie_comm h (u 0)] at k
  rw [two_smul]
  exact k

private theorem tied_stroke [TieAPI] (hu : Stroke 0 u h) :
    Stroke 0 (fun z => tied (u z)) (tieDeriv (u 0) h) :=
  hu.add (tie_diag_stroke hu)

end

variable [StagePt] [raw : RawBasic] [tie_api : TieAPI]
include raw tie_api

theorem deriv_gGrad [KitPt] (F u h t) :
    deriv (fun z : ℂ => gGrad F (u + z • h) t) 0 =
      hessCore u h t + rawVar F (tied u) ((2 : ℂ) • tie h t) := by
  have hu := Stroke.line (z := 0) u h
  have hr := var_stroke F (tied_stroke hu) (tieDeriv_stroke hu t)
  have hb := (hu.linear (linear_ap (T := opK))).linear (linear_cbra.two (x := t))
  unfold gGrad
  rw [(hr.sub hb).hasDerivAt.deriv, zero_smul, add_zero, hessCore]
  ring

/-! ## Expansion of the gradient -/

section
variable [KitPt]

omit tie_api in
theorem expansion (F u t)
    (hk : cbra (tie u t) (opK u) = cbra u (opK (tie u t))) :
    gGrad F u t = -cbra t F - 2 * cbra (tie u t) F +
      gThree u u t + gFour u u u t + gRest u t := by
  have hc :
      cubic (tied u) (tied u) (tieDeriv u t) =
      cubic u u (tieDeriv u t) +
      2 * cubic (tie u u) u (tieDeriv u t) +
      cubic (tie u u) (tie u u) (tieDeriv u t) := by
    simp only [tied, linear_cubic.one.map_add, linear_cubic.two.map_add,
      cubic_swap01 u (tie u u)]
    ring
  rw [gGrad, rawVar_eq, hc, gRest]
  simp only [gThree, gFour, tied, tieDeriv, linear_cubic.three.map_add,
    linear_cubic.three.map_smul, linear_ap.map_add,
    linear_cbra.one.map_add, linear_cbra.one.map_smul, linear_cbra.two.map_sub,
    linear_cbra.two.map_add, hk, smul_eq_mul]
  ring

theorem three_swap (x y t) : gThree x y t = gThree y x t := by
  unfold gThree
  rw [TieAPI.tie_comm x y, cubic_swap01]
  abel

theorem four_swap (x y z t) : gFour x y z t = gFour y x z t := by
  unfold gFour
  rw [TieAPI.tie_comm x y, cubic_swap01 x y]

end

/-! ## Derivative of the expansion -/

private theorem rest_stroke {u : ℂ → RawField} {h} (hu : Stroke 0 u h) (t) :
    Stroke 0 (fun z => gRest (u z) t) (dRest (u 0) h t) := by
  have hd := tie_diag_stroke hu
  have ht := tieDeriv_stroke hu t
  have hv := tied_stroke hu
  have p := ((linear_cubic.stroke hd hd ht).mul 3).add
    ((linear_cubic.stroke hd hu (tie_stroke hu t)).mul 12)
  have q := (linear_quartic.stroke hv hv hv ht).mul 4
  unfold gRest dRest
  convert p.add q using 1
  simp only [linear_cubic.one.map_smul, linear_cubic.two.map_smul,
    linear_cubic.three.map_smul, linear_quartic.four.map_smul, smul_eq_mul]
  rw [cubic_swap01 (tie (u 0) (u 0)) (tie (u 0) h),
      quartic_swap12 (tied (u 0)) (tied (u 0)) (tieDeriv (u 0) h),
      quartic_swap01 (tied (u 0)) (tieDeriv (u 0) h)]
  ring

theorem deriv_expansion [KitPt] (F u h t)
    (hk : ∀ z : ℂ, let x := u + z • h
                   cbra (tie x t) (opK x) = cbra x (opK (tie x t))) :
    deriv (fun z : ℂ => gGrad F (u + z • h) t) 0 =
      -(2 * cbra (tie h t) F) + 2 * gThree h u t +
      2 * gFour h u u t + gFour u u h t + dRest u h t := by
  have hu := Stroke.line (z := 0) u h
  have f := (Stroke.const (-cbra t F)).sub
    (((tie_stroke hu t).linear (linear_cbra.one (y := F))).mul 2)
  have p := linear_gThree.stroke hu hu (.const t)
  have q := linear_gFour.stroke hu hu hu (.const t)
  rw [show (fun z : ℂ => gGrad F (u + z • h) t) = _ from
        funext fun z => expansion F _ t (hk z),
      (((f.add p).add q).add (rest_stroke hu t)).hasDerivAt.deriv,
      zero_smul, add_zero, linear_gThree.three.map_zero, linear_gFour.four.map_zero,
      three_swap u h, four_swap u h]
  ring

end

/-! ## Two helpers -/

variable [Request] [Design] [Scene]

section
variable [RoughAPI] [BaseAPI]

private theorem k_sym [Kit] [KitBasic] [KitCost] :
    Ev (∀ x y, Fits 1 x → Fits 1 y → cbra x (opK y) = cbra y (opK x)) := by
  have maps : Ev (MMaps 1 1 opK) := KitCost.k.shift.l2.maps
  filter_upwards [maps, KitBasic.k_dag, KitBasic.k_bar] with _ m d b x y hx hy
  have hb : Fits (1⁻¹) (cbar x) := by
    simpa only [inv_one] using hx.cbar .one
  rw [MMaps.cbraLaw' m hy hb, d, b]
  exact (m.ap hx).cbra_comm_one hy
end

open scoped TimePrice in
private theorem p_scale [Pace] [Span] [GoodSpan] [Timing] (j : HPane) :
    1 ≲[faint] P (mark j) ∧ P (mark j) ≲[coarse] 1 := by
  constructor
  · price [Timing.P_lower (mark j)]
  · refine (Budget.bound_one coarse).mpr ⟨2, .const _, ?_⟩
    price [Timing.P_upper (mark j)]

variable {F G u v t : Hy RawField} {i : HPane}
    [Null.Tie] [RoughAPI]

section
variable [Span] [TieAPI]

private theorem tie_dom : Conorm (tie u t) :=
  Full.conorm fun _ => .of_forall ((TieAPI.tie_finite ..).fits _)

private theorem deriv_dom (ht : Conorm t) : Conorm (tieDeriv u t) :=
  ht.add (tie_dom.smul _)

private theorem tied_dom (hu : Conorm u) : Conorm (tied u) :=
  hu.add tie_dom

end

/-! ## Gradient vector

It's the raw gradient after the change of variables, the subtraction
of the force, and the chain rule factor; finally subtract the linear
term. We use it at conormal fields against conormal tests.
-/

variable [Kit] [RawKit] [Stage]

private def grad [UIdx] [Horizon] (F u : RawField) : RawField :=
  let r := source (tied u) - F
  r + (2 : ℂ) • coTie r u - opK u

section
variable [BaseAPI] [GalaxyAPI] [BrightSky] [BandAPI] [ConAPI]
  [RawBasic] [RawCost] [ExtractionCost] [Span]

private theorem grad_pair [TieAPI] (hu : Conorm u) (ht : Conorm t) :
    Ev (gGrad F u t = cbra t (grad F u)) := by
  filter_upwards [source_var (F := F) (tied_dom hu), (deriv_dom (u := u) ht).l2] with _ h h'
  rw [gGrad, h _ h']
  unfold grad
  dsimp only
  generalize source (tied u) - F = r
  simp only [tieDeriv, linear_cbra.two.map_sub, linear_cbra.two.map_add,
    linear_cbra.two.map_smul, linear_cbra.one.map_add, linear_cbra.one.map_smul,
    TieAPI.coTie_pair, TieAPI.tie_comm t u]

variable [KitCost] [Pace] [GoodSpan] [TieTransferAPI]

private theorem grad_band {l p : Hy ℝ} (pass : Pass l p) (hF : Bw l p F) (hu : Bw l p u) :
    Bw l p (grad F u) :=
  have hv : Bw l p (tied u) := hu.add (tie_transfer.bw hu hu).bw
  have hr := (source_band pass hv).sub hF
  (hr.add ((coTie_transfer.bw hr hu).bw.smul_const _)).sub
    (hu.rough (KitCost.k.mono_budget (Budget.base_le _)) .rfl)

private theorem grad_low_agree
    (hF : Motif 4 F) (hG : Motif 4 G)
    (hu : Motif 4 u) (hv : Motif 4 v)
    (hFG : Agree F G i) (huv : Agree u v i) :
    OBall coarse 1 (grad F u) 1 ∧ Agree (grad F u) (grad G v) i := by
  have hu' : Motif 4 (tied u) := hu.add (tie_transfer.motif hu.ball hu.ball 4)
  have hv' : Motif 4 (tied v) := hv.add (tie_transfer.motif hv.ball hv.ball 4)
  have ha : Agree (tied u) (tied v) i :=
    huv.add (tie_transfer.agree hu.ball hu.ball hv.ball hv.ball huv huv)
  have hr := (source_low hu').ball.sub hF.ball
  have hs := (source_low hv').ball.sub hG.ball
  have hrs := (source_agree hu' hv' ha).sub hFG
  have hk := KitCost.k.mono_budget (Budget.base_le coarse)
  constructor
  · refine (hr.add ?_).sub (hu.rough₁ hk).ball
    simpa only [one_mul] using (coTie_transfer.motif hr hu.ball 0).ball.smul (.const ‖(2 : ℂ)‖)
  · exact (hrs.add ((coTie_transfer.agree hr hu.ball hs hv.ball hrs huv).smul (.const _))).sub
      (huv.op KitCost.k_deep hk.shift.l2 (hu.sub hv).ball)

variable [Timing]

/-- A crude bound for the gradient in terms of the local frequency
cap. The cost of a tie is only a fixed power of that frequency if
one of its arguments is already localized. Rescaled costs here should
be polynomially large and bounded. -/
private theorem grad_crude
    {a : Hy ℝ} (hF : MotifOver 4 faint a F) (hu : MotifOver 4 faint a u)
    (ha : 1 ≲[faint] a) (hc : a ≲[coarse] 1) (hr : Around u i) :
    OBall faint 1 (grad F u) (a ^ 7 * P (mark i) ^ 200) := by
  obtain ⟨hp, hpc⟩ := p_scale i
  have hfc : faint ≤ coarse := Budget.subpow_le_poly ..
  have ha' : a ≐[coarse] 1 := ⟨hc, ha.mono hfc⟩
  have hv : MotifOver 4 faint (a * a * P (mark i) ^ 24) (tied u) :=
    (hu.mono (by price [ha, hp])).add
      (tie_transfer.crude hu.ball hu.ball ha' ha' (.inl hr) 4)
  have hs := (source_motif (k := 0) hv (by price [ha, hp])).ball.sub
    (hF.ball.trans (by price [ha, hp]))
  have ht := coTie_transfer.crude hs hu.ball (by price [ha', hp, hpc, hfc]) ha' (.inr hr) 0
  exact ((hs.trans (by price [ha, hp])).add
    ((ht.ball.smul (.const _)).trans (by price [ha, hp]))).sub
    ((hu.rough₁ (KitCost.k.mono_budget (Budget.base_le _))).ball.trans (by price [ha, hp]))

variable [TieAPI]

omit [Timing] in
private theorem gGrad_agree
    (hF : Motif 4 F) (hG : Motif 4 G)
    (hu : Motif 4 u) (hv : Motif 4 v)
    (ht : Motif 4 t) (hnt : Near t i)
    (hFG : Agree F G i) (huv : Agree u v i) :
    ‖gGrad F u t - gGrad G v t‖ ≺[coarse] 1 := by
  obtain ⟨b, h⟩ := grad_low_agree hF hG hu hv hFG huv
  have c := (grad_low_agree hG hF hv hu hFG.symm huv.symm).1
  have h' := test_near h.sub_zero_right hnt (b.sub c) ht.ball
  have e : Ev (‖gGrad F u t - gGrad G v t‖ = ‖cbra t (grad F u - grad G v)‖) := by
    filter_upwards [grad_pair (F := F) hu.conorm ht.conorm,
      grad_pair (F := G) hv.conorm ht.conorm] with _ e₁ e₂
    rw [e₁, e₂, linear_cbra.two.map_sub]
  price [e, h']

/-- Apply the crude bound to the canonical localizations (or simply
use a coarse bound if the cost budget is huge). This works since with a
near test we can replace by these localizations. -/
private theorem gGrad_crude {A B : Hy ℝ}
    (hF : Motif 4 F) (hu : Motif 4 u) (ht : Motif 4 t) (hnt : Near t i)
    (hlF : MotifOver 4 faint A (Wide i F))
    (hlu : MotifOver 4 faint A (Wide i u))
    (hlt : OBall faint 1 t B)
    (ha : 1 ≲[faint] A) (hb : 1 ≲[coarse] B) :
    ‖gGrad F u t‖ ≲[faint] A ^ 7 * B * P (mark i) ^ 200 := by
  have g := (smooth_Wide (I := Ix.State) coarse i).rough.tt le_rfl
  have hF' := hF.rough₁ g
  have hu' := hu.rough₁ g
  have hp := (p_scale i).1
  have hfc : faint ≤ coarse := Budget.subpow_le_poly ..
  have hc : OBall faint 1 (grad (Wide i F) (Wide i u)) (A ^ 7 * P (mark i) ^ 200) := by
    by_cases he : A ≲[coarse] 1
    · exact grad_crude hlF hlu ha he (around_Wide i hu.ball)
    · obtain ⟨_, hm, hm'⟩ := (grad_low_agree (i := i) hF' hF' hu' hu' .rfl .rfl).1
      exact ⟨_, hm, by price [hm', hp, hfc, he]⟩
  have hc' := test_cost hlt hc
  have e := grad_pair (F := Wide i F) hu'.conorm ht.conorm
  have hn := gGrad_agree hF hF' hu hu' ht hnt (agree_Wide i hF.ball).symm
    (agree_Wide i hu.ball).symm
  have tri : Ev (‖gGrad F u t‖ ≤ ‖gGrad F u t - gGrad (Wide i F) (Wide i u) t‖ +
      ‖cbra t (grad (Wide i F) (Wide i u))‖) :=
    e.mono fun h => by rw [← h]; exact norm_le_norm_sub_add ..
  price [hc', tri, hn, hp, hfc, ha, hb]

omit [Timing] in
private theorem gForce_bw [RunAPI] {l p : Hy ℝ} (pass : Pass l p) {x : Hy RunField}
    (hF : Bw l p F) (hx : Bw l p x) :
    ∃ y : Hy RunField, Bw l p y ∧ ∀ t : Hy RunField,
      Conorm t → Ev (gForce F x t = cbra t y) := by
  have hj := rough_injectPair.mono_budget (Budget.base_le faint)
  have hu := hx.rough hj .rfl
  have hg := grad_band pass hF hu
  refine ⟨_, hg.rough hj.dag .rfl, fun t ht => ?_⟩
  have ht' : Conorm (injectPair t) := hj.ready.ap ht
  filter_upwards [grad_pair (F := F) hu.conorm ht', inject_bar ht, hj.shift.omb_one.maps,
    ht.fits 0.5, hg.fits] with _ e he m tf gf
  rw [gForce, e, cbra, cbra, ← he]
  exact m.law (tf.cbar (.temp _)) (by rwa [inv_one])

end

/-! ## Reflection -/

section

omit [Request] [Design] [Scene] [Tie] [RoughAPI] [Kit] [RawKit] [Stage] in
private theorem wall_pair [MirrorOK] {x y : RawField} (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra (reflectState .wall x) (reflectState .wall y) = cbra x y := by
  have m := (MirrorOK.state.mbd .wall).maps
  rw [cbra, MirrorOK.state.cbar_ap, m.law (hx.cbar .one)
    (by rw [inv_one]; exact m.maps.ap hy), MirrorOK.state.dag, MirrorOK.state.inv]
  rfl

variable [KitBasic] [KitCost] [MirrorOK]

omit [Tie] [RawKit] [Stage] in
private theorem wall_k (hu : Conorm u) (ht : Conorm t) :
    Ev (cbra (reflectState .wall t) (opK (reflectState .wall u)) = cbra t (opK u)) := by
  have m := (MirrorOK.state.mbd .wall).maps
  filter_upwards [KitBasic.k_reflect .wall, KitCost.k.shift.l2.maps, hu.l2, ht.l2]
    with _ h mh xu xt
  rw [← mh.mul_ap m xu, h, m.mul_ap mh xu]
  exact wall_pair xt (mh.maps.ap xu)

variable [RawFormAPI]

omit [Tie] in
private theorem wall_var (hF : Conorm F) (hu : Conorm u) (ht : Conorm t) :
    Ev (let m := reflectState .wall; rawVar (m F) (m u) (m t) = rawVar F u t) := by
  filter_upwards [wall_k hu ht, hF.l2, ht.l2,
    RawFormAPI.rawTri_wall hu hu ht, RawFormAPI.rawTri_wall hu ht hu,
    RawFormAPI.rawTri_wall ht hu hu,
    RawFormAPI.rawQuart_wall hu hu hu ht, RawFormAPI.rawQuart_wall hu ht hu hu]
    with _ k f g e₁ e₂ e₃ e₄ e₅
  simp only [rawVar, linear_cbra.two.map_sub, k, wall_pair g f, triThird, triShuffle,
    quartFourth, quartShuffle, e₁, e₂, e₃, e₄, e₅]

private theorem wall_grad [Span] [TieAPI] (hF : Conorm F) (hu : Conorm u) (ht : Conorm t) :
    Ev (let m := reflectState .wall; gGrad (m F) (m u) (m t) = gGrad F u t) := by
  filter_upwards [wall_k hu ht, wall_var hF (tied_dom hu) (deriv_dom (u := u) ht)] with _ k h
  simp only [gGrad, k]
  simp only [tied, tieDeriv, map_add, map_smul, TieAPI.reflect_tie] at h
  simp only [tied, tieDeriv, h]

end

/-! ## The nonlinear form estimates -/

variable [BaseAPI] [GalaxyAPI] [BrightSky] [BandAPI] [ZAPI] [ConAPI]
  [RawBasic] [RawCost] [ExtractionCost]
  [KitBasic] [KitCost] [MirrorOK]
  [Pace] [Timing] [TieAPI] [TieTransferAPI] [RawFormAPI] [RunAPI]

theorem make : FormAPI where
  weak {_ _ F u x} _ hu he hx {t} ht := by
    have hi : Conorm (injectPair t) := rough_injectPair.ready.ap ht
    filter_upwards [hx, weak_extract hu ht, inject_extract hu,
      he _ (deriv_dom (u := u) hi)] with _ h e r g
    rw [h, e, gForce, r, gGrad, g]
    abel
  expansion _ hu _ := by
    filter_upwards [hu.l2, k_sym] with _ h k
    exact expansion _ _ _ (k _ _ ((TieAPI.tie_finite ..).fits _) h)
  deriv_expansion _ hu hh _ := by
    filter_upwards [hu.l2, hh.l2, k_sym] with _ w h k
    exact deriv_expansion _ _ _ _ (fun z =>
      k _ _ ((TieAPI.tie_finite ..).fits _) (w.add (h.smul z)))
  deriv_core {_ _ F u h t} _ _ he _ _ := by
    filter_upwards [he _ ((tie_dom (u := h) (t := t)).smul 2)] with _ e
    rw [deriv_gGrad, e, add_zero]
  wall hF hx ht := by
    filter_upwards [inject_reflect hx .wall, inject_reflect ht .wall,
      wall_grad hF (rough_injectPair.ready.ap hx) (rough_injectPair.ready.ap ht)]
      with _ e f g
    rw [gForce, gForce, e, f]
    exact g
  gGrad_agree := gGrad_agree
  gGrad_crude := gGrad_crude
  gForce_bw := gForce_bw (provePass _ _)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.Form.make SmoothBranching.ADS.Years.Form.makeRaw
  SmoothBranching.ADS.Years.Form.personalize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.Form
