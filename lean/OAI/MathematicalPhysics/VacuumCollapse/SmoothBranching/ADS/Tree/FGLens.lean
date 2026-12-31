module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIFGInterface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionPack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor

/-!
# Diamond frames

Two-sheet frame calculus for the quartic calculation at the reflecting wall.

* Geometry with always positive scale and **radial-first** flat coordinates;
  on both sheets, the interior is on the positive radial side.
* Deck parity of fields `Linked` by diamond coordinates.
* Frame changes near the wall. `rim` takes FG compact components
  to flat compact components. It is compatible with mirror reversal,
  and block diagonal at the wall.
* Wall value comparisons.
* Leading jet comparison. `Linked.normal`, `Linked.gentle` give criteria
  just in terms of the flat radial jets. In particular the gentle case
  only needs the positive-order jets for a mirror **difference**, which
  itself starts at cubic order. Work locally in flat variables and
  extend equations to the horizon by density.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Filter Set MeasureTheory Matrix
open Plane Ward RSec
open scoped Matrix.Norms.Elementwise ContDiff Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastComplex CartVolume

sb_fix_matrix

namespace Lens

/-! ## Frame change algebra -/

section

variable {n : ℕ} (J K : Mat n n) (a b : CM n)

theorem lin_cm : Lin (cm (n := n)) where
  map_add := map_add Complex.ofRealHom.mapMatrix
  map_smul r _ := Matrix.ext fun _ _ => lin_cast.map_smul r _

theorem cm_mul : cm (J * K) = cm J * cm K := map_mul Complex.ofRealHom.mapMatrix ..

theorem cm_one : cm (1 : Mat n n) = 1 := map_one Complex.ofRealHom.mapMatrix

theorem cm_transpose : cm (Jᵀ) = (cm J)ᵀ := rfl

theorem cm_det : (cm J).det = J.det := (Complex.ofRealHom.map_det J).symm

theorem lin_tilt : Lin (tilt J) :=
  (bil_matmul.left _).comp (bil_matmul.right _)

theorem tilt_add : tilt J (a + b) = tilt J a + tilt J b := (lin_tilt J).map_add ..

theorem tilt_sub : tilt J (a - b) = tilt J a - tilt J b := (lin_tilt J).map_sub ..

theorem tilt_neg : tilt J (-a) = - tilt J a := (lin_tilt J).map_neg ..

theorem tilt_zero : tilt J 0 = 0 := (lin_tilt J).map_zero

theorem tilt_smul (c : ℂ) : tilt J (c • a) = c • tilt J a := by
  unfold tilt
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem tilt_symm {b : CM n} (hb : b.IsSymm) : (tilt J b).IsSymm := by
  rw [tilt, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hb.eq, mul_assoc]

theorem tilt_tilt : tilt K (tilt J a) = tilt (J * K) a := by
  simp only [tilt, cm_mul, transpose_mul, mul_assoc]

theorem smul_tilt (r : ℝ) : tilt (r • J) a = r ^ 2 • tilt J a := by
  simp only [tilt, lin_cm.map_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    pow_two, mul_smul]

theorem neg_tilt : tilt (-J) a = tilt J a := by
  simp only [tilt, lin_cm.map_neg, transpose_neg, neg_mul, mul_neg, neg_neg]

theorem negate_tilt (b : Bool) : tilt (negate b J) a = tilt J a := by
  cases b
  · rfl
  · exact neg_tilt ..

theorem one_tilt : tilt 1 a = a := by rw [tilt, cm_one, transpose_one, one_mul, mul_one]

theorem smooth_tilt {k : ℕ∞ω} : ContDiff ℝ k (uncurry (tilt (n := n))) := by
  have h : ContDiff ℝ k (fun p : Mat n n × CM n => cm p.1) :=
    lin_cm.contDiff.comp contDiff_fst
  exact (Plane.smooth_uncurry_comp bil_matmul.contDiff
    (Plane.smooth_uncurry_comp bil_matmul.contDiff (lin_transpose.contDiff.comp h)
      contDiff_snd) h : _)

end

/-! ## Turning the radial axis -/

def rotateAxis : V 4 ≃ᵐ V 4 :=
  MeasurableEquiv.arrowCongr' (finRotate 4) (.refl ℝ)

theorem measurePreserving_rotateAxis : MeasurePreserving rotateAxis :=
  measurePreserving_arrowCongr' _ _ _ _ (fun _ => .id _)

theorem rotor_mulVec (X : V 4) : rotor *ᵥ X = rotateAxis X := by
  refine (submatrix_mulVec_equiv (1 : Mat 4 4) X (finRotate 4).symm (.refl _)).trans ?_
  rw [one_mulVec]
  rfl

theorem r_rotateAxis (X : V 4) : r (rotateAxis X) = X 3 := by
  have h : (finRotate 4).symm 0 = 3 :=
    (Equiv.symm_apply_eq _).mpr (finRotate_last (n := 3)).symm
  exact congrArg X h

theorem y_rotateAxis (X : V 4) : y (rotateAxis X) = imQ X := by
  funext i
  have h : (finRotate 4).symm i.succ = i.castSucc :=
    (Equiv.symm_apply_eq _).mpr (finRotate_of_lt i.isLt).symm
  exact congrArg X h

theorem rotor_mul (X : V 4) : rotor *ᵥ X = pt (X 3) (imQ X) := by
  rw [rotor_mulVec, ← y_rotateAxis, ← r_rotateAxis X, pt_r_y]

def flipR (X : V 4) := pt (-r X) (y X)

theorem mirror_mul (X : V 4) : Dia.mirror *ᵥ X = packQ (imQ X) (-X 3) := by
  funext i
  rw [Dia.mirror, mulVec_diagonal]
  fin_cases i <;> simp [packQ] <;> rfl

theorem radial_mul (X : V 4) : Dia.radial *ᵥ X = flipR X := by
  funext i
  rw [Dia.radial, mulVec_diagonal]
  fin_cases i <;> simp <;> rfl

theorem turn_mul (b : Bool) (X : V 4) :
    turn b *ᵥ X = pt (negate b (X 3)) (imQ X) := by
  cases b
  · exact rotor_mul X
  · change (rotor * _) *ᵥ X = _
    rw [← mulVec_mulVec, mirror_mul, rotor_mul, imQ_packQ]
    rfl

theorem mirror_sq : Dia.mirror * Dia.mirror = 1 := by
  rw [Dia.mirror, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem radial_sq : Dia.radial * Dia.radial = 1 := by
  rw [Dia.radial, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem turn_mul_mirror (b : Bool) : turn b * Dia.mirror = turn (!b) := by
  cases b
  · rfl
  · change rotor * Dia.mirror * Dia.mirror = rotor
    rw [mul_assoc, mirror_sq, mul_one]

theorem radial_mul_turn (b : Bool) : Dia.radial * turn b = turn (!b) := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, turn_mul, turn_mul, radial_mul, flipR, r_pt, y_pt]
  cases b <;> simp

theorem rotor_transpose_mul : rotorᵀ * rotor = 1 := by
  rw [rotor, transpose_submatrix, transpose_one]
  rw [submatrix_mul_equiv, mul_one]
  rfl

theorem turn_transpose_mul (b : Bool) : (turn b)ᵀ * turn b = 1 := by
  have hm : Dia.mirrorᵀ = Dia.mirror := diagonal_transpose _
  cases b
  · exact rotor_transpose_mul
  · change (rotor * Dia.mirror)ᵀ * (rotor * Dia.mirror) = _
    rw [transpose_mul, mul_assoc, ← mul_assoc rotorᵀ, rotor_transpose_mul,
      one_mul, hm, mirror_sq]

theorem det_turn_ne (b : Bool) : (turn b).det ≠ 0 := by
  intro h
  have hh := congrArg det (turn_transpose_mul b)
  rw [det_mul, h, mul_zero, det_one] at hh
  exact zero_ne_one hh

def flatEta : Mat 4 4 := diagonal (arr4 1 (-1) 1 1)

theorem cm_flatEta : cm flatEta = Plane.eta := by
  rw [cm, flatEta, diagonal_map, Plane.eta]
  · congr 1
    funext i
    fin_cases i <;> simp
  exact Complex.ofReal_zero

theorem turn_eta (b : Bool) : (turn b)ᵀ * flatEta * turn b = ESU.eta := by
  have h : flatEta * turn b = turn b * ESU.eta := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, turn_mul, turn_mul]
    generalize (Pi.single i 1 : V 4) = X
    have he : ESU.eta *ᵥ X = arr4 (-X 0) (X 1) (X 2) (X 3) := by
      funext j
      rw [ESU.eta, mulVec_diagonal]
      fin_cases j <;> simp <;> exact one_mul _
    rw [he]
    funext j
    rw [flatEta, mulVec_diagonal]
    fin_cases j <;> simp <;> rfl
  rw [mul_assoc, h, ← mul_assoc, turn_transpose_mul, one_mul]

/-! ## Interior geometry -/

variable {x : V 4}

theorem z_eq : (Collar.z : V 4 → ℝ) = defZ := rfl

theorem cm_bg (x : V 4) : cm (ADS.bg x) = baseB x := rfl

theorem lap_pos (hx : 0 < Dia.dscale x) : lap x = false :=
  decide_eq_false hx.not_gt

theorem lap_neg (hx : Dia.dscale x < 0) : lap x = true :=
  decide_eq_true hx

theorem scale_pos (hx : Dia.dscale x ≠ 0) : 0 < scale x := abs_pos.mpr hx

theorem sign_false (x : V 4) : sign false x = 1 := rfl

theorem sign_pos (b : Bool) (hx : 0 < Dia.dscale x) : sign b x = 1 := by
  simp [sign, lap_pos hx]

theorem sign_self (b : Bool) (x : V 4) : sign b x * sign b x = 1 := by
  unfold sign
  cases b && lap x <;> simp

section

variable [Dia.API]

theorem z_coord (hx : Dia.dscale x ≠ 0) : scale x * r (coord x) = defZ x := by
  rw [scale, coord, turn_mul, r_pt, ← Dia.dcoord_last hx]
  rcases hx.lt_or_gt with h | h
  · rw [abs_of_neg h, lap_neg h, negate_true, neg_mul_neg]
  · rw [abs_of_pos h, lap_pos h, negate_false]

theorem mem_upper (hx : Dia.dscale x ≠ 0) (hz : 0 < defZ x) : coord x ∈ upper := by
  rw [← z_coord hx] at hz
  exact pos_of_mul_pos_right hz (scale_pos hx).le

theorem eventually_regular (hx : Dia.dscale x ≠ 0) : ∀ᶠ y in 𝓝 x, Dia.dscale y ≠ 0 :=
  Dia.contDiff_dscale.continuous.continuousAt.eventually_ne hx

theorem eventually_lap (hx : Dia.dscale x ≠ 0) : ∀ᶠ y in 𝓝 x, lap y = lap x := by
  have hc := Dia.contDiff_dscale.continuous.continuousAt (x := x)
  rcases hx.lt_or_gt with h | h
  · rw [lap_neg h]
    exact (hc.eventually (gt_mem_nhds h)).mono fun _ => lap_neg
  · rw [lap_pos h]
    exact (hc.eventually (lt_mem_nhds h)).mono fun _ => lap_pos

theorem eventually_sign (b : Bool) (hx : Dia.dscale x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sign b y = sign b x := by
  filter_upwards [eventually_lap hx] with y hy
  rw [sign, sign, hy]

theorem smooth_scale (hx : Dia.dscale x ≠ 0) : ContDiffAt ℝ ∞ scale x :=
  Dia.contDiff_dscale.contDiffAt.norm ℝ hx

theorem smooth_coord (hx : Dia.dscale x ≠ 0) : ContDiffAt ℝ ∞ coord x := by
  apply (((bil_mulVec.right (turn (lap x))).contDiff.contDiffAt).comp x
    (Dia.contDiffAt_dcoord hx)).congr_of_eventuallyEq
  filter_upwards [eventually_lap hx] with y hy
  rw [coord, hy, Function.comp_apply]

theorem smooth_frame (hx : Dia.dscale x ≠ 0) : ContDiffAt ℝ ∞ frame x := by
  have h := (lin_negate (E := Mat 4 4) (lap x)).comp (bil_matmul.right (turn (lap x)))
  apply (h.contDiff.contDiffAt.comp x (Dia.contDiffAt_dlor hx)).congr_of_eventuallyEq
  filter_upwards [eventually_lap hx] with y hy
  rw [frame, hy]
  rfl

theorem jac_turn (hx : Dia.dscale x ≠ 0) :
    jacmat coord x = turn (lap x) * jacmat Dia.dcoord x := by
  let h := bil_mulVec.right (turn (lap x))
  have he : coord =ᶠ[𝓝 x] h.clm ∘ Dia.dcoord := by
    filter_upwards [eventually_lap hx] with y hy
    rw [coord, hy]
    rfl
  have hd := (Dia.contDiffAt_dcoord hx).differentiableAt (by simp)
  refine ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, he.fderiv_eq, fderiv_comp _ h.clm.differentiableAt hd, h.clm.fderiv,
    ContinuousLinearMap.comp_apply, ← mulVec_mulVec, jacmat_mulVec]
  rfl

theorem frame_eq (hx : Dia.dscale x ≠ 0) : frame x = scale x • jacmat coord x := by
  rw [jac_turn hx, Dia.jac_dcoord hx, Matrix.mul_smul, scale, frame]
  rcases hx.lt_or_gt with h | h
  · rw [lap_neg h, abs_of_neg h, neg_smul, smul_inv_smul₀ hx, negate_true]
  · rw [lap_pos h, abs_of_pos h, smul_inv_smul₀ hx, negate_false]

theorem jac_ne (hx : Dia.dscale x ≠ 0) : (jacmat coord x).det ≠ 0 := by
  rw [jac_turn hx, det_mul, Dia.det_dcoord hx]
  exact mul_ne_zero (det_turn_ne _) (div_ne_zero
    (pow_ne_zero _ (sph.factor_pos _).ne') (pow_ne_zero _ hx))

theorem tilt_frame (hx : Dia.dscale x ≠ 0) : tilt (frame x) Plane.eta = baseB x := by
  rw [frame, negate_tilt, ← cm_flatEta, ← cm_bg,
    tilt, ← cm_transpose, ← cm_mul, ← cm_mul, transpose_mul]
  rw [← mul_assoc, mul_assoc (Dia.dlor x)ᵀ, mul_assoc (Dia.dlor x)ᵀ, turn_eta, Dia.dlor_orth hx]

theorem lap_wind (hx : Dia.dscale x ≠ 0) : lap (Dia.wind x) = !lap x := by
  simp only [lap, Dia.dscale_wind, Left.neg_neg_iff]
  rcases hx.lt_or_gt with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

theorem scale_wind (x : V 4) : scale (Dia.wind x) = scale x := by
  simp [scale, Dia.dscale_wind]

theorem coord_wind (hx : Dia.dscale x ≠ 0) : coord (Dia.wind x) = coord x := by
  rw [coord, lap_wind hx, Dia.dcoord_wind, mulVec_mulVec, turn_mul_mirror,
    Bool.not_not, coord]

theorem frame_wind (hx : Dia.dscale x ≠ 0) :
    frame (Dia.wind x) * Dia.windJac = frame x := by
  have h : turn (!lap x) * Dia.dlor (Dia.wind x) * Dia.windJac =
      -(turn (lap x) * Dia.dlor x) := by
    rw [mul_assoc, Dia.dlor_wind hx, mul_neg, ← mul_assoc, turn_mul_mirror, Bool.not_not]
  rw [frame, lap_wind hx, frame]
  generalize lap x = b at *
  cases b <;> simp only [Bool.not_false, Bool.not_true] at h ⊢
  · rw [negate_true, negate_false, neg_mul, h, neg_neg]
  · exact h

theorem sign_wind (odd : Bool) (hx : Dia.dscale x ≠ 0) :
    sign odd (Dia.wind x) = negate odd (sign odd x) := by
  unfold sign
  rw [lap_wind hx]
  cases odd <;> cases lap x <;> simp

end

theorem windJac_sq : Dia.windJac * Dia.windJac = 1 := by
  rw [Dia.windJac, Collar.border_mul, neg_mul_neg, mul_one, Collar.border_one]

theorem windJac_mul (x : V 4) : Dia.windJac *ᵥ x = tx (x 0) (-sp x) := by
  conv_lhs => arg 2; rw [← tx_sp x]
  change Collar.block 1 0 0 (-1) *ᵥ Collar.put _ _ = _
  rw [Collar.block_mulVec, one_mul, zero_dotProduct, add_zero, smul_zero, zero_add,
    neg_mulVec, one_mulVec]
  rfl

theorem invert_shift (H : TDisk) (x : V 4) :
    invert (shiftT π H) x = tilt Dia.windJac (H (Dia.wind x)) := by
  change tilt Dia.windJac (shiftT π H (Dia.windJac *ᵥ x)) = _
  rw [windJac_mul, shiftT, tx_zero, sp_tx]
  rfl

end Lens

/-! ## Deck parity -/

namespace Linked

open Lens

variable {odd : Bool} {h : Field4} {H : TDisk}

theorem nice (hh : Linked odd h H) (X) : Cal.niceM h X :=
  Cal.niceM_real.mpr (.of_contDiff hh.smooth)

theorem nice_disk (hh : Linked odd h H) (x) : Cal.niceM H x :=
  Cal.niceM_real.mpr (.of_contDiff hh.smooth_disk)

variable [Dia.API]

theorem symm_disk (hh : Linked odd h H) (x) : (H x).IsSymm := by
  have he : (fun y => (H y)ᵀ) = H := by
    have hc := hh.smooth_disk.continuous
    apply Continuous.ext_on Dia.ddense hc.matrix_transpose hc
    intro y hy
    change (H y)ᵀ = _
    rw [hh.chart y hy]
    exact (tilt_symm _ (hh.symm _)).smul _
  exact congrFun he x

theorem wind (hh : Linked odd h H) (x) :
    tilt Dia.windJac (H (Dia.wind x)) = negate odd (H x) := by
  suffices (fun y => tilt Dia.windJac (H (Dia.wind y))) = (fun y => negate odd (H y)) from
    congrFun this x
  have hc := hh.smooth_disk.continuous
  apply Continuous.ext_on Dia.ddense
    ((lin_tilt _).continuous.comp (hc.comp Dia.contDiff_wind.continuous))
    ((lin_negate _).continuous.comp hc)
  intro y hy
  have hwy : Dia.dscale (Dia.wind y) ≠ 0 := (Dia.dscale_wind y).symm ▸ neg_ne_zero.mpr hy
  change tilt _ (H (Dia.wind y)) = negate _ (H y)
  rw [hh.chart y hy, hh.chart _ hwy, coord_wind hy, sign_wind _ hy,
    tilt_smul, tilt_tilt, frame_wind hy]
  cases odd
  · rfl
  · exact neg_smul ..

theorem per (hh : Linked odd h H) : shiftT (2 * π) H = H := by
  funext x
  have hx : tx (x 0 + 2 * π) (sp x) = Dia.wind (Dia.wind x) := by
    rw [Dia.wind_wind]
    conv_rhs => lhs; rw [← tx_sp x]
    rw [← tx_add, add_zero]
  rw [shiftT, hx]
  rw [← one_tilt (H _), ← windJac_sq, ← tilt_tilt, hh.wind]
  cases odd
  · exact hh.wind _
  · rw [negate_true, tilt_neg, hh.wind, negate_true, neg_neg]

theorem toLocal (hh : Linked odd h H) : TLocal H where
  smooth _ _ := hh.smooth_disk.contDiffAt
  symm _ _ := hh.symm_disk _
  per := fun x _ => congrFun hh.per x

theorem deckEven (hh : Linked false h H) : PEven H :=
  fun x _ => (invert_shift _ _).trans (hh.wind x)

theorem deckOdd (hh : Linked true h H) : POdd H :=
  fun x _ => (invert_shift _ _).trans (hh.wind x)

end Linked

namespace Lens

/-! ## Wall geometry -/

def pier (p : cyl) (u : ℝ) : V 4 :=
  Collar.pt u p.1 p.2.1

/-- FG-to-flat compact frame. -/
def rim (p : cyl) (u : ℝ) : Mat 4 4 :=
  Collar.co u • (frame (pier p u) * Collar.frame u p.2.1)

theorem pier_zero (p : cyl) : pier p 0 = cylMap p := FG.pt_zero

theorem pier_regular {p : cyl} (hp : Dia.wallScale p ≠ 0) :
    Dia.dscale (pier p 0) ≠ 0 :=
  pier_zero p ▸ hp

theorem smooth_co : ContDiff ℝ ∞ (Collar.co : ℝ → ℝ) :=
  contDiff_const.add ((contDiff_id.pow 2).div_const 4)

theorem near_pier (p : cyl) : Cal.SmoothNear (pier p) 0 := by
  apply Cal.niceAtV_real.mp
  exact FG.nice_pt (Cal.nice_proj ()) FG.zero_abs (Cal.nice_const _) (Cal.niceV.const _)

theorem near_collar_frame (p : cyl) :
    Cal.SmoothNear (fun u => Collar.frame u p.2.1) 0 := by
  apply Cal.niceAtM_real.mp
  exact FG.nice_frame (Cal.nice_proj ()) FG.zero_abs (Cal.niceV.const _)

theorem cm_border (J : Mat 3 3) :
    cm (Collar.border J) = Collar.border (cm J) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [cm, Collar.border, Collar.block_succ, Collar.put_succ]

theorem embed_block (a : CM 3) : embed a = Collar.block 0 0 0 a := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

theorem tilt_border (J : Mat 3 3) (a : CM 3) :
    tilt (Collar.border J) (embed a) = embed (tilt J a) := by
  rw [tilt, cm_border, Collar.border_transpose]
  simp [embed_block, Collar.border, Collar.block_mul, tilt]

section
open SmoothBranching.Extensions

variable [Dia.API] {p : cyl} {u : ℝ}

theorem near_rim (hp : Dia.wallScale p ≠ 0) : Cal.SmoothNear (rim p) 0 := by
  filter_upwards [near_pier p, near_collar_frame p,
    (near_pier p).continuousAt.eventually (eventually_regular (pier_regular hp))]
    with v hv hc hs
  exact smooth_co.contDiffAt.smul (((smooth_frame hs).comp _ hv).matrix_mul hc)

theorem coord_pier_zero (p : cyl) : coord (pier p 0) = pt 0 (Dia.wallMap p) := by
  rw [pier_zero, coord, Dia.dcoord_cylMap, turn_mul, imQ_packQ]
  congr 1
  cases lap (cylMap p)
  · rfl
  · exact neg_zero

omit [Dia.API] in
theorem rim_eq (p : cyl) (u : ℝ) :
    rim p u = Collar.co u • negate (lap (pier p u)) (turn (lap (pier p u)) *
      Dia.collarLor u p.1 p.2.1) := by
  rw [rim, frame, Dia.collarLor]
  cases lap (pier p u)
  · rw [negate_false, negate_false, mul_assoc]
    rfl
  · rw [negate_true, negate_true, neg_mul, mul_assoc]
    rfl

theorem rim_zero (hp : Dia.wallScale p ≠ 0) :
    rim p 0 = Collar.border (negate (lap (pier p 0)) (Dia.wallLor p)) := by
  rw [rim_eq, FG.co_zero, one_smul]
  refine ext_of_mulVec_single fun i => ?_
  rw [← tx_sp (Pi.single i 1)]
  generalize (Pi.single i 1 : V 4) 0 = t, sp (Pi.single i 1) = v
  have e (J : Mat 3 3) : Collar.border J *ᵥ tx t v = pt t (J *ᵥ v) := by
    change Collar.block _ _ _ _ *ᵥ Collar.put _ _ = _
    rw [Collar.block_mulVec, one_mul, zero_dotProduct, add_zero, smul_zero, zero_add]
    rfl
  rw [e]
  cases lap (pier p 0)
  · rw [negate_false, ← mulVec_mulVec, Dia.collarLor_wall hp, turn_mul, imQ_packQ]
    rfl
  · rw [negate_true, neg_mulVec, ← mulVec_mulVec, Dia.collarLor_wall hp, turn_mul, imQ_packQ,
      negate_true, negate_true, neg_mulVec]
    change -tx (-t) _ = tx t _
    rw [← tx_neg, neg_neg]

theorem tilt_rim_embed (hp : Dia.wallScale p ≠ 0) (a : CM 3) :
    tilt (rim p 0) (embed a) = embed (tilt (Dia.wallLor p) a) := by
  rw [rim_zero hp, tilt_border, negate_tilt]

theorem lap_pier_neg (p : cyl) (hu : |u| < 2) :
    lap (pier p (-u)) = lap (pier p u) := by
  simp only [lap, pier, Dia.dscale_pt_neg hu _ p.2.2]
  rfl

theorem sign_pier_neg (p : cyl) (hu : |u| < 2) (odd : Bool) :
    sign odd (pier p (-u)) = sign odd (pier p u) := by
  rw [sign, sign, lap_pier_neg _ hu]

theorem coord_pier_neg (p : cyl) (hu : |u| < 2) :
    coord (pier p (-u)) = flipR (coord (pier p u)) := by
  have hd : Dia.dcoord (pier p (-u)) = Dia.mirror *ᵥ Dia.dcoord (pier p u) :=
    Dia.dcoord_pt_neg hu _ p.2.2
  rw [coord, lap_pier_neg _ hu, hd, mulVec_mulVec, turn_mul_mirror,
    ← radial_mul_turn, ← mulVec_mulVec, radial_mul, coord]

theorem rim_neg (hu : |u| < 2) (hs : Dia.dscale (pier p u) ≠ 0) :
    rim p (-u) = Dia.radial * rim p u * Dia.radial := by
  have he : Collar.co (-u) = Collar.co u := by simp [Collar.co]
  rw [rim_eq, lap_pier_neg _ hu, he, Dia.collarLor_neg hu p.2.2 hs,
    ← mul_assoc, ← mul_assoc, turn_mul_mirror, ← radial_mul_turn,
    mul_assoc Dia.radial, rim_eq, Matrix.mul_smul, Matrix.smul_mul]
  cases lap (pier p u) <;> simp

end

/-- The ratio of flat radial coordinate to FG depth. -/
def width (p : cyl) (u : ℝ) : ℝ :=
  (Collar.co u * scale (pier p u))⁻¹

theorem width_zero (p : cyl) : width p 0 = |Dia.wallScale p|⁻¹ := by
  rw [width, pier_zero, FG.co_zero, one_mul]
  rfl

section

variable [Dia.API] {p : cyl} {u : ℝ}

theorem near_width (hp : Dia.wallScale p ≠ 0) : Cal.SmoothNear (width p) 0 := by
  filter_upwards [near_pier p,
    (near_pier p).continuousAt.eventually (eventually_regular (pier_regular hp))]
    with v hv hs
  have hn : Collar.co v ≠ 0 := by unfold Collar.co; positivity
  exact (smooth_co.contDiffAt.mul ((smooth_scale hs).comp _ hv)).inv
    (mul_ne_zero hn (scale_pos hs).ne')

theorem r_coord_pier [Collar.Theory] (hu : |u| < 2) (hs : Dia.dscale (pier p u) ≠ 0) :
    r (coord (pier p u)) = u * width p u := by
  rw [width, ← div_eq_mul_inv, eq_div_iff (mul_ne_zero (Collar.co_pos _).ne' (scale_pos hs).ne'),
    mul_comm, mul_assoc, z_coord hs]
  exact Collar.z_pt hu p.2.2 _

end

/-! ## Wall frames and charges -/

section

variable (p : cyl)

theorem edge_tang : cm (Collar.tang 0 p.2.1) = edge p := by
  change _ = cm _
  congr 1
  simp only [Collar.tang, FG.co_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero, neg_smul, one_smul]
  rw [add_comm, sub_eq_add_neg]

theorem edge_transpose : (edge p)ᵀ = edge p := by
  change (cm _)ᵀ = cm _
  rw [← cm_transpose]
  simp only [Collar.proj, Collar.nn, transpose_sub, transpose_one, transpose_vecMulVec]

theorem edge_sq : edge p * edge p = 1 := by
  change cm _ * cm _ = _
  rw [← cm_mul, ← cm_one]
  have h : Collar.nn p.2.1 * Collar.nn p.2.1 = Collar.nn p.2.1 := by
    rw [Collar.nn, vecMulVec_mul_vecMulVec, p.2.2, one_smul]
  simp only [Collar.proj, sub_mul, mul_sub, mul_one, one_mul, h]
  congr 1
  abel

theorem continuous_edge : Continuous edge := by
  have hc : Continuous (fun p : cyl => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hn := hc.matrix_vecMulVec hc
  exact lin_cm.continuous.comp ((continuous_const.sub hn).sub hn)

theorem wall_base [Collar.Theory] : wall baseB p = edge p := by
  change FG.tg (FG.pack (FG.base ℂ) 0 _ _) = _
  rw [FG.pack_base FG.zero_abs p.2.2, FG.tg_border]
  exact edge_tang p

theorem cubicTF_iff [Collar.Theory] (H : TDisk) :
    FG.CubicTF baseB H p.1 p.2.1 ↔ (edge p * corner H p).trace = 0 := by
  change Ext.EE.pair (wall baseB p)⁻¹ (corner H p) = 0 ↔ _
  rw [wall_base, inv_eq_right_inv (edge_sq p), Ext.EE.pair_eq_trace, edge_transpose]

theorem cm_wallEta : cm Dia.wallEta = ceta3 := by
  rw [Dia.wallEta, ceta3, cm, diagonal_map]
  · congr 1
    funext i
    fin_cases i <;> simp
  · exact Complex.ofReal_zero

theorem tilt_ceta3 [Dia.API] (hp : Dia.wallScale p ≠ 0) :
    tilt (Dia.wallLor p) ceta3 = edge p := by
  rw [tilt, ← cm_wallEta, ← cm_transpose, ← cm_mul, ← cm_mul, Dia.wallLor_orth hp, edge_tang]

variable [Dia.API] {p}

theorem tilt_edge (hp : Dia.wallScale p ≠ 0) :
    cm (Dia.wallLor p) * edge p * (cm (Dia.wallLor p))ᵀ = ceta3 := by
  let J := cm (Dia.wallLor p)
  have h : Jᵀ * ceta3 * J = edge p := tilt_ceta3 p hp
  have hk : J * (edge p * Jᵀ * ceta3) = 1 := by
    apply mul_eq_one_comm.mpr
    rw [mul_assoc (edge p), mul_assoc, h, edge_sq]
  change J * _ * Jᵀ = _
  calc _ = J * (edge p * Jᵀ * ceta3) * ceta3 := by simp [mul_assoc, ceta3_mul_self]
       _ = _ := by rw [hk, one_mul]

theorem tilt_trace (hp : Dia.wallScale p ≠ 0) (a : CM 3) :
    (edge p * tilt (Dia.wallLor p) a).trace = tr a := by
  rw [tilt, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, tilt_edge hp, tr]

theorem tilt_charge (hp : Dia.wallScale p ≠ 0) (a b : CM 3) :
    (tilt (Dia.wallLor p) a * edge p * tilt (Dia.wallLor p) b * edge p).trace = dot a b := by
  rw [trace_mul_comm, dot, ← tilt_trace hp (a * ceta3 * b)]
  congr 2
  rw [tilt, tilt, tilt, ← tilt_edge hp]
  simp only [mul_assoc]

end

/-! ## Wall values -/

theorem wallSub (H K : TDisk) (p : cyl) : wall (H - K) p = wall H p - wall K p := by
  simp only [wall, FG.wall, FG.gamma, FG.pack_sub]
  rfl

theorem wallOf_gap {U P a} (hw : wallOf U a) (hP : Normal P) :
    wallOf (P - U) (-a) := by
  have hn (Y) : fWall (-a) Y = -fWall a Y := by
    simp only [fWall, Pi.neg_apply, smul_neg, integral_neg]
  intro p hp
  have hz : wall P p = 0 := (hP.quiet p).wall
  rw [wallSub, hz, zero_sub, hw p hp, hn, tilt_neg]

end Lens

namespace Linked

open Lens

variable {odd : Bool} {h : Field4} {H : TDisk} {p : cyl}

theorem pack (hh : Linked odd h H) {u : ℝ} (hu : Dia.dscale (pier p u) ≠ 0) :
    FG.pack H u p.1 p.2.1 =
    sign odd (pier p u) • tilt (rim p u) (h (coord (pier p u))) := by
  change Collar.co u ^ 2 • tilt (Collar.frame u p.2.1) (H (pier p u)) = _
  rw [hh.chart _ hu, tilt_smul, tilt_tilt, rim, smul_tilt, smul_comm]

variable [Dia.API]

theorem pack_zero {a : CM 3} (hh : Linked odd h H) (hp : Dia.wallScale p ≠ 0)
    (ha : h (pt 0 (Dia.wallMap p)) = embed a) :
    FG.pack H 0 p.1 p.2.1 = sign odd (pier p 0) • embed (tilt (Dia.wallLor p) a) := by
  rw [hh.pack (pier_regular hp), coord_pier_zero, ha, tilt_rim_embed hp]

theorem wall_eq {a : CM 3} (hh : Linked odd h H) (hp : 0 < Dia.wallScale p)
    (ha : h (pt 0 (Dia.wallMap p)) = embed a) :
    wall H p = tilt (Dia.wallLor p) a := by
  have hp' : 0 < Dia.dscale (pier p 0) := pier_zero p ▸ hp
  change FG.tg (FG.pack _ _ _ _) = _
  rw [hh.pack_zero hp.ne' ha, sign_pos _ hp', one_smul]
  rfl

theorem wallOf_of {a} (hh : Linked odd h H)
    (ha : ∀ Y, h (pt 0 Y) = embed (fWall a Y)) : wallOf H a :=
  fun _ hp => hh.wall_eq hp (ha _)

end Linked

namespace Lens

/-! ## Cubic jets

If the flat jet starts with a pure tangential cubic, its disk transform
does too (at regular wall points), and the leading coefficient changes
by inverse scale cubed and frame action. This gives `Normal` for
trace-free leading coefficient. Applying the same argument to the
difference with the mirror image gives our criterion for `Gentle`.
-/

def jet (n : ℕ) (f : Field4) (Y : V 3) : CM 4 :=
  Cal.coeffM n (fun u => f (pt u Y)) 0

structure PureCube (f : Field4) (c : V 3 → CM 3) : Prop where
  lower (n) : n < 3 → ∀ Y, jet n f Y = 0
  three (Y) : jet 3 f Y = embed (c Y)

def touch (odd : Bool) (c : V 3 → CM 3) (p : cyl) : CM 3 :=
  (sign odd (pier p 0) * (width p 0 : ℂ)^3) • tilt (Dia.wallLor p) (c (Dia.wallMap p))

def CornerLift (odd : Bool) (c : V 3 → CM 3) (H : TDisk) : Prop :=
  ∀ p, Dia.wallScale p ≠ 0 → corner H p = touch odd c p

section

open Cal

variable {f : Field4} {c : V 3 → CM 3}

/-- Smooth division by the radial cube. -/
theorem PureCube.factor (h : PureCube f c) (hs : ContDiff ℝ ∞ f) (Y : V 3) :
    ∃ g : ℝ × V 3 → CM 4,
      SmoothNear g (0, Y) ∧
      (∀ᶠ z in 𝓝 (0, Y), f (pt z.1 z.2) = z.1 ^ 3 • g z) ∧
      g (0, Y) = embed (c Y) := by
  have hn : niceJointM (fun u Y => f (pt u Y)) 0 Y :=
    niceJointM_real.mpr (.of_contDiff (hs.comp lin_pt.contDiff))
  have hj (i j) := joint_factor (hn i j) (n := 3) (.of_forall fun y n hlt =>
    congrArg (fun A : CM 4 => A i j) (h.lower n hlt y))
  choose g hg he using hj
  let G (z : ℝ × V 3) := Matrix.of (fun i j => g i j z.1 z.2)
  refine ⟨G, SmoothNear.matrix.mpr (fun i j => niceJoint_real.mp (hg i j)), ?_, ?_⟩
  · rw [← hoodJoint_real]
    exact (eventually_all.mpr (fun i => eventually_all.mpr (he i))).mono fun _ hz =>
      Matrix.ext hz
  · rw [← h.three]
    ext i j
    have ht := hood_self (coeff_of_joint_factor (hg i j)
      (f := fun u y => f (pt u y) i j) (he i j)) 3
    rw [ite_eq_left le_rfl, Nat.sub_self, coeff_zero] at ht
    exact ht.symm

variable [Dia.API] [Collar.Theory] {p : cyl}

theorem PureCube.carry (h : PureCube f c) (hs : ContDiff ℝ ∞ f) (hp : Dia.wallScale p ≠ 0)
    (odd : Bool) (k : ℝ → CM 4)
    (hk : ∀ᶠ u in 𝓝 (0 : ℝ),
      k u = sign odd (pier p u) • tilt (rim p u) (f (coord (pier p u)))) :
    (∀ n < 3, coeffM n k 0 = 0) ∧ coeffM 3 k 0 = embed (touch odd c p) := by
  let e := sign odd (pier p 0)
  let F u := coord (pier p u)
  let j u := (r (F u), y (F u))
  have hr := pier_regular hp
  have hj₀ : j 0 = (0, Dia.wallMap p) := by
    unfold j F; rw [coord_pier_zero]
    rfl
  have hj : SmoothNear j 0 := by
    filter_upwards [near_pier p, (near_pier p).continuousAt.eventually
      (eventually_regular hr)] with u hu hs
    exact (lin_r.prod lin_y).contDiff.contDiffAt.comp _ ((smooth_coord hs).comp _ hu)
  obtain ⟨g, hg, he, hg₀⟩ := h.factor hs (Dia.wallMap p)
  rw [← hj₀] at hg he hg₀
  let K u := e • width p u ^ 3 • tilt (rim p u) (g (j u))
  have hn : niceAtM K 0 := by
    rw [niceAtM_real]
    filter_upwards [near_width hp, near_rim hp, hg.comp hj] with u hw hr hg
    exact ((contDiffAt_const (c := e)).smul
      ((hw.pow 3).smul (smooth_tilt.contDiffAt.comp _ (hr.prodMk hg))) : _)
  have eq : k =ᶠ[hoodAt 0] fun u => u ^ 3 • K u := by
    rw [hoodAt_real]
    have hp' := (near_pier p).continuousAt
    filter_upwards [hk, hp'.eventually (eventually_regular hr),
      hp'.eventually (eventually_sign odd hr), hj.continuousAt.eventually he,
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (show |(0:ℝ)| < 2 by norm_num)))]
      with u hu hr' he' hg' hs
    change f (pt (r (F u)) (y (F u))) = r (coord (pier p u)) ^ 3 • g (j u) at hg'
    rw [pt_r_y, r_coord_pier hs hr', mul_pow] at hg'
    rw [hu, he']
    change e • tilt _ (f (F u)) = _
    rw [hg', (lin_tilt _).map_smul, mul_smul, smul_comm e]
  have eqc (n : ℕ) :=
    (coeffM_congr (hn.smul_base (niceAt.id.pow 3)) eq.symm n).symm.trans
      (coeffM_pow_smul hn n 3)
  refine ⟨fun n hn => (eqc n).trans (ite_eq_right (not_le.mpr hn)), ?_⟩
  rw [eqc, ite_eq_left le_rfl, Nat.sub_self, coeffM_zero]
  unfold K
  rw [hg₀, tilt_rim_embed hp, touch, embed_smul, mul_smul, ← Complex.ofReal_pow, Complex.coe_smul]

end

/-- Difference with the mirror on a radial family. -/
def gap (k : ℝ → CM 4) (u : ℝ) : CM 4 :=
  k u - tilt Dia.radial (k (-u))

def mirrorGap (f : Field4) (X : V 4) : CM 4 :=
  f X - tilt Dia.radial (f (flipR X))

theorem smooth_mirrorGap {f : Field4} (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mirrorGap f) := by
  have hf : ContDiff ℝ ∞ flipR := by
    have : flipR = (fun X => Dia.radial *ᵥ X) := funext fun _ => (radial_mul _).symm
    rw [this]
    exact (bil_mulVec.right _).contDiff
  exact hs.sub ((lin_tilt _).contDiff.comp (hs.comp hf))

def axial : Fin 4 → ℂ := Fin.cons (-1) (fun _ => 1)

theorem tilt_radial_apply (a : CM 4) (i j) :
    tilt Dia.radial a i j = axial i * axial j * a i j := by
  have e : cm Dia.radial = diagonal axial := by
    rw [cm, Dia.radial, diagonal_map Complex.ofReal_zero]
    congr 1
    funext i
    fin_cases i <;> simp <;> rfl
  rw [tilt, e, diagonal_transpose, mul_diagonal, diagonal_mul]
  ring

open Cal in
theorem gap_coeff {k : ℝ → CM 4} (hk : niceAtM k 0) (n : ℕ) (i j) :
    coeffM n (gap k) 0 i j =
    (1 - axial i * axial j * (-1)^n) * coeffM n k 0 i j := by
  let f u := k u i j
  have hn : niceAt f 0 := hk i j
  have hn' : niceAt f (-0) := by rwa [neg_zero]
  have hn₂ : niceAt (fun u => f (-u)) 0 := hn'.comp niceAt.id.neg
  change coeff n (fun u => gap k u i j) 0 = _ * coeff n f 0
  simp only [gap, Matrix.sub_apply, tilt_radial_apply]
  change coeff n (fun u => f u - _ * f (-u)) 0 = _
  rw [coeff_sub hn ((niceAt.const _).mul hn₂),
    coeff_const_mul _ hn₂, coeff_flip hn', neg_zero]
  ring

theorem axial_zero : axial 0 = -1 := rfl
theorem axial_succ (i : Fin 3) : axial i.succ = 1 := Fin.cons_succ ..

theorem continuous_wall_matrix {n : ℕ} {f : ℝ → V 3 → CM n}
    (hf : ∀ p : cyl, Cal.niceJointM f p.1 p.2.1) :
    Continuous (fun p : cyl => f p.1 p.2.1) := by
  have hc : Continuous (fun p : cyl => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact continuous_iff_continuousAt.mpr fun p =>
    (Cal.niceJointM_real.mp (hf p)).continuousAt.comp
      (f := fun p : cyl => (p.1, p.2.1)) hc.continuousAt

theorem extend_wall [Dia.API] {E : Type} [TopologicalSpace E] [T2Space E] [Zero E]
    {f : cyl → E} (hc : Continuous f)
    (h : ∀ p, Dia.wallScale p ≠ 0 → f p = 0) (p) : f p = 0 :=
  congrFun (Continuous.ext_on Dia.wallDense hc continuous_const (fun x hx => h x hx)) p

end Lens

namespace Linked

open Lens

variable {odd : Bool} {h : Field4} {H : TDisk} {c : V 3 → CM 3}

theorem continuous_packCoef (hh : Linked odd h H) (n) :
    Continuous (fun p : cyl => FG.packCoef n H p.1 p.2.1) :=
  continuous_wall_matrix (fun _ => FG.nice_packCoef (hh.nice_disk _) _)

theorem continuous_coef (hh : Linked odd h H) (n) :
    Continuous (fun p : cyl => FG.coef n H p.1 p.2.1) :=
  continuous_wall_matrix (fun _ => FG.nice_coef (hh.nice_disk _) _)

variable [Dia.API] [Collar.Theory]

theorem tf (hh : Linked odd h H) (hl : CornerLift odd c H) (ht : ∀ Y, tr (c Y) = 0)
    (p : cyl) : FG.CubicTF baseB H p.1 p.2.1 := by
  rw [cubicTF_iff]
  have hc : Continuous (corner H) := hh.continuous_coef 3
  refine extend_wall (continuous_edge.matrix_mul hc).matrix_trace ?_ p
  intro q hq
  rw [hl q hq, touch, Matrix.mul_smul, trace_smul, tilt_trace hq, ht, smul_zero]

theorem normal (hh : Linked odd h H)
    (ha : PureCube h c) (ht : ∀ Y, tr (c Y) = 0) :
    Normal H ∧ CornerLift odd c H := by
  have hc (p : cyl) (hp : Dia.wallScale p ≠ 0) :
      (∀ n < 3, FG.packCoef n H p.1 p.2.1 = 0) ∧
      FG.packCoef 3 H p.1 p.2.1 = embed (touch odd c p) :=
    ha.carry hh.smooth hp odd _ (((near_pier p).continuousAt.eventually
      (eventually_regular (pier_regular hp))).mono fun _ hu => hh.pack hu)
  have hl : CornerLift odd c H := by
    intro p hp
    rw [corner, FG.coef_tg, (hc p hp).2]
    rfl
  refine ⟨⟨hh.toLocal, fun _ _ => hh.nice_disk _,
    fun _ _ => Eventually.of_forall hh.symm_disk, ?_, hh.tf hl ht⟩, hl⟩
  intro p
  refine ⟨fun n hn => extend_wall (hh.continuous_packCoef n)
    (fun q hq => (hc q hq).1 n (by omega)) p, fun i => ?_⟩
  refine extend_wall ((hh.continuous_packCoef 3).matrix_elem i 0) (fun q hq => ?_) p
  rw [(hc q hq).2, embed_zero_right]

omit [Collar.Theory] in
theorem gap_eq (hh : Linked odd h H) {p : cyl} (hp : Dia.wallScale p ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      gap (fun s => FG.pack H s p.1 p.2.1) u =
        sign odd (pier p u) • tilt (rim p u) (mirrorGap h (coord (pier p u))) := by
  have hn : Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have hr := (near_pier p).continuousAt.eventually (eventually_regular (pier_regular hp))
  filter_upwards [hr, hn.eventually hr,
    continuous_abs.continuousAt.eventually (gt_mem_nhds FG.zero_abs)] with u hu hv hs
  rw [gap, hh.pack hu, hh.pack hv, coord_pier_neg _ hs, sign_pier_neg _ hs, rim_neg hs hu,
    tilt_smul, tilt_tilt, mul_assoc _ Dia.radial, radial_sq, mul_one,
    mirrorGap, tilt_sub, tilt_tilt, smul_sub]

theorem gentle (hh : Linked odd h H) (hv : ∀ Y i, h (pt 0 Y) i 0 = 0)
    (ha : PureCube (mirrorGap h) (fun Y => (2 : ℂ) • c Y))
    (ht : ∀ Y, tr (c Y) = 0) :
    Gentle H ∧ CornerLift odd c H := by
  have hc (p : cyl) (hp : Dia.wallScale p ≠ 0) :=
    ha.carry (smooth_mirrorGap hh.smooth) hp odd _ (hh.gap_eq hp)
  have hg (p : cyl) (n : ℕ) (i j) (e : 1 - axial i * axial j * (-1)^n = 2) :
      2 * FG.packCoef n H p.1 p.2.1 i j =
      Cal.coeffM n (gap fun s => FG.pack H s p.1 p.2.1) 0 i j := by
    rw [gap_coeff (FG.nice_pack_zero (hh.nice_disk _)), e]
    rfl
  have hlo (p : cyl) (n : ℕ) (i j) (hn : n < 3)
      (e : 1 - axial i * axial j * (-1)^n = 2) :
      FG.packCoef n H p.1 p.2.1 i j = 0 := by
    refine extend_wall ((hh.continuous_packCoef n).matrix_elem _ _) (fun q hq => ?_) p
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    rw [hg q _ _ _ e, (hc q hq).1 n hn, mul_zero, Matrix.zero_apply]
  have hhi (p : cyl) (hp : Dia.wallScale p ≠ 0) (i j)
      (e : 1 - axial i * axial j * (-1)^3 = 2) :
      FG.packCoef 3 H p.1 p.2.1 i j = embed (touch odd c p) i j := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    rw [hg p _ _ _ e, (hc p hp).2]
    unfold touch
    rw [tilt_smul, smul_comm _ (2 : ℂ), embed_smul, Matrix.smul_apply, smul_eq_mul]
  have hl : CornerLift odd c H := by
    intro p hp
    rw [corner, FG.coef_tg]
    exact Matrix.ext fun i j => hhi p hp i.succ j.succ (by norm_num [axial_succ])
  refine ⟨⟨hh.toLocal, fun _ _ => hh.nice_disk _,
    fun _ _ => Eventually.of_forall hh.symm_disk, ?_, hh.tf hl ht⟩, hl⟩
  intro p
  constructor
  · intro i
    rw [← FG.packCoef_zero]
    refine extend_wall ((hh.continuous_packCoef 0).matrix_elem _ _) (fun q hq => ?_) p
    have he := FG.sym_block_zero (hh.symm _) (hv (Dia.wallMap q))
    rw [← embed_block] at he
    rw [FG.packCoef_zero, hh.pack_zero hq he, Matrix.smul_apply, embed_zero_right, smul_zero]
  · rw [FG.coef_tg]
    exact Matrix.ext fun i j => hlo p 1 i.succ j.succ (by decide) (by norm_num [axial_succ])
  · exact hlo p _ _ _ (by decide) (by norm_num [axial_zero])
  · intro i
    exact hlo p _ _ _ (by decide) (by norm_num [axial_zero, axial_succ])
  · refine extend_wall ((hh.continuous_packCoef 3).matrix_elem _ _) (fun q hq => ?_) p
    rw [hhi q hq 0 0 (by norm_num [axial_zero]), embed_zero_right]

end Linked

namespace Lens

theorem tilt_radial_embed (a : CM 3) : tilt Dia.radial (embed a) = embed a := by
  ext i j
  rw [tilt_radial_apply]
  cases i using Fin.cases
  · rw [embed_zero_left, mul_zero]
  cases j using Fin.cases
  · rw [embed_zero_right, mul_zero]
  rw [axial_succ, axial_succ, one_mul, one_mul]

theorem nice_radial {h : Field4} (hs : ContDiff ℝ ∞ h) (Y : V 3) :
    Cal.niceAtM (fun u => h (pt u Y)) 0 :=
  Cal.niceAtM_real.mpr (.of_contDiff (hs.comp (lin_pt.contDiff.comp₂ contDiff_id contDiff_const)))

theorem mirrorGap_jet {h : Field4} (hs : ContDiff ℝ ∞ h) (n : ℕ) (Y : V 3) :
    jet n (mirrorGap h) Y =
      jet n h Y - (-1 : ℂ)^n • tilt Dia.radial (jet n h Y) := by
  ext i j
  change Cal.coeffM _ (gap fun u => h (pt u Y)) _ i j = _
  rw [gap_coeff (nice_radial hs _), Matrix.sub_apply, Matrix.smul_apply,
    tilt_radial_apply, smul_eq_mul]
  change _ * jet n h Y i j = _
  ring

theorem jet_zero (h : Field4) (Y : V 3) : jet 0 h Y = h (pt 0 Y) :=
  Cal.coeffM_zero _ _

end Lens

namespace Linked

open Lens

variable [Dia.API] [Collar.Theory] {odd : Bool} {h : Field4} {H : TDisk}

theorem gentle_jet {a b c : V 3 → CM 3} (hh : Linked odd h H)
    (h0 : ∀ Y, h (pt 0 Y) = embed (a Y)) (h1 : ∀ Y, jet 1 h Y = 0)
    (h2 : ∀ Y, jet 2 h Y = embed (b Y)) (h3 : ∀ Y, jet 3 h Y = embed (c Y))
    (ht : ∀ Y, tr (c Y) = 0) :
    Gentle H ∧ CornerLift odd c H := by
  refine hh.gentle (fun _ _ => by rw [h0, embed_zero_right]) ⟨?_, ?_⟩ ht
  · intro n hn Y
    rw [mirrorGap_jet hh.smooth]
    interval_cases n
    · rw [jet_zero, h0, tilt_radial_embed, pow_zero, one_smul, sub_self]
    · rw [h1, tilt_zero, smul_zero, sub_self]
    · rw [h2, tilt_radial_embed, neg_sq, one_pow, one_smul, sub_self]
  · intro Y
    rw [mirrorGap_jet hh.smooth, h3, tilt_radial_embed, embed_smul,
      show (-1 : ℂ)^3 = -1 by norm_num, neg_one_smul, sub_neg_eq_add, two_smul]

/-- Near the wall, pure tangential and radially even. -/
theorem gentle_even (hh : Linked odd h H)
    (he : ∀ Y, ∀ᶠ u in 𝓝 (0 : ℝ),
      h (pt (-u) Y) = h (pt u Y) ∧ ∀ i, h (pt u Y) 0 i = 0) :
    Gentle H ∧ corner H = 0 := by
  have hj (Y) (n) : jet n (mirrorGap h) Y = 0 := by
    have hz : (fun u => mirrorGap h (pt u Y)) =ᶠ[Cal.hoodAt 0] 0 := by
      rw [Cal.hoodAt_real]
      filter_upwards [he Y] with u hu
      have he := FG.sym_block_zero (hh.symm (pt u Y))
        (fun i => ((hh.symm _).apply _ _).trans (hu.2 i))
      rw [← embed_block] at he
      rw [mirrorGap, flipR, r_pt, y_pt, hu.1, he, tilt_radial_embed, sub_self, Pi.zero_apply]
    rw [jet, ← Cal.coeffM_congr (.const 0) hz.symm]
    exact Matrix.ext fun _ _ => Cal.coeff_const_zero _
  obtain ⟨hH, hl⟩ := hh.gentle (c := 0)
    (fun Y i => ((hh.symm _).apply _ _).trans ((mem_of_mem_nhds (he Y)).2 i))
    ⟨fun _ _ _ => hj .., fun _ => by rw [hj, Pi.zero_apply, smul_zero, embed_zero]⟩
    (fun _ => tr_zero)
  have hc : Continuous (corner H) := hh.continuous_coef 3
  exact ⟨hH, funext (extend_wall hc (fun p hp => by
    rw [hl _ hp, touch, Pi.zero_apply, tilt_zero, smul_zero]))⟩

end Linked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
