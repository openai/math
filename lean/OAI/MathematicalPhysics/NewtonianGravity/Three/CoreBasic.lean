module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic

/-!
# Basic laws of encounter coordinates

Nondegeneracy of the forms, symmetries, and the angular momentum map in §T.1.
Also horizontal tide multiplier, normalizations and covariance.
-/

/-! ## Basic geometry -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Symp
open scoped Topology FastNormed FastCore

namespace Dim

variable (D : Dim)

theorem baseForm_isSymp {r} (hr : r ≠ 0) : IsSymp (D.baseForm r) :=
  (Y.isSymp_omega.smul (inv_ne_zero hr)).prodForm (isSymp_canon _)

theorem boxForm_isSymp {r} (hr : r ≠ 0) : IsSymp (D.boxForm r) :=
  (D.baseForm_isSymp hr).prodForm (pairsForm_isSymp _)

open ContinuousLinearMap

theorem yaw_zero : D.yaw 0 = 1 := by
  rw [yaw, Spinor.yaw_zero]
  rfl

theorem yaw_add (s t : ℝ) (b : D.Base) :
    D.yaw (s + t) b = D.yaw s (D.yaw t b) :=
  Prod.ext rfl (Spinor.yaw_add D.hd s t b.2)

theorem yaw_two_pi : D.yaw (2 * Real.pi) = D.deckBase := by
  have h := Spinor.yaw_add_two_pi (d := D.d) 0
  rw [zero_add, Spinor.yaw_zero] at h
  rw [yaw, h]; rfl

theorem J_yaw (r t : ℝ) (b : D.Base) : D.J r (D.yaw t b) = D.J r b :=
  congrArg (r⁻¹ • Y.angular b.1 + ·) (Spinor.J_yaw D.hd t b.2)

theorem J_deckBase (r : ℝ) (b : D.Base) : D.J r (D.deckBase b) = D.J r b := by
  rw [← D.yaw_two_pi, J_yaw]

theorem yaw_preserves (r t : ℝ) :
    Preserves (D.baseForm r) (D.baseForm r) (D.yaw t) :=
  (preserves_one (r⁻¹ • Y.omega D.Ext D.d)).prodMap (Spinor.preserves_yaw D.hd t)

namespace Symmetry

variable {D} (g : D.Symmetry)

theorem action_pos : 0 < g.action := pow_pos g.pos 2
theorem length_pos : 0 < g.length := pow_pos g.action_pos 2
theorem speed_pos : 0 < g.speed := inv_pos.mpr g.action_pos
theorem energy_pos : 0 < g.energy := inv_pos.mpr g.length_pos
theorem time_pos : 0 < g.time := pow_pos g.action_pos 3

theorem length_mul_speed : g.length * g.speed = g.action := by
  rw [length, speed, sq, mul_assoc, mul_inv_cancel₀ g.action_pos.ne', mul_one]

theorem intF_ne_zero : g.intF ≠ 0 := Spinor.ne_zero_of_unit g.unit

theorem isRot_intR : IsRot g.intR := Spinor.isRot_frame D.hd g.intF_ne_zero

theorem I_spinor (w : Spinor D.d) :
    (g.spinor w).I = g.action * w.I := by
  rw [spinor, smul_apply, Spinor.I_smul, Spinor.I_mul D.hd, g.unit, one_mul]
  rfl

theorem frame_spinor (w : Spinor D.d) :
    (g.spinor w).frame = g.intR * w.frame := by
  rw [spinor, smul_apply, Spinor.frame_smul D.hd g.pos.ne', Spinor.frame_mul D.hd]
  rfl

theorem J_base (hg : g.Diag) (r : ℝ) (b : D.Base) :
    D.J r (g.base b) = g.action • wedgeMap g.intR (D.J r b) := by
  change r⁻¹ • Y.angular (g.stick b.1) + Spinor.J (g.spinor b.2) = _
  rw [stick, comp_apply, Y.angular_scale, length_mul_speed,
    Y.angular_act, (hg : g.extR = g.intR),
    spinor, smul_apply, Spinor.J_smul D.hd, Spinor.J_mul D.hd, g.unit, one_smul,
    J, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_add, smul_comm r⁻¹]
  rfl

theorem base_yaw (t : ℝ) (b : D.Base) :
    g.base (D.yaw t b) = D.yaw t (g.base b) := by
  refine Prod.ext rfl ?_
  change g.spinor (Spinor.yaw t b.2) = Spinor.yaw t (g.spinor b.2)
  rw [spinor, smul_apply, smul_apply, ContinuousLinearMap.map_smul, Spinor.yaw_mul D.hd]

theorem inputs_phys (hg : g.Diag) (r : ℝ) (w : D.Weights) (e : ℝ) :
    g.inputs (D.phys r w e) = D.phys r w (g.energy * e) := by
  have h : g.mat 1 = 1 := by
    change g.extR * vadj g.intR = 1
    rw [(hg : g.extR = g.intR), g.isRot_intR.isOrth.mul_vadj]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
  change g.mat (r • 1) = r • 1
  rw [ContinuousLinearMap.map_smul, h]

theorem spinor_preserves :
    Preserves (g.action • canon _) (canon _) g.spinor :=
  (Spinor.preserves_mul D.hd g.unit).smul_map g.factor

theorem stick_preserves :
    Preserves (g.action • Y.omega _ _) (Y.omega _ _) g.stick := by
  intro x y
  rw [stick, comp_apply, comp_apply, Y.omega_scale, length_mul_speed,
    Y.omega_act g.rot.norm_map]
  rfl

theorem base_preserves (r : ℝ) :
    Preserves (g.action • D.baseForm r) (D.baseForm r) g.base := by
  rw [baseForm, smul_prodForm, smul_comm g.action r⁻¹]
  exact (g.stick_preserves.smul r⁻¹).prodMap g.spinor_preserves

theorem box_preserves (r : ℝ) :
    Preserves (g.action • D.boxForm r) (D.boxForm r) g.box := by
  rw [boxForm, smul_prodForm]
  exact (g.base_preserves r).prodMap ((preserves_one (pairsForm D.d)).smul_map g.factor)

theorem base_bijective : Function.Bijective g.base :=
  ((g.base_preserves 1).isInvertible
    ((D.baseForm_isSymp one_ne_zero).smul g.action_pos.ne')).bijective

theorem stick_bijective : Function.Bijective g.stick :=
  (g.stick_preserves.isInvertible (Y.isSymp_omega.smul g.action_pos.ne')).bijective

theorem spinor_bijective : Function.Bijective g.spinor :=
  (g.spinor_preserves.isInvertible ((isSymp_canon _).smul g.action_pos.ne')).bijective

end Symmetry

theorem diagonal_rot (w : Spinor D.d) (hw : Spinor.dot w w = 1) : IsRot w.frame :=
  Spinor.isRot_frame D.hd (Spinor.ne_zero_of_unit hw)

/-- A physical symmetry, combining similarity with a rotation. -/
def diagonal (fac : ℝ) (h : 0 < fac) (w : Spinor D.d) (hw : Spinor.dot w w = 1) :
    D.Symmetry where
  factor := fac
  pos := h
  extR := w.frame
  rot := D.diagonal_rot w hw
  intF := w
  unit := hw

theorem exists_diagonal (R : V D.d →L[ℝ] V D.d) (hR : IsRot R)
    (fac : ℝ) (hf : 0 < fac) :
    ∃ g : D.Symmetry, g.Diag ∧ g.extR = R ∧ g.factor = fac := by
  obtain ⟨w, hw, rfl⟩ := Spinor.exists_unit_frame D.hd hR
  exact ⟨D.diagonal fac hf w hw, rfl, rfl, rfl⟩

open Spinor in
/-- Transitivity on nonzero spinors. -/
theorem exists_spinor {s t : Spinor D.d} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ g : D.Symmetry, g.Diag ∧ g.spinor s = t := by
  let w : Spinor D.d := (dot s s)⁻¹ • Spinor.mul t (bar s)
  have h : Spinor.mul w s = t := by
    dsimp only [w]
    rw [mul_smul_left, Spinor.mul_assoc D.hd, bar_mul_self D.hd,
      ContinuousLinearMap.map_smul, Spinor.mul_one D.hd,
      inv_smul_smul₀ (dot_self_pos hs).ne']
  have hw : w ≠ 0 := by
    intro e
    rw [e, ContinuousLinearMap.map_zero, zero_apply] at h
    exact ht h.symm
  have hp := Real.sqrt_pos.mpr (dot_self_pos hw)
  refine ⟨D.diagonal _ hp _ (dot_toUnit hw), rfl, ?_⟩
  change Real.sqrt (dot w w) • Spinor.mul w.toUnit s = t
  rw [toUnit, mul_smul_left, smul_inv_smul₀ hp.ne', h]

theorem deck_rot : IsRot (1 : V D.d →L[ℝ] V D.d) := IsRot.one

theorem deck_unit : Spinor.dot (-(Spinor.one D.d)) (-(Spinor.one D.d)) = 1 := by
  rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_neg, neg_apply, neg_neg,
    Spinor.dot_one D.hd]

/-- Deck involution as a symmetry. -/
def deck : D.Symmetry where
  factor := 1
  pos := zero_lt_one
  extR := 1
  rot := D.deck_rot
  intF := -Spinor.one D.d
  unit := D.deck_unit

theorem deck_diag : D.deck.Diag := by
  change 1 = Spinor.frame (-Spinor.one D.d)
  rw [Spinor.frame_neg D.hd, Spinor.frame_one D.hd]

theorem deck_factor : D.deck.factor = 1 := rfl
theorem deck_extR : D.deck.extR = 1 := rfl
theorem deck_action : D.deck.action = 1 := one_pow _

theorem deck_length : D.deck.length = 1 := by rw [Symmetry.length, deck_action, one_pow]

theorem deck_speed : D.deck.speed = 1 := by rw [Symmetry.speed, deck_action, inv_one]

theorem deck_energy : D.deck.energy = 1 := by rw [Symmetry.energy, deck_length, inv_one]

theorem deck_time : D.deck.time = 1 := by rw [Symmetry.time, deck_action, one_pow]

theorem deck_spinor : D.deck.spinor = -1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  change (1 : ℝ) • Spinor.mul (-Spinor.one D.d) w = -w
  rw [one_smul, ContinuousLinearMap.map_neg, neg_apply, Spinor.one_mul D.hd]

theorem deck_stick : D.deck.stick = 1 := by
  refine ContinuousLinearMap.ext fun y => ?_
  rw [Symmetry.stick, comp_apply, deck_extR, deck_speed, deck_length, Y.act_one,
    Y.scale_same, one_smul]
  rfl

theorem deck_inputs : D.deck.inputs = 1 := by
  have hmat : D.deck.mat = 1 := by
    refine ContinuousLinearMap.ext fun A => ?_
    change D.deck.extR * (A * vadj D.deck.intR) = A
    rw [← (D.deck_diag : D.deck.extR = _), deck_extR, one_mul, vadj_one, mul_one]
  rw [Symmetry.inputs, deck_energy, one_smul, Symmetry.fieldMap, hmat]
  rfl

theorem deck_base : D.deck.base = D.deckBase := by
  rw [Symmetry.base, deck_stick, deck_spinor]; rfl

theorem deck_box : D.deck.box = D.deckBox := by
  rw [Symmetry.box, deck_base, Symmetry.z, deck_factor, one_smul]; rfl

theorem deck_vbox : D.deck.vbox = D.deckBox := by
  rw [Symmetry.vbox, deck_base]; rfl

theorem deck_state : D.deck.state = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [Symmetry.state, comp_apply, deck_extR, deck_action, rotatePhase_one, similarity_one]
  rfl

open scoped RealInnerProductSpace

theorem baseForm_skew (r : ℝ) : IsSkew (D.baseForm r) :=
  (Y.isSymp_omega.skew.smul _).prodForm (isSymp_canon _).skew

theorem analyticAt_J (r : ℝ) (b : D.Base) : AnalyticAt ℝ (D.J r) b :=
  ((Y.contDiff_angular.contDiffAt.analyticAt.fun_comp analyticAt_fst).const_smul
    (c := r⁻¹)).fun_add ((Spinor.analyticAt_J D.hd _).fun_comp analyticAt_snd)

theorem fderiv_J_apply (r : ℝ) (b v : D.Base) :
    fderiv ℝ (D.J r) b v =
      r⁻¹ • fderiv ℝ Y.angular b.1 v.1 + fderiv ℝ Spinor.J b.2 v.2 := by
  have h₁ := (Y.contDiff_angular.contDiffAt.analyticAt.differentiableAt.hasFDerivAt.comp
    b hasFDerivAt_fst).const_smul r⁻¹
  have h₂ := (Spinor.analyticAt_J D.hd _).differentiableAt.hasFDerivAt.comp b hasFDerivAt_snd
  exact DFunLike.congr_fun (h₁.add h₂).fderiv v

private theorem hasDerivAt_act (y : D.Stick) {a : Biv D.d} (ha : ‖a‖ = 1) :
    HasDerivAt (fun t => Y.act (turn a t) y) (Y.act (spin a) y) 0 := by
  let actY : (V D.d →L[ℝ] V D.d) →L[ℝ] D.Stick :=
    Y.rows (fun i => apply ℝ _ (Y.gap (some i) y)) (fun i => apply ℝ _ (Y.leafMom i y))
  have h := hasDerivAt_turn D.hd ha 0
  rw [turn_zero, mul_one] at h
  exact actY.hasFDerivAt.comp_hasDerivAt 0 h

/-- Each unit axis gives a curve of rotations through the identity on the
base, whose velocity at zero pairs under the form to give the corresponding
component of the differential of angular momentum. -/
theorem moment_rotation {a : Biv D.d} (ha : ‖a‖ = 1) :
    ∃ g : ℝ → D.Symmetry, (∀ t, (g t).Diag ∧ (g t).factor = 1 ∧ (g t).extR = turn a t) ∧
      ∀ b, (g 0).base b = b ∧ ∃ u,
        HasDerivAt (fun t => (g t).base b) u 0 ∧
        ∀ r v, D.baseForm r u v = ⟪a, fderiv ℝ (D.J r) b v⟫ := by
  let g (t) := D.diagonal 1 zero_lt_one _ (Spinor.dot_rot D.hd ha t)
  refine ⟨g, fun t => ⟨rfl, rfl, Spinor.frame_rot D.hd ha t⟩, fun b => ?_⟩
  have e (t) : (g t).base b =
      (Y.act (turn a t) b.1, Spinor.mul (Spinor.rot a t) b.2) := by
    change (Y.scale (((1 : ℝ) ^ 2) ^ 2) (((1 : ℝ) ^ 2)⁻¹) (Y.act (Spinor.rot a t).frame b.1),
      (1 : ℝ) • Spinor.mul (Spinor.rot a t) b.2) = _
    rw [one_pow, one_pow, inv_one, Y.scale_same, one_smul, one_smul,
      Spinor.frame_rot D.hd ha]
  constructor
  · rw [e, turn_zero, Spinor.rot_zero, Spinor.one_mul D.hd, Y.act_one]
  have h := Spinor.hasDerivAt_rot_mul D.hd ha b.2 0
  rw [Spinor.ham_J D.hd, Spinor.rot_zero, Spinor.one_mul D.hd] at h
  simp only [e]
  refine ⟨_, (D.hasDerivAt_act b.1 ha).prodMk h, fun r v => ?_⟩
  change r⁻¹ * Y.omega _ _ (Y.act (spin a) b.1) v.1 +
    canon _ ((2⁻¹ : ℝ) • Spinor.mul (Spinor.imag a) b.2) v.2 = _
  rw [fderiv_J_apply, inner_add_right, real_inner_smul_right, Y.omega_act_spin,
    ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul,
    Spinor.inner_fderiv_J D.hd, ← inv_mul_eq_div]

/-- Angular momentum conservation in the base, infinitesimal form. -/
theorem fderiv_J_eq_zero {r : ℝ} {b v : D.Base} {H : D.Base → ℝ}
    (h : HasFDerivAt H (D.baseForm r v) b)
    (hinv : ∀ᶠ b' in 𝓝 b, ∀ g : D.Symmetry, g.Diag → g.factor = 1 → g.base b = b' →
      H b' = H b) :
    fderiv ℝ (D.J r) b v = 0 := by
  ext i
  obtain ⟨g, hd, hg⟩ := D.moment_rotation (norm_axis i.isLt)
  obtain ⟨e, u, hu, hu'⟩ := hg b
  rw [show i = ⟨i, i.isLt⟩ from rfl, ← inner_axis_left i.isLt, ← hu',
    D.baseForm_skew r]
  have lim : Filter.Tendsto (fun t => (g t).base b) (𝓝 0) (𝓝 b) :=
    hu.continuousAt.tendsto.trans_eq (congrArg nhds e)
  have dz := h.comp_hasDerivAt_of_eq 0 hu e.symm
  have c := dz.unique ((hasDerivAt_const 0 (H b)).congr_of_eventuallyEq
    ((lim.eventually hinv).mono fun t h' => h' (g t) (hd t).1 (hd t).2.1 rfl))
  rw [c, neg_zero]; rfl

end Dim
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ## The horizontal multiplier -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {D : Dim}

open ContinuousLinearMap

section

variable {d : ℕ}

lemma axial_apply (a : ℂ × ℝ) (x : V d) :
    axial d a x = a.2 • x + plane d ((a.1 - a.2) * plus x) := rfl

lemma plus_axial (hd : 2 ≤ d) (a : ℂ × ℝ) (x : V d) :
    plus (axial d a x) = a.1 * plus x := by
  rw [axial_apply, map_add, map_smul, plus_plane hd, Complex.real_smul]
  ring

lemma axial_zero (d : ℕ) : axial d (0, 0) = 0 := (axial d).map_zero

lemma axial_one (d : ℕ) : axial d (1, 1) = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [axial_apply]

lemma axial_plane (z : ℂ) (x : V d) :
    axial d (z, 0) x = plane d (z * plus x) := by simp [axial_apply]

lemma axial_mul (hd : 2 ≤ d) (a b : ℂ × ℝ) :
    axial d (a * b) = axial d a * axial d b := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, axial_apply, axial_apply, plus_axial hd, axial_apply,
    smul_add, smul_smul, ← map_smul, add_assoc, ← map_add,
    Prod.snd_mul, Prod.fst_mul, Complex.ofReal_mul, Complex.real_smul]
  congr 2
  ring

lemma axial_exp (hd : 2 ≤ d) (θ : ℝ) :
    axial d (Complex.exp (Complex.I * θ), 1) = azimuth d θ := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [axial_apply, mul_comm Complex.I, plane_apply, plus_apply, azimuth,
    turn_apply, spin_north x, map_sub, map_smul, map_smul, spin_north_axis_zero,
    spin_north_axis_one hd]
  simp
  module

lemma plus_azimuth (hd : 2 ≤ d) (x : V d) (θ : ℝ) :
    plus (azimuth d θ x) = Complex.exp (Complex.I * θ) * plus x := by
  rw [← axial_exp hd, plus_axial hd]

lemma minus_azimuth (hd : 2 ≤ d) (x : V d) (θ : ℝ) :
    minus (azimuth d θ x) = Complex.exp (-Complex.I * θ) * minus x := by
  simp [minus_eq_conj_plus, plus_azimuth hd, ← Complex.exp_conj]

lemma axial_phase (hd : 2 ≤ d) (z : ℂ) (v θ : ℝ) :
    axial d (Complex.exp (Complex.I * θ) * z, v) = azimuth d θ * axial d (z, v) := by
  rw [← axial_exp hd, ← axial_mul hd]
  simp

end

lemma horiz_zero {d : ℕ} (w : Spinor d) : horiz w 0 0 = 0 := by
  rw [horiz, axial_zero, zero_comp, comp_zero]

lemma horiz_scale {d : ℕ} (w : Spinor d) (c : ℝ) (z : ℂ) (v : ℝ) :
    horiz w (c • z) (c * v) = c • horiz w z v := by
  have h : axial d (c • z, c * v) = c • axial d (z, v) := (axial d).map_smul c (z, v)
  rw [horiz, horiz, h, smul_comp, comp_smul]

lemma horiz_frame {w : Spinor D.d} (hw : w ≠ 0) (z : ℂ) (v : ℝ) (x : V D.d) :
    horiz w z v (w.frame x) = w.frame (axial D.d (z, v) x) := by
  have h : adjoint w.frame (w.frame x) = x :=
    (Spinor.isRot_frame D.hd hw).isOrth.vadj_apply_map x
  rw [horiz, comp_apply, comp_apply, h]

lemma horiz_one {w : Spinor D.d} (hw : w ≠ 0) :
    horiz w 1 1 = 1 := by
  rw [horiz, axial_one]
  exact (Spinor.isRot_frame D.hd hw).isOrth.mul_vadj

lemma analyticAt_horiz (p : Spinor D.d × ℂ × ℝ) (hw : p.1 ≠ 0) :
    AnalyticAt ℝ (fun q => horiz q.1 q.2.1 q.2.2) p := by
  have h : AnalyticAt ℝ (fun q => Spinor.frame q.1) p :=
    (Spinor.analyticAt_frame D.hd hw).comp analyticAt_fst
  exact AnalyticAt.ngClmComp h (AnalyticAt.ngClmComp (AnalyticAt.ngClm analyticAt_snd (axial D.d))
    (AnalyticAt.ngClm h vadj))

/-- Yaw on the incoming spinor can be implemented by a symmetry with
external rotation identity. This transfers the horizontal tide multiplier
`exp(iθ) z` to `z`. -/
lemma horiz_yaw {w : Spinor D.d} (hw : w ≠ 0) (θ : ℝ) :
    ∃ g : D.Symmetry, g.extR = 1 ∧ g.factor = 1 ∧ g.spinor w = Spinor.yaw θ w ∧
      ∀ z v, g.mat (horiz w (Complex.exp (Complex.I * θ) * z) v) =
        horiz (Spinor.yaw θ w) z v := by
  have e := Spinor.I_yaw D.hd θ w
  have h := (Spinor.I_pos hw).ne'
  have ht : Spinor.yaw θ w ≠ 0 :=
    fun hz => h (e.symm.trans ((congrArg Spinor.I hz).trans Spinor.I_zero))
  obtain ⟨g, -, hg⟩ := D.exists_spinor hw ht
  have a : g.factor = 1 := by
    apply (sq_eq_sq₀ g.pos.le zero_le_one).mp
    rw [one_pow]
    apply (mul_left_inj' h).mp
    change g.action * _ = _
    rw [one_mul, ← g.I_spinor, hg, e]
  refine ⟨{ g with extR := 1, rot := IsRot.one }, rfl, a, hg, ?_⟩
  intro z v
  have F : g.intR * w.frame = (Spinor.yaw θ w).frame :=
    (g.frame_spinor w).symm.trans (congrArg Spinor.frame hg)
  change w.frame * axial D.d (Complex.exp (Complex.I * θ) * z, v) *
      (vadj w.frame * vadj g.intR) =
    (Spinor.yaw θ w).frame * axial D.d (z, v) * vadj (Spinor.yaw θ w).frame
  rw [axial_phase D.two_le, ← mul_assoc w.frame, ← Spinor.frame_yaw D.hd, ← vadj_mul_V, F]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic

/-!
## Normalized units and sticking data (§CF.1)

Normalized data plus an arbitrary nonzero spinor recover the base and energy.
The normalized data are invariant under diagonal symmetry.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

variable {D : Dim}

-- Keep good-point hypotheses consistently for the API (including dot notation),
-- even where algebraic identities also hold in degenerate cases.
set_option linter.unusedSectionVars false

namespace Inputs

variable (θ : D.Inputs) (I : D.Idx) (b : D.Base)

lemma fst_cf : (θ.cf I b).1 = θ.α I b := rfl

lemma w_cf : (θ.cf I b).w = θ.w := rfl

lemma j_cf : (θ.cf I b).j = θ.j I b := rfl

namespace Good

variable {θ I b} (h : θ.Good I b)
include h

lemma I_pos : 0 < b.2.I := Spinor.I_pos h.spin

lemma j_pos : 0 < θ.j I b := div_pos h.I_pos h.sc_pos

lemma c_cf : (θ.cf I b).c b.2 = θ.c I b.1 := by
  rw [CF.c, j_cf, w_cf, div_eq_iff h.I_pos.ne', ← h.j_mul_sc, mul_left_comm,
    sc, mul_div_cancel₀ _ h.c_pos.ne']

lemma len_cf : (θ.cf I b).len b.2 = θ.len I b.1 := by
  unfold CF.len
  rw [h.c_cf]
  rfl

lemma relPos_eq (i : D.Ext) :
    Y.relPos I.visit b.1 i = θ.len I b.1 • b.2.frame ((θ.cf I b).X i) := by
  simp only [cf, CF.X]
  rw [map_smul, ← vadj_apply, (Spinor.isRot_frame D.hd h.spin).isOrth.map_vadj_apply,
    smul_inv_smul₀ h.len_pos.ne']

lemma D_eq (i : D.Ext) :
    I.D i b.1 = θ.len I b.1 • b.2.frame ((θ.cf I b).X i) := h.relPos_eq i

lemma relVel_eq (i : D.Ext) :
    Y.relVel (θ.w.site I) I.visit b.1 i = θ.c I b.1 • b.2.frame ((θ.cf I b).T i) := by
  simp only [cf, CF.T]
  rw [map_smul, ← vadj_apply, (Spinor.isRot_frame D.hd h.spin).isOrth.map_vadj_apply,
    smul_inv_smul₀ h.c_pos.ne']

lemma good_cf : (θ.cf I b).Good := by
  obtain ⟨hi, hn⟩ := (Y.mem_dom_iff_relPos I.visit).mp h.dom
  have inj : Function.Injective (θ.cf I b).X := by
    intro i j e
    apply hi
    rw [h.relPos_eq i, h.relPos_eq j, e]
  have nz (i) : (θ.cf I b).X i ≠ 0 := by
    intro e
    apply hn i
    rw [h.relPos_eq i, e, map_zero, smul_zero]
  exact ⟨⟨⟨h.pos.beta, nz⟩, inj⟩, h.j_pos, h.pos.mu⟩

lemma base_cf : (θ.cf I b).base I b.2 = b := by
  rw [CF.base, h.c_cf, h.len_cf, w_cf, ← funext h.relPos_eq, ← funext h.relVel_eq,
    ← Y.rel_apply, Y.ofRel_rel (h.pos.site_pos I)]

lemma inputs_cf : (θ.cf I b).inputs I θ.1 b.2 = θ := by
  rw [CF.inputs, h.base_cf, h.c_cf, w_cf, h.M_mul_c_sq, mul_div_cancel_left₀ _ two_ne_zero,
    B, sub_sub_cancel]

end Good
end Inputs

namespace CF

variable (p : D.CF) (I : D.Idx) (ξ : D.Field) (s : Spinor D.d)

lemma snd_base : (p.base I s).2 = s := rfl

lemma fst_inputs : (p.inputs I ξ s).1 = ξ := rfl

lemma w_inputs : (p.inputs I ξ s).w = p.w := rfl

lemma B_inputs :
    (p.inputs I ξ s).B I (p.base I s).1 = p.w.M * p.c s ^ 2 / 2 := by
  simp only [Inputs.B, Inputs.w, Inputs.lam, Inputs.e, inputs]
  exact sub_sub_cancel ..

end CF

namespace CF.Good

variable {p : D.CF} (h : p.Good) (I : D.Idx) (ξ : D.Field)

include h

lemma M_pos : 0 < p.w.M := h.pos.M_pos

private lemma ref_fac_ne_zero : 2 * √p.j * p.w.M ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 h.j_pos).ne') h.M_pos.ne'

lemma refSpinor_ne_zero : p.refSpinor ≠ 0 :=
  smul_ne_zero h.ref_fac_ne_zero (Spinor.ne_zero_of_unit (Spinor.dot_one D.hd))

lemma frame_refSpinor : p.refSpinor.frame = 1 := Spinor.frame_real D.hd h.ref_fac_ne_zero

lemma I_refSpinor : p.refSpinor.I = p.j * p.w.M ^ 2 := by
  rw [refSpinor, Spinor.I_smul, Spinor.I, Spinor.dot_one D.hd, mul_pow, mul_pow,
    Real.sq_sqrt h.j_pos.le]
  ring

lemma c_refSpinor : p.c p.refSpinor = 1 := by
  rw [c, h.I_refSpinor, div_self (mul_pos h.j_pos (pow_pos h.M_pos _)).ne']

lemma relPos_base (s : Spinor D.d) (i : D.Ext) :
    Y.relPos I.visit (p.base I s).1 i = p.len s • s.frame (p.X i) := by
  simp only [base, Y.relPos_ofRel]

lemma relVel_base (s : Spinor D.d) (i : D.Ext) :
    Y.relVel (p.w.site I) I.visit (p.base I s).1 i = p.c s • s.frame (p.T i) := by
  simp only [base, Y.relVel_ofRel (h.pos.site_pos I)]

variable {s : Spinor D.d} (hs : s ≠ 0)
include hs

lemma c_pos : 0 < p.c s :=
  div_pos (mul_pos h.j_pos (pow_pos h.M_pos _)) (Spinor.I_pos hs)

lemma len_pos : 0 < p.len s := div_pos h.M_pos (pow_pos (h.c_pos hs) _)

lemma base_dom : (p.base I s).1 ∈ Y.dom _ _ := by
  have inj := (Spinor.isRot_frame D.hd hs).isOrth.injective
  have nz := (h.len_pos hs).ne'
  refine (Y.mem_dom_iff_relPos I.visit).mpr ⟨fun i j e => h.inj (inj ?_), fun i => ?_⟩
  · rw [h.relPos_base, h.relPos_base] at e
    exact smul_right_injective _ nz e
  · rw [h.relPos_base]
    refine smul_ne_zero nz (fun e => h.nz i (inj ?_))
    rw [map_zero, e]

lemma good_inputs : (p.inputs I ξ s).Good I (p.base I s) := by
  refine ⟨h.pos, h.base_dom I hs, hs, ?_⟩
  rw [B_inputs]
  exact half_pos (mul_pos h.M_pos (pow_pos (h.c_pos hs) _))

lemma c_inputs : (p.inputs I ξ s).c I (p.base I s).1 = p.c s := by
  rw [Inputs.c, B_inputs, w_inputs, mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel_left₀ _ h.M_pos.ne', Real.sqrt_sq (h.c_pos hs).le]

lemma len_inputs : (p.inputs I ξ s).len I (p.base I s).1 = p.len s := by
  rw [Inputs.len, w_inputs, h.c_inputs I ξ hs]; rfl

lemma j_inputs : (p.inputs I ξ s).j I (p.base I s) = p.j := by
  rw [Inputs.j, Inputs.sc, snd_base, w_inputs, h.c_inputs I ξ hs, div_div_eq_mul_div, c,
    mul_div_cancel₀ _ (Spinor.I_pos hs).ne', mul_div_cancel_right₀ _ (pow_pos h.M_pos _).ne']

lemma cf_inputs : (p.inputs I ξ s).cf I (p.base I s) = p := by
  have adj := (Spinor.isRot_frame D.hd hs).isOrth.vadj_apply_map
  rw [Inputs.cf, Inputs.α, h.j_inputs I ξ hs, snd_base, w_inputs,
    h.len_inputs I ξ hs, h.c_inputs I ξ hs]
  simp only [h.relPos_base, h.relVel_base, ← vadj_apply, map_smul, adj,
    inv_smul_smul₀ (h.len_pos hs).ne', inv_smul_smul₀ (h.c_pos hs).ne']

end CF.Good

/-! ### Covariance -/

namespace Symmetry

variable (g : D.Symmetry) (θ : D.Inputs) (I : D.Idx) (y : D.Stick)
  (hw : θ.w.Pos) (hy : y ∈ Y.dom _ _)

private lemma w_eq : (g.inputs θ).w = θ.w := rfl

private lemma energy_eq : g.energy = g.speed ^ 2 := (inv_pow ..).symm

include hw hy

lemma B_inputs :
    (g.inputs θ).B I (g.stick y) = g.energy * θ.B I y := by
  have u := Y.H_scale (θ.w.site I) g.length_pos g.speed θ.lam (Y.act g.extR y)
  rw [Y.H_act _ g.rot.norm_map, ← energy_eq, energy, mul_inv_cancel₀ g.length_pos.ne',
    one_mul] at u
  rw [Inputs.B, Inputs.B, mul_sub]
  exact congrArg (· - g.energy * θ.e) u

lemma c_inputs :
    (g.inputs θ).c I (g.stick y) = g.speed * θ.c I y := by
  rw [Inputs.c, Inputs.c, g.B_inputs θ I y hw hy, w_eq, mul_left_comm, mul_div_assoc,
    Real.sqrt_mul g.energy_pos.le, energy_eq, Real.sqrt_sq g.speed_pos.le]

lemma sc_inputs :
    (g.inputs θ).sc I (g.stick y) = g.action * θ.sc I y := by
  rw [Inputs.sc, Inputs.sc, g.c_inputs θ I y hw hy, w_eq, div_mul_eq_div_div_swap, speed,
    div_inv_eq_mul, mul_comm]

lemma len_inputs :
    (g.inputs θ).len I (g.stick y) = g.length * θ.len I y := by
  rw [Inputs.len, Inputs.len, g.c_inputs θ I y hw hy, w_eq, mul_pow, div_mul_eq_div_div_swap,
    speed, inv_pow, div_inv_eq_mul, mul_comm]; rfl

lemma time_inputs :
    (g.inputs θ).time I (g.stick y) = g.time * θ.time I y := by
  rw [Inputs.time, Inputs.time, g.c_inputs θ I y hw hy, w_eq, mul_pow, div_mul_eq_div_div_swap,
    speed, inv_pow, div_inv_eq_mul, mul_comm]; rfl

end Symmetry

namespace Inputs

variable (b : D.Base)

private lemma yaw_fst (t : ℝ) : (D.yaw t b).1 = b.1 := rfl
private lemma yaw_snd (t : ℝ) : (D.yaw t b).2 = Spinor.yaw t b.2 := rfl

end Inputs

namespace Inputs.Good

variable {θ : D.Inputs} {I : D.Idx} {b : D.Base} (h : θ.Good I b)
include h

omit h in private lemma fst_base (g : D.Symmetry) : (g.base b).1 = g.stick b.1 := rfl
omit h in private lemma snd_base (g : D.Symmetry) : (g.base b).2 = g.spinor b.2 := rfl

lemma symmetry (g : D.Symmetry) :
    (g.inputs θ).Good I (g.base b) := by
  refine ⟨h.pos, (Y.scale_mem_dom g.length_pos.ne').mpr
    ((Y.act_mem_dom g.rot.isOrth.injective).mpr h.dom), ?_, ?_⟩
  · rw [snd_base]
    exact (map_ne_zero_iff _ g.spinor_bijective.injective).mpr h.spin
  · rw [fst_base, g.B_inputs θ I b.1 h.pos h.dom]
    exact mul_pos g.energy_pos h.B_pos

lemma j_symmetry (g : D.Symmetry) :
    (g.inputs θ).j I (g.base b) = θ.j I b := by
  rw [j, j, fst_base, snd_base, g.sc_inputs θ I b.1 h.pos h.dom, g.I_spinor,
    mul_div_mul_left _ _ g.action_pos.ne']

lemma cf_symmetry (g : D.Symmetry) (hg : g.Diag) :
    (g.inputs θ).cf I (g.base b) = θ.cf I b := by
  rw [cf, α, h.j_symmetry, fst_base, snd_base, g.w_eq,
    g.len_inputs θ I b.1 h.pos h.dom, g.c_inputs θ I b.1 h.pos h.dom, g.frame_spinor,
    ← vadj_apply, vadj_mul_V, ← hg]
  simp only [Symmetry.stick, ContinuousLinearMap.comp_apply, Y.relPos_scale, Y.relVel_scale,
    Pi.smul_apply, Y.relPos_act, Y.relVel_act, mul_apply_eq_comp, map_smul,
    g.rot.isOrth.vadj_apply_map, mul_inv_rev, mul_smul, inv_smul_smul₀ g.length_pos.ne',
    inv_smul_smul₀ g.speed_pos.ne']
  rfl

lemma deck : θ.Good I (D.deckBase b) := by
  have hd := h.symmetry D.deck
  rw [deck_inputs, deck_base] at hd
  exact hd

lemma cf_deck : θ.cf I (D.deckBase b) = θ.cf I b := by
  have hd := h.cf_symmetry D.deck D.deck_diag
  rw [deck_inputs, deck_base] at hd
  exact hd

lemma yaw (t : ℝ) : θ.Good I (D.yaw t b) := by
  refine ⟨h.pos, h.dom, ?_, h.B_pos⟩
  rw [yaw_snd]
  intro e
  have hi := h.I_pos
  rw [← Spinor.I_yaw D.hd t, e, Spinor.I_zero] at hi
  exact lt_irrefl _ hi

end Inputs.Good

namespace Inputs

variable (θ : D.Inputs) (I : D.Idx) (b : D.Base)

lemma j_yaw (t : ℝ) : θ.j I (D.yaw t b) = θ.j I b := by
  rw [j, yaw_fst, yaw_snd, Spinor.I_yaw D.hd]; rfl

lemma α_yaw (t : ℝ) : θ.α I (D.yaw t b) = θ.α I b := Prod.ext (θ.j_yaw ..) rfl

lemma cf_yaw (t : ℝ) :
    θ.cf I (D.yaw t b) =
      ((θ.cf I b).1, θ.w.2,
       fun i => azimuth D.d (-t) ((θ.cf I b).X i),
       fun i => azimuth D.d (-t) ((θ.cf I b).T i)) := by
  rw [cf, α_yaw, yaw_fst, yaw_snd, Spinor.frame_yaw D.hd, ← vadj_apply, vadj_mul_V,
    vadj_azimuth]
  simp only [cf, CF.X, CF.T, CF.scene, Prony.Scene.X, Prony.Scene.T, map_smul]
  rfl

end Inputs

namespace CF.Good

variable {p : D.CF} (h : p.Good) (I : D.Idx) (ξ : D.Field)
  {s : Spinor D.d} (hs : s ≠ 0) (g : D.Symmetry) (hg : g.Diag)
include h hs

lemma c_spinor : p.c (g.spinor s) = g.speed * p.c s := by
  rw [c, c, g.I_spinor, div_mul_eq_div_div_swap, div_eq_mul_inv, mul_comm]; rfl

include hg

lemma base_spinor : p.base I (g.spinor s) = g.base (p.base I s) := by
  have H := h.good_inputs I 0 hs
  have e := (H.symmetry g).base_cf
  rw [H.cf_symmetry g hg, h.cf_inputs I 0 hs] at e
  exact e

lemma inputs_spinor :
    p.inputs I (g.fieldMap ξ) (g.spinor s) = g.inputs (p.inputs I ξ s) := by
  have H := h.good_inputs I ξ hs
  have e := (H.symmetry g).inputs_cf
  rw [H.cf_symmetry g hg, h.cf_inputs I ξ hs] at e
  exact e

end CF.Good
end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

variable {D : Dim} {I : D.Idx} {a : D.Args}

theorem loc_symmetry (h : a.1.Good I a.2.1) (g : D.Symmetry) :
    Dim.Args.loc (g.vargs a) I = a.loc I := by
  refine Prod.ext ?_ rfl
  exact Prod.ext (h.j_symmetry g) rfl

theorem Dim.slowData_yaw (D : Dim) (t : ℝ) (b : D.Base) :
    D.slowData (D.yaw t b) = D.slowData b :=
  Prod.ext rfl (Spinor.J_yaw D.hd t b.2)

theorem Dim.recover_slow (D : Dim) (I : D.Idx) (θ : D.Inputs) (b : D.Base) :
    D.recover I (θ, D.slowData b) = θ.α I b :=
  Prod.ext (congrArg (· / θ.sc I b.1) (Spinor.norm_J D.hd b.2)) rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three
