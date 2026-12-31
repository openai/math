module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.TubeBasic
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix

import Mathlib.Analysis.Calculus.Deriv.Prod


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Elementary geometry and the tilted frame
-/

section

/-- Axial component. -/
def vert : AsymptoticVector3 →L[𝓡] 𝓡 := .proj 2

/-- Dilation field. -/
def dil : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := inj2.comp hor

lemma dil_apply (x : AsymptoticVector3) : dil x = inj2 (hor x) := rfl

/-- Projection to axis. -/
def foot : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  pair3.toContinuousLinearMap.comp ((0 : AsymptoticVector3 →L[𝓡] AsymptoticVector2).prod vert)

lemma foot_apply (x : AsymptoticVector3) : foot x = mk3 0 (x 2) := rfl

lemma foot_add_dil (x : AsymptoticVector3) : foot x + dil x = x := by
  apply ext_hor <;> simp [foot_apply, dil_apply]

lemma ndil (x : AsymptoticVector3) : ‖dil x‖ = ‖hor x‖ := norm_inj2 _

lemma nfoot (x : AsymptoticVector3) : ‖foot x‖ = ‖x 2‖ := by simp [foot_apply]

attribute [scoped trop_rule] norm_hor_le norm_inj2 ndil nfoot O2.norm_spin2 O2.norm_spin
attribute [scoped trop_rule] norm_radSq norm_dotProduct_le norm_crossProduct_le

attribute [scoped trop_rule] norm_mulVec_le

/-! ### Tilted frame -/

section
variable (T : Tube)

/-- Horizontal projection along tilt. -/
def along (x : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] AsymptoticVector2 :=
  hor.comp ((ContinuousLinearMap.id ..) - vert.smulRight (T.tilt x))

lemma along_apply (x v : AsymptoticVector3) :
    along T x v = hor v - v 2 • hor (T.tilt x) :=
  show hor (v - v 2 • T.tilt x) = _ from by rw [map_sub, map_smul]

/-- Normal as a linear functional. -/
def normalk (x : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] 𝓡 :=
  (radSq x)⁻¹ • (dotBiLinear (hor x)).comp (along T x)

lemma normal_eq (x v : AsymptoticVector3) :
    normal T x v = hor x ⬝ᵥ along T x v / radSq x := rfl

lemma normalk_apply (x v : AsymptoticVector3) : normalk T x v = normal T x v :=
  (div_eq_inv_mul ..).symm

lemma normal_add (x v w : AsymptoticVector3) :
    normal T x (v + w) = normal T x v + normal T x w := by
  simp only [← normalk_apply, map_add]

lemma normal_smul (x : AsymptoticVector3) (a : 𝓡) (v : AsymptoticVector3) :
    normal T x (a • v) = a • normal T x v := by
  simp only [← normalk_apply, map_smul]

lemma normal_zero (x : AsymptoticVector3) : normal T x 0 = 0 := by rw [← normalk_apply, map_zero]

lemma normal_spin (x : AsymptoticVector3) : normal T x (O2.spin x) = 0 := by
  simp [normal_eq, along_apply, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Spin coefficient. -/
def az (x v : AsymptoticVector3) : 𝓡 := O2.spin2 (hor x) ⬝ᵥ along T x v / radSq x

lemma normal_le (x v : AsymptoticVector3) :
    ‖normal T x v‖ ≤ ‖along T x v‖ / ‖hor x‖ := by rw [normal_eq]; trop []

lemma az_le (x v : AsymptoticVector3) :
    ‖az T x v‖ ≤ ‖along T x v‖ / ‖hor x‖ := by unfold az; trop []

private lemma decomp2 {x y : AsymptoticVector2} (h : x = 0 → y = 0) :
    (x ⬝ᵥ y / (x ⬝ᵥ x)) • x + ((O2.spin2 x) ⬝ᵥ y / (x ⬝ᵥ x)) • O2.spin2 x = y := by
  by_cases hx : x = 0
  · simp [h hx, hx]
  simp only [div_eq_inv_mul, mul_smul, ← smul_add]
  suffices (x ⬝ᵥ y) • x + ((O2.spin2 x) ⬝ᵥ y) • O2.spin2 x = (x ⬝ᵥ x) • y by
    rw [this, inv_smul_smul₀ (asymptoticVector_dot_self_pos hx).ne']
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> ring

variable {T} [Params] {x : AsymptoticVector3}

lemma ray_ne (r : T.Ready) (hx : x ∈ T.space) : T.ray x 2 ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr (zero_lt_one.trans_le (r.charge_lb hx.1))).trans_le
    (r.ray_fast hx))

lemma tilt_vert (r : T.Ready) (hx : x ∈ T.space) : T.tilt x 2 = 1 :=
  inv_mul_cancel₀ (ray_ne r hx)

lemma along_le (r : T.Ready) (hx : x ∈ T.space) (v) :
    ‖along T x v‖ ≤ max ‖hor v‖ (dn 1e-8 * ‖hor x‖ * ‖v 2‖) := by
  rw [along_apply]
  trop [r.tilt_le hx]

lemma decomp (r : T.Ready) (hx : x ∈ T.space) {v} (h : hor x = 0 → hor v = 0) :
    normal T x v • dil x + az T x v • O2.spin x + v 2 • T.tilt x = v := by
  apply ext_hor
  · rw [map_add, map_add, map_smul, map_smul, map_smul, O2.hor_spin,
      dil_apply, hor_inj2, ← eq_sub_iff_add_eq, ← along_apply]
    apply decomp2
    intro hx'
    rw [← norm_le_zero_iff]
    refine (along_le r hx v).trans ?_
    simp [hx', h hx']
  · simp [tilt_vert r hx, dil_apply]

/-- For a curl, normal coefficient needs only tangential derivatives! -/
lemma normal_ccurl (r : T.Ready) (hx : x ∈ T.space) (p : AsymptoticVector3 → AsymptoticVector3) :
    normal T x (ccurl univ p x) =
      (T.tilt x ⬝ᵥ dirDerivWithin univ (O2.spin x) p x -
        O2.spin x ⬝ᵥ dirDerivWithin univ (T.tilt x) p x) /
      radSq x := by
  rw [normal_eq, ← jacobianWithin_mulVec,
    ← jacobianWithin_mulVec, ← dot_cross_axial, ← ccurl_eq_axial]
  apply congrArg (· / _)
  generalize ccurl univ p x = v
  simp [dotProduct, along_apply, Fin.sum_univ_two, Fin.sum_univ_three, cross_apply,
    tilt_vert r hx]
  ring

/-- Supply to `trop` for quick use of the scale bounds. -/
lemma levels (r : T.Ready) (hx : x ∈ T.space) :
    dn (-200) ≤ T.radius x ∧ T.radius x ≤ 1 ∧
    1 ≤ T.depth x ∧ T.depth x ≤ dn 1.03 :=
  ⟨r.ell_lb hx.1, r.ell_le hx.1, r.charge_lb hx.1, r.charge_le hx.1⟩

omit [Params] in
lemma cost_eq (T : Tube) (x) :
    T.depthCost x = T.depth x * Real.sqrt (T.depth x) := rfl

lemma weakRadius_eq (T : Tube) (x) :
    weakRadius T x = max (T.radius x) (dn (-0.8)) := rfl

lemma weakCost_eq (T : Tube) (x) (r) :
    weakCost T x r = r ^ 3 * max 1 (weakRadius T x / r) ^ 2 := rfl

attribute [scoped trop_rule] cost_eq weakRadius_eq weakCost_eq

end

/-! ### State components -/

lemma normVoxel (x : Voxel) :
    ‖x‖ = max (max ‖shift x‖ ‖disp x‖) (max ‖vort x‖ (max ‖tangent x‖ ‖weight x‖)) := rfl

lemma voxel_le {x : Voxel} {A : ℝ} (hc : ‖shift x‖ ≤ A) (hd : ‖disp x‖ ≤ A)
    (hw : ‖vort x‖ ≤ A) (ht : ‖tangent x‖ ≤ A) (ha : ‖weight x‖ ≤ A) :
    ‖x‖ ≤ A := by rw [normVoxel]; exact max_le (max_le hc hd) (max_le hw (max_le ht ha))

lemma null_iff (x : Voxel) : x.2 = 0 ↔ vort x = 0 ∧ tangent x = 0 ∧ weight x = 0 :=
  Prod.ext_iff.trans (and_congr_right' Prod.ext_iff)

section
variable (s : Straight) (x : Pair)
lemma shift_ini : shift (s.initial x) = 0 := rfl
lemma disp_ini : disp (s.initial x) = 0 := rfl
lemma vort_ini : vort (s.initial x) = s.b x.2 • O2.spin x.2 := rfl
lemma tangent_ini : tangent (s.initial x) = s.g x.2 • O2.spin x.2 := rfl
lemma weight_ini : weight (s.initial x) = s.a x.2 := rfl
end

end

/-!
## The conormal probes and their spatial motions

See the `Tube` section in `../Dynamics.lean` for setup.
-/

section

lemma disc_rotate (x : AsymptoticVector3) : Disc (fun z => O2.rotate z x) :=
  Disc.rotate Disc.id (.const x) fun _ hz => by simpa using hz.le

lemma rotate_disp {z : 𝓡} (hz : ‖z‖ < 1) (x : AsymptoticVector3) :
    ‖O2.rotate z x - x‖ ≤ ‖z‖ * ‖x‖ := by
  have d := (disc_rotate x).bdisc fun z _ => ((O2.proper z).norm_act x).le
  simpa using d.norm_sub_le hz (y := 0) (by simp)

section
variable [Params] {T : Tube} (r : T.Ready) (P : Probe)
variable {x y : AsymptoticVector3} {z : 𝓡}

include r in
lemma move_disc (hx : x ∈ T.space) : Disc (fun z => P.move T z x) := by
  cases P with
  | tiny => exact (Disc.const x).add (.smul .id (.const _))
  | phase => exact .const x
  | rotate => exact disc_rotate x
  | dilate => exact (Disc.const x).add (.smul (.mul .id (.const _)) (.const _))
  | twist => exact r.around_disc hx

include r in
lemma move_reg (hz : ‖z‖ < 1) : RegularOn (P.move T z) T.space := by
  cases P with
  | tiny => exact .add .id (.const _)
  | phase => exact .id
  | rotate => exact .clm .id (O2.rotate z)
  | dilate => exact .add .id (.smul (.const _) (.clm .id dil))
  | twist => exact r.around_reg hz

include r in
lemma move_zero (hx : x ∈ T.space) : P.move T 0 x = x := by
  cases P <;> simp [Probe.move, r.around_zero hx]

lemma turn_zero (δ) : P.turn 0 δ = δ := by cases P <;> simp [Probe.turn]

include r in
lemma act_zero {p} (hp : p ∈ T.dom) : P.act T 0 p = p :=
  Prod.ext (turn_zero P p.1) (move_zero r P hp.2)

variable [FarApart]

include r

lemma move_near (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    ‖P.move T z x - x‖ < 1 := by
  cases P with
  | tiny v hv =>
    rw [Probe.move, add_sub_cancel_left]
    trop [hz, hv]
  | phase => simp [Probe.move]
  | rotate =>
    apply (rotate_disp hz x).trans_lt
    exact (mul_le_of_le_one_right (norm_nonneg _) (Tube.norm_le_one hx)).trans_lt hz
  | dilate =>
    rw [Probe.move, add_sub_cancel_left, norm_smul, norm_inj2]
    trop [Tube.hor_le_one hx, hz]
  | twist => exact r.around_lt hz hx

lemma move_mem (hz : ‖z‖ < 1) (hx : x ∈ T.space) : P.move T z x ∈ T.space :=
  Tube.space_near hx (move_near r P hz hx)

lemma act_mem (hz : ‖z‖ < 1) {p} (hp : p ∈ T.dom) : P.act T z p ∈ T.dom :=
  ⟨turn_mem P hz hp.1, move_mem r P hz hp.2⟩

lemma move_lip (hz : ‖z‖ < 1) (hx : x ∈ T.space) (hy : y ∈ T.space) :
    ‖P.move T z x - x - (P.move T z y - y)‖ ≤ ‖z‖ * ‖x - y‖ := by
  cases P with
  | tiny | phase => simp [Probe.move, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  | rotate =>
    rw [Probe.move, Probe.move, sub_sub_sub_comm, ← map_sub]
    exact rotate_disp hz _
  | dilate =>
    rw [Probe.move, Probe.move, add_sub_cancel_left, add_sub_cancel_left,
      ← smul_sub, ← map_sub, ← map_sub, norm_smul, norm_inj2, norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (by trop [])) (norm_hor_le _)
      (norm_nonneg _) (norm_nonneg _)
  | twist => exact r.around_sep hz hx hy

lemma move_iso (hz : ‖z‖ < 1) (hx : x ∈ T.space) (hy : y ∈ T.space) :
    ‖P.move T z x - P.move T z y‖ = ‖x - y‖ := by
  apply um_eq_rel hz
  rw [sub_sub_sub_comm]
  exact move_lip r P hz hx hy

lemma move_radius (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    T.radius (P.move T z x) = T.radius x :=
  r.radius_eq hx (move_near r P hz hx)

/-- Probes fixing the axis as set (syntactically excludes tiny probes). -/
def Axial : Probe → Prop
  | .tiny .. => False
  | _ => True

omit [FarApart] in
private lemma around_foot (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    foot (T.around z x) = T.around z (foot x) := by
  have hy := Tube.axis_mem hx
  simp only [foot_apply]
  refine ext_hor ?_ (r.around_tri hz hx hy rfl)
  rw [hor_mk3]
  symm
  apply O2.eq_zero_of_invariant
  intro t
  rw [O2.rotate2, ← O2.hor_act, ← r.around_sym _ hz hy, O2.act_mk3, map_zero]

omit [FarApart] in
lemma move_foot (hp : Axial P) (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    foot (P.move T z x) = P.move T z (foot x) := by
  cases P with
  | tiny => exact False.elim hp
  | rotate | phase | dilate => simp [foot_apply, Probe.move]
  | twist => exact around_foot r hz hx

lemma hor_move (hp : Axial P) (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    ‖hor (P.move T z x)‖ = ‖hor x‖ := by
  have e (y : AsymptoticVector3) : ‖hor y‖ = ‖y - foot y‖ := by
    rw [← ndil, ← eq_sub_iff_add_eq'.mpr (foot_add_dil y)]
  rw [e, e, move_foot r P hp hz hx]
  exact move_iso r P hz hx (Tube.axis_mem hx)

lemma floor_hor_move (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    max ‖hor (P.move T z x)‖ (dn (-201)) = max ‖hor x‖ (dn (-201)) := by
  by_cases hp : Axial P
  · rw [hor_move r P hp hz hx]
  cases P <;> simp [Axial] at hp
  rename_i v hv
  rw [Probe.move, map_add]
  have hv' : ‖hor (z • v.2)‖ ≤ dn (-201) := (norm_hor_le _).trans (by trop [hv, hz])
  trop [hv']

omit [FarApart] in
lemma tame_foot {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [IsUltrametricDist E]
    {f : Pair → E} (hf : T.Tame f) :
    T.Tame (fun p => f (p.1, foot p.2)) := by
  rintro Q ⟨δ, x⟩ ⟨hδ, hx⟩
  have hp : (δ, foot x) ∈ T.dom := ⟨hδ, Tube.axis_mem hx⟩
  by_cases h : Axial Q
  · refine (hf Q _ hp).congr ?_
    intro z hz
    rw [Probe.act, Probe.act, ← move_foot r Q h hz hx]
  cases Q <;> simp [Axial] at h
  rename_i v hv
  have hv' : ‖(v.1, foot v.2)‖ ≤ dn (-300) := by
    rw [Prod.norm_mk, nfoot]
    exact (max_le (norm_fst_le v) ((norm_le_pi_norm _ _).trans (norm_snd_le v))).trans hv
  simpa only [Probe.act, Probe.turn, Probe.move, map_add, map_smul] using hf (.tiny _ hv') _ hp

lemma move_bij (hz : ‖z‖ < 1) : BijOn (P.move T z) T.space T.space := by
  refine ⟨fun _ => move_mem r P hz, fun x hx y hy e => ?_, ?_⟩
  · simpa [e, sub_eq_zero] using (move_iso r P hz hx hy).symm
  intro y hy
  let B := Metric.ball y 1
  let F := fun x => y - (P.move T z x - x)
  have s : B ⊆ T.space := fun x hx => Tube.space_near hy (by rw [← dist_eq_norm]; exact hx)
  have m : MapsTo F B B := by
    intro x hx
    simpa only [B, Metric.mem_ball, F, dist_eq_norm, sub_right_comm, sub_self, zero_sub,
      norm_neg] using move_near r P hz (s hx)
  obtain ⟨x, hx, e, _⟩ := exists_fix_norm (IsUltrametricDist.isClosed_ball ..).isComplete
    (Metric.mem_ball_self zero_lt_one) m hz (fun a ha b hb => by
      unfold F
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact move_lip r P hz (s ha) (s hb))
  refine ⟨x, s hx, ?_⟩
  simpa using (sub_eq_iff_eq_add'.mp e).symm

end

/-! ### Local distance data determines Jacobian norm -/

abbrev M3 := Matrix (Fin 3) (Fin 3) 𝓡

lemma mat_eq {A B : M3} (h : ∀ v, ‖A *ᵥ v‖ = ‖B *ᵥ v‖) : ‖A‖ = ‖B‖ :=
  eq_of_forall_ge_iff fun _ => by simp only [norm_matrix_le_iff_asymptoticUnitVec, h]

/-- Isometric matrix. -/
structure Ortho (M : M3) : Prop where
  mat (v) : ‖M *ᵥ v‖ = ‖v‖

namespace Ortho
variable {M : M3}

lemma unit (h : Ortho M) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  simpa [Matrix.mulVec_sub, e, sub_eq_zero] using (h.mat (x - y)).symm

lemma norm_le (h : Ortho M) : ‖M‖ ≤ 1 :=
  norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => (h.mat _).trans_le (norm_asymptoticUnitVec j).le

lemma inv (h : Ortho M) : Ortho M⁻¹ where
  mat v := by rw [← h.mat, mulVec_inv M h.unit]

lemma mul_right (h : Ortho M) (A : M3) : ‖A * M‖ = ‖A‖ := by
  have aux {C D : M3} (d : Ortho D) : ‖C * D‖ ≤ ‖C‖ :=
    (norm_matMul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) d.norm_le)
  refine le_antisymm (aux h) ?_
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv M h.unit] using aux (C := A * M) h.inv

lemma det_le (h : Ortho M) : ‖M.det‖ ≤ 1 :=
  (norm_det_le M).trans (pow_le_one₀ (norm_nonneg _) h.norm_le)

lemma det (h : Ortho M) : ‖M.det‖ = 1 := by
  refine le_antisymm h.det_le ?_
  simpa only [← norm_mul, ← Matrix.det_mul, Matrix.mul_nonsing_inv M h.unit,
    Matrix.det_one, norm_one] using
    (mul_le_of_le_one_right (norm_nonneg M.det) h.inv.det_le)

end Ortho

variable {x : AsymptoticVector3} {f g : AsymptoticVector3 → AsymptoticVector3}

lemma pair_jac (hf : RegularAt f x) (hg : RegularAt g x)
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ = ‖g y - g x‖) :
    ‖jacobianWithin univ f x‖ = ‖jacobianWithin univ g x‖ :=
  mat_eq fun _ => by rw [jacobianWithin_mulVec, jacobianWithin_mulVec,
    dirDerivWithin_compare_eq hf.diff hg.diff h]

lemma iso_ortho (hf : RegularAt f x) (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ = ‖y - x‖) :
    Ortho (jacobianWithin univ f x) where
  mat v := by
    rw [jacobianWithin_mulVec,
      dirDerivWithin_compare_eq hf.diff RegularAt.id.diff h, dirDerivWithin_id_univ]

end

/-!
## Regularity from the probes

Analyticity in moving coordinates on a disc and its compatibility with
spatial derivatives. Includes the Taylor argument shifting the moving
points a bit more; we'll apply for horizontal recentering.

Quantitative estimates for tame fields: all-order coarse jets, and
efficient derivatives in the tilted frame.
-/

section

/-! ### Derivatives of analytic families along moving points -/

/-- Disc in moving coordinates. -/
def Along {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (S : Set AsymptoticVector3) (A : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
      (f : 𝓡 → AsymptoticVector3 → Y) : Prop :=
  ∀ ⦃x⦄, x ∈ S → Disc (fun z => f z (A z x))

/-- Family of spatial chart maps analytic in the disc variable, regular
in space, with absolutely unit Jacobian determinant. -/
structure Motion (S U : Set AsymptoticVector3)
    (A : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  source : IsOpen S
  target : IsOpen U
  moves {z} : ‖z‖ < 1 → MapsTo (A z) S U
  reg {z} : ‖z‖ < 1 → RegularOn (A z) S
  disc {x} : x ∈ S → Disc (fun z => A z x)
  unit {z x} : ‖z‖ < 1 → x ∈ S → ‖(jacobianWithin univ (A z) x).det‖ = 1

namespace Motion
variable {S U : Set AsymptoticVector3}
  {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (m : Motion S U A)
include m

lemma jac_disc {x} (hx : x ∈ S) : Disc (fun z => jacobianWithin univ (A z) x) := by
  have h := m.source.mem_nhds hx
  exact Disc.cjac (Eventually.mono h fun _ hy => m.disc hy)
    (fun _ hz => (m.reg hz).regAt h)

lemma jac_inv_disc {x} (hx : x ∈ S) : Disc (fun z => (jacobianWithin univ (A z) x)⁻¹) :=
  (m.jac_disc hx).matInv_of_norm_le fun _ hz => by rw [m.unit hz hx, m.unit (by simp) hx]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : 𝓡 → AsymptoticVector3 → Y} {x : AsymptoticVector3} {v : 𝓡 → AsymptoticVector3}

/-- Pass from a family analytic on the moving points to its spatial
derivatives. Pull back and differentiate in space, compensating for
the motion using its analytic inverse Jacobian. -/
lemma dirDerivWithin_disc (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) U) (d : Along S A f)
    (hx : x ∈ S) (dv : Disc v) :
    Disc (fun z => dirDerivWithin univ (v z) (f z) (A z x)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  have a z hz := (m.reg hz).regAt (m.source.mem_nhds hx) (f := A z)
  have b z hz := (hf z hz).regAt (m.target.mem_nhds (m.moves hz hx))
  have df : Disc (fun z => fderiv 𝓡 (fun y => f z (A z y)) x) :=
    Disc.fderiv (Eventually.mono (m.source.mem_nhds hx) fun _ hy => d hy)
      fun z hz => ((b z hz).comp (a z hz)).diff
  refine (df.clm_apply ((m.jac_inv_disc hx).mulVec dv)).congr ?_
  intro z hz
  have hdet : IsUnit (jacobianWithin univ (A z) x).det :=
    isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [m.unit hz hx]; exact zero_lt_one))
  rw [← dirDerivWithin_univ, (b z hz).cdr.dirDerivWithin_comp (a z hz).cdr (mapsTo_univ ..),
      ← jacobianWithin_mulVec, mulVec_inv _ hdet]

/-- Horizontal (or other) perturbation of the path `z ↦ A z x`.
For each `z` we need regularity in a direction `w` at a slightly
larger scale than the displacement, to get Taylor convergence. -/
lemma taylor_disc (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) U) (d : Along S A f)
    (hx : x ∈ S) {p : 𝓡 → AsymptoticVector3} (dp : Disc p)
    (t : 𝓡) (ht : 0 < ‖t‖ ∧ ‖t‖ < 1) (B : ℝ)
    (b : ∀ z, ‖z‖ < 1 → ∀ w, w = t⁻¹ • (p z - A z x) → ∀ s : 𝓡, ‖s‖ < 1 →
      A z x + s • w ∈ U ∧
      ∀ n, ‖cds univ (List.replicate n w) (f z) (A z x + s • w)‖ ≤ B) :
    Disc (fun z => f z (p z)) := by
  let v := fun z => t⁻¹ • (p z - A z x)
  have dv : Disc v := (Disc.const _).smul (dp.sub (m.disc hx))
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have h (n) : Along S A (fun z => cds univ (List.replicate n (v z)) (f z)) := by
    induction n with
    | zero => exact d
    | succ n ih =>
      simp only [List.replicate_succ, cds]
      exact fun _ hy => m.dirDerivWithin_disc (fun z hz => (hf z hz).cds_univ m.target _) ih hy dv
  refine Disc.of_tendsto (l := atTop) (fun n => Disc.sum (Finset.range n)
    (fun k _ => (Disc.const (t ^ k / k.factorial)).smul (h k hx))) ?_
  intro z hz
  have seg s hs := b z hz (v z) rfl s ((dc_norm_step hs).trans_lt ht.2)
  have e : p z = A z x + t • v z := by
    unfold v
    rw [smul_inv_smul₀ (norm_pos_iff.mp ht.1), add_sub_cancel]
  rw [e]
  exact (hf z hz).tendsto_taylor_open m.target ht.2
    (fun s hs => (seg s hs).1) (fun s hs => (seg s hs).2)

lemma jac_along {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) U)
    (d : Along S A f) :
    Along S A (fun z => jacobianWithin univ (f z)) := by
  intro _ hx
  exact Disc.of_entry fun i j => (m.dirDerivWithin_disc hf d hx
    (.const (asymptoticUnitVec j))).apply i

end Motion

/-! ### Compatibility with the probes -/

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {T : Tube} {δ : 𝓡} {x : AsymptoticVector3} {f : Pair → Y}

lemma reg_slice (hf : RegularOn f T.dom) (hδ : δ ∈ phases) :
    RegularOn (fun x => f (δ, x)) T.space :=
  hf.comp ((RegularOn.const δ).prod RegularOn.id) fun _ hx => ⟨hδ, hx⟩

variable [ModelVectorSpace Y Y₀] [Params] [FarApart]

lemma probe_motion (r : T.Ready) (P : Probe) : Motion T.space T.space (P.move T) where
  source := T.isOpen_space
  target := T.isOpen_space
  moves hz := fun _ => move_mem r P hz
  reg := move_reg r P
  disc := move_disc r P
  unit hz hx := (iso_ortho ((move_reg r P hz).regAt (T.isOpen_space.mem_nhds hx))
    (Eventually.mono (T.isOpen_space.mem_nhds hx) fun _ hy => move_iso r P hz hy hx)).det

lemma tame_dirDerivWithin (r : T.Ready) (hf : RegularOn f T.dom)
    (d : T.Tame f) (v : AsymptoticVector3) :
    T.Tame (fun p => dirDerivWithin univ v (fun y => f (p.1, y)) p.2) := by
  rintro P ⟨δ, x⟩ ⟨hδ, hx⟩
  exact (probe_motion r P).dirDerivWithin_disc (f := fun z y => f (P.turn z δ, y))
    (fun _ hz => reg_slice hf (turn_mem P hz hδ))
    (fun y hy => d P (δ, y) ⟨hδ, hy⟩) hx (.const v)

/-! ### Tiny probes -/

open Metric

lemma region : DiscRegion 𝓡 T.dom (closedBall 0 (dn (-300))) where
  nhds := closedBall_mem_nhds _ (Real.exp_pos _)
  add_smul _ _ hp hv _ hz := Tube.dom_near hp (by
    rw [mem_closedBall, dist_zero_right] at hv
    rw [add_sub_cancel_left, norm_smul]
    trop [hv, hz])

omit [FarApart] in
lemma tame_line (d : T.Tame f) {p v} (hp : p ∈ T.dom) (hv : ‖v‖ ≤ dn (-300)) :
    Disc (fun z => f (p + z • v)) :=
  d (.tiny v hv) p hp

lemma tame_map (d : T.Tame f) {B : ℝ} (b : ∀ p ∈ T.dom, ‖f p‖ ≤ B) :
    DiscMap 𝓡 T.dom (closedBall 0 (dn (-300))) f B := by
  intro p hp v hv
  exact (tame_line d hp (mem_closedBall_zero_iff.mp hv)).bdisc
    fun _ hz => b _ (region.add_smul hp hv hz)

lemma tame_reg (d : T.Tame f) (n : NearlyInternalOn f T.dom)
    {B : ℝ} (b : ∀ p ∈ T.dom, ‖f p‖ ≤ B) :
    RegularOn f T.dom :=
  (tame_map d b).regOn region n

/-! ### Sharp directional estimates -/

/-- The inexpensive derivatives. -/
structure Sharp (T : Tube) (x : AsymptoticVector3) (D : AsymptoticVector3 → Y) (B : ℝ) : Prop where
  spin : ‖D (O2.spin x)‖ ≤ B
  dil : ‖D (dil x)‖ ≤ dn 1.001 * B
  tilt : ‖D (T.tilt x)‖ ≤ T.depth x * dn 1e-8 * B

lemma move_hasDeriv (r : T.Ready) (P : Probe) (hx : x ∈ T.space) :
    HasDerivAt (fun z => P.move T z x) (deriv (fun z => P.move T z x) 0) 0 :=
  (((move_disc r P hx).bdisc fun _ hz => Tube.norm_le_one (move_mem r P hz hx)).differentiableAt
    (by simp)).hasDerivAt

private lemma act_spin (r : T.Ready) (hx : x ∈ T.space) :
    HasDerivAt (fun z => Probe.rotate.act T z (δ, x))
      ((2*cpi) • ((0, O2.spin x) : Pair)) 0 := by
  have h := move_hasDeriv r .rotate hx
  simp only [Probe.move, O2.deriv_rotate] at h
  simp only [O2.rotate, O2.proper_zero, O2.one_act] at h
  rw [Prod.smul_mk, smul_zero]
  exact (hasDerivAt_const _ δ).prodMk h

omit [Params] [FarApart] in
private lemma slope (a : 𝓡) : HasDerivAt (fun z => z * a) a 0 := by
  simpa using (hasDerivAt_id' (𝕜 := 𝓡) 0).mul_const a

omit [FarApart] in
private lemma act_dil :
    HasDerivAt (fun z => Probe.dilate.act T z (δ, x))
      (dscale (-1.001) • ((0, dil x) : Pair)) 0 := by
  rw [Prod.smul_mk, smul_zero]
  exact (hasDerivAt_const _ δ).prodMk (((slope _).smul_const (dil x)).const_add x)

omit [FarApart] in
private lemma act_phase :
    HasDerivAt (fun z => Probe.phase.act T z (δ, x))
      (dscale (-1e-8) • ((1, 0) : Pair)) 0 := by
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ((slope _).const_add δ).prodMk (hasDerivAt_const _ x)

private lemma act_twist (r : T.Ready) (hx : x ∈ T.space) :
    HasDerivAt (fun z => Probe.twist.act T z (δ, x)) (-1, T.ray x) 0 :=
  ((hasDerivAt_id' _).const_sub δ).prodMk (move_hasDeriv r .twist hx)

section
variable {B : ℝ} (r : T.Ready)
include r

omit [ModelVectorSpace Y Y₀] [Model Y Y₀] in
/-- Resolving frame vectors into tangents at zero to the four probes
we can use at sharp horizontal radius (cf. `Axial`). In particular,
the phase component of the twist can be removed using the phase probe. -/
private lemma sharp_linear [IsUltrametricDist Y] (D : Pair →L[𝓡] Y) (δ : 𝓡)
    (hx : x ∈ T.space)
    (cheap : ∀ (P : Probe), Axial P → ∀ v : Pair,
      HasDerivAt (fun z => P.act T z (δ, x)) v 0 → ‖D v‖ ≤ B) :
    Sharp T x (fun v => D (0, v)) B where
  spin := by
    have h := cheap .rotate trivial _ (act_spin r hx)
    rwa [map_smul, norm_smul, norm_mul, norm_cpi, norm_ofNat_col, mul_one, one_mul] at h
  dil := by
    have h := cheap .dilate trivial _ act_dil
    rw [ContinuousLinearMap.map_smul, norm_smul] at h
    trop [h]
  tilt := by
    have a := cheap .phase trivial _ act_phase
    have b := cheap .twist trivial _ (act_twist r hx)
    have e : ((0, T.tilt x) : Pair) =
        (T.ray x 2)⁻¹ • ((1, 0) + (-1, T.ray x) : Pair) := by
      simp [Tube.tilt]
    rw [ContinuousLinearMap.map_smul, norm_smul] at a
    rw [e, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add, norm_smul]
    trop [a, b, r.ray_fast hx, r.charge_lb hx.1]

end

/-- Same scale invariants as at `x` (and same sharp horizontal radius). -/
structure Peer (T : Tube) (x y : AsymptoticVector3) : Prop where
  mem : y ∈ T.space
  radius : T.radius y = T.radius x
  depth : T.depth y = T.depth x
  hor : ‖hor y‖ = ‖hor x‖

lemma move_peer (r : T.Ready) (P) (h : Axial P) {z : 𝓡} (hz : ‖z‖ < 1)
    (hx : x ∈ T.space) : Peer T x (P.move T z x) where
  mem := move_mem r P hz hx
  radius := move_radius r P hz hx
  depth := r.depth_eq P hx hz
  hor := hor_move r P h hz hx

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [IsUltrametricDist Z] [CompleteSpace Z] {B : ℝ}

omit [ModelVectorSpace Y Y₀] in
/-- Spatial Cauchy estimates in the frame, for a fixed projection
of a tame field. Bound is needed only on peers. -/
lemma sharp_map (r : T.Ready) (hf : RegularOn f T.dom) (d : T.Tame f)
    (hδ : δ ∈ phases) (hx : x ∈ T.space) (L : Y →L[𝓡] Z)
    (b : ∀ δ' ∈ phases, ∀ y, Peer T x y → ‖L (f (δ', y))‖ ≤ B) :
    Sharp T x (fun v => L (dirDerivWithin univ v (fun y => f (δ, y)) x)) B := by
  have hp : (δ, x) ∈ T.dom := ⟨hδ, hx⟩
  have a := hf.regAt (T.isOpen_dom.mem_nhds hp)
  simp only [a.dirDerivWithin_right, dirDerivWithin_univ]
  apply sharp_linear r (L.comp _) δ hx
  intro P h v hv
  let g := fun z => L (f (P.act T z (δ, x)))
  have dg : BDisc g B := ((Disc.const L).clm_apply (d P _ hp)).bdisc
    fun _ hz => b _ (turn_mem P hz hδ) _ (move_peer r P h hz hx)
  have da : HasFDerivAt (L ∘ f) (L.comp (fderiv 𝓡 f (δ, x))) (P.act T 0 (δ, x)) := by
    rw [act_zero r P hp]
    exact L.hasFDerivAt.comp _ a.diff.hasFDerivAt
  have e := (da.comp_hasDerivAt (f := fun z => P.act T z (δ, x)) _ hv).deriv
  rw [← e]
  exact dg.norm_deriv_le (by simp)

lemma sharp (r : T.Ready) (hf : RegularOn f T.dom) (d : T.Tame f)
    (hδ : δ ∈ phases) (hx : x ∈ T.space)
    (b : ∀ δ' ∈ phases, ∀ y, Peer T x y → ‖f (δ', y)‖ ≤ B) :
    Sharp T x (fun v => dirDerivWithin univ v (fun y => f (δ, y)) x) B := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  exact sharp_map r hf d hδ hx (.id ..) b

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
