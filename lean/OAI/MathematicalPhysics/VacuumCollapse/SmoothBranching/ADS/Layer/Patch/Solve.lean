module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stereographic caps in annular patches

Coordinates in ADh4.1 and ADi2 for applying the Sweep WP result
(slow angular derivatives). We use a cap, local coordinates
`(T,-L,angular stereographic)` uniformly smooth as functions on
the tag space. The angular sphere in Cartesian PEC has radius of
order `α⁻¹`. We check that the change to Cartesian PEC is a spatial
change as in `Pull.Covariance`, uniformly regular *using the slow
partials on the cap*. Then we lift a trial supported in one cap to
the local problem, apply WP, and descend the solution there. Jet
bounds/errors in tags are equivalent to those in cap coordinates.

* `Cap.Single.solve` is this special case of `API.solve` (also
  taking the tolerance to be O(σ)).
* For flexibility this takes two pointwise lemmas from PEC
  calculus as inputs (`Calculus`), discharged later.
* `solve`: finish `API.solve` by gluing, given drainage (`Drains`,
  discharged later).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open CEFE _root_.Set _root_.Filter Ultra Sweep
open scoped _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Cap

variable {p z : V 4} {A : Rig} {b wall : Bool} {a : ℝ} {k : ℕ∞ω}

def plane (wall : Bool) : Drum := if wall then .half else .space

/-- Local coordinates z from a tag p. -/
def enc (A : Rig) (b : Bool) (p : V 4) : V 4 :=
  tx (A.T p) (tx (-A.L p) (sph.proj b (angle p)))

def tail : V 4 →L[ℝ] V 2 := (spCLM 2).comp (spCLM 3)
def θ (b : Bool) (z : V 4) : V 3 := sph.param b (tail z)

def u (A : Rig) (z : V 4) : ℝ := A.b + A.C * (z 0 + z 1)
def d (A : Rig) (z : V 4) : ℝ := A.t * (z 0 + z 1) - A.C⁻¹ * z 0

/-- Inverse. -/
def dec (A : Rig) (b : Bool) (z : V 4) : V 4 :=
  label (u A z) (d A z) (θ b z)

structure Source (A : Rig) (b : Bool) (p : V 4) : Prop where
  ne : A.C ≠ 0
  pos : 0 < radius p
  cap : sph.denom b (angle p) ≠ 0

lemma rad_θ (b : Bool) (z : V 4) : rad (θ b z) = 1 :=
  rad_eq_one.mpr (sph.param_unit ..)

lemma split (v : V 4) : tx (v 0) (tx (v 1) (tail v)) = v :=
  calc
    _ = tx (v 0) (sp v) := congrArg _ (tx_sp _)
    _ = v := tx_sp _

lemma enc₀ (A : Rig) (b : Bool) (p : V 4) :
    enc A b p 0 = A.T p := tx_zero ..

lemma enc₁ (A : Rig) (b : Bool) (p : V 4) :
    enc A b p 1 = -A.L p := by
  change sp (enc A b p) 0 = _
  rw [enc, sp_tx, tx_zero]

lemma tail_enc (A : Rig) (b : Bool) (p : V 4) :
    tail (enc A b p) = sph.proj b (angle p) := by
  change sp (sp (enc A b p)) = _
  rw [enc, sp_tx, sp_tx]

lemma enc_mem :
    enc A b p ∈ (plane wall).tube ↔ p ∈ tube wall A := by
  cases wall with
  | false => exact ⟨fun _ h => (by cases h), fun _ => mem_univ _⟩
  | true =>
    change 0 ≤ enc A b p 1 ↔ (true = true → _)
    rw [enc₁]; simp

lemma cd_u (A : Rig) : ContDiff ℝ k (u A) :=
  contDiff_const.add (contDiff_const.mul (cd_zero.add (contDiff_apply ..)))

lemma cd_d (A : Rig) : ContDiff ℝ k (d A) :=
  (contDiff_const.mul (cd_zero.add (contDiff_apply ..))).sub (contDiff_const.mul cd_zero)

lemma cd_θ (b : Bool) : ContDiff ℝ k (θ b) :=
  (sph.contDiff_param ..).comp tail.contDiff

lemma cd_dec (A : Rig) (b : Bool) : ContDiff ℝ k (dec A b) :=
  (cd_u A).tx ((contDiff_const.add (cd_d A)).smul (cd_θ b))

lemma enc_dec (hne : A.C ≠ 0) (hd : 0 < 1 + d A z) :
    enc A b (dec A b z) = z := by
  have hT : A.T (dec A b z) = z 0 := by
    rw [Rig.T, dec, label_zero, depth_label hd (rad_θ ..), u, d,
      add_sub_cancel_left, mul_sub, mul_inv_cancel_left₀ hne, mul_left_comm A.t, sub_sub_cancel]
  have hL : - A.L (dec A b z) = z 1 := by
    rw [Rig.L, hT, dec, label_zero, u, add_sub_cancel_left, inv_mul_cancel_left₀ hne,
      neg_sub, add_sub_cancel_left]
  rw [enc, hT, hL, dec, angle_label hd (rad_θ ..), θ, sph.proj_param, split]

namespace Source
variable (h : Source A b p)
include h

lemma eventually : ∀ᶠ p in 𝓝 p, Source A b p := by
  have c := (sph.contDiff_denom b 0).comp_contDiffAt p (cd_angle h.pos)
  filter_upwards [near_radius h.pos, c.continuousAt.eventually_ne h.cap] with p hp hn
  exact ⟨h.ne, hp, hn⟩

lemma cd_enc : ContDiffAt ℝ k (enc A b) p :=
  (A.cd_T h.pos).tx ((A.cd_L h.pos).neg.tx
    ((sph.contDiffAt_proj b k h.cap).comp p (cd_angle h.pos)))

lemma θ_enc : θ b (enc A b p) = angle p := by
  rw [θ, tail_enc, sph.param_proj b (rad_eq_one.mp (rad_angle h.pos)) h.cap]

lemma d_enc : d A (enc A b p) = depth p := by
  rw [d, enc₀, enc₁, Rig.L, ← sub_eq_add_neg, sub_sub_cancel, Rig.T,
    mul_sub _ _ (A.C * depth p), inv_mul_cancel_left₀ h.ne, mul_left_comm A.t, sub_sub_cancel]

lemma dec_enc : dec A b (enc A b p) = p := by
  rw [dec, h.d_enc, h.θ_enc, u, enc₀, enc₁, Rig.L, ← sub_eq_add_neg, sub_sub_cancel,
    mul_inv_cancel_left₀ h.ne, add_sub_cancel, label_depth]

lemma enc_dec_near : ∀ᶠ z in 𝓝 (enc A b p), enc A b (dec A b z) = z := by
  have hd : 0 < 1 + d A (enc A b p) := by rw [h.d_enc, one_add_depth]; exact h.pos
  have c : ContinuousAt (fun z => 1 + d A z) (enc A b p) :=
    continuousAt_const.add (cd_d (k := 0) A).continuous.continuousAt
  exact (c.eventually (lt_mem_nhds hd)).mono (fun _ hd => enc_dec h.ne hd)

lemma tendsto_dec : Tendsto (dec A b) (𝓝 (enc A b p)) (𝓝 p) := by
  convert (cd_dec (k := 0) A b).continuous.continuousAt (x := enc A b p) |>.tendsto using 1
  rw [h.dec_enc]

lemma of_near {P : V 4 → Prop} (hp : ∀ᶠ p in 𝓝 p, P (enc A b p)) :
    ∀ᶠ z in 𝓝 (enc A b p), P z := by
  filter_upwards [h.enc_dec_near, h.tendsto_dec.eventually hp] with z he hz using he ▸ hz

end Source

/-! ## To Cartesian PEC coordinates -/

def r (a : ℝ) (z : V 4) : ℝ := a⁻¹ - z 1

def x (b : Bool) (a : ℝ) (z : V 4) : V 4 := tx (z 0) (r a z • θ b z)

lemma cd_r (a : ℝ) : ContDiff ℝ k (r a) :=
  contDiff_const.sub (contDiff_apply ..)

lemma cd_x (b : Bool) (a : ℝ) : ContDiff ℝ k (x b a) :=
  cd_zero.tx ((cd_r a).smul (cd_θ b))

lemma r_enc (A : Rig) (b : Bool) (a : ℝ) (p : V 4) :
    r a (enc A b p) = A.R a p := by rw [r, enc₁, sub_neg_eq_add, Rig.R]

lemma Source.x_enc (h : Source A b p) (a : ℝ) :
    x b a (enc A b p) = A.cast a p := by
  rw [x, enc₀, r_enc, h.θ_enc, Rig.cast]

lemma radius_x (b : Bool) (hz : 0 < r a z) :
    radius (x b a z) = r a z := by
  rw [x, radius_tx, rad_smul, abs_of_pos hz, rad_θ, mul_one]

lemma angle_x (b : Bool) (hz : 0 < r a z) :
    angle (x b a z) = θ b z := by
  rw [x, angle_tx, dir_smul hz, dir_eq (rad_θ ..)]

/-! ## Angular derivatives -/

def D (b : Bool) (z : V 4) : V 2 →L[ℝ] V 3 :=
  fderiv ℝ (sph.param b) (tail z)

lemma fderiv_θ (b : Bool) (z v : V 4) :
    fderiv ℝ (θ b) z v = D b z (tail v) := by
  have hp := (sph.contDiff_param b 1).contDiffAt (x := tail z) |>.differentiableAt one_ne_zero
  change fderiv ℝ (sph.param b ∘ tail) z v = _
  rw [fderiv_comp _ hp tail.differentiableAt, tail.fderiv]
  rfl

lemma D_inj (b : Bool) (z : V 4) : Function.Injective (D b z) := by
  have hp := (sph.contDiff_param b 1).contDiffAt (x := tail z) |>.differentiableAt one_ne_zero
  have h : sph.denom b (θ b z) ≠ 0 := by
    rw [θ, sph.denom_param]; exact (sph.factor_pos _).ne'
  unfold θ at h
  have e := fderiv_comp _ ((sph.contDiffAt_proj b 1 h).differentiableAt one_ne_zero) hp
  rw [show sph.proj b ∘ sph.param b = id from funext (sph.proj_param b), fderiv_id] at e
  exact Function.LeftInverse.injective (fun v => DFunLike.congr_fun e.symm v)

lemma dot_D (b : Bool) (z : V 4) (w : V 2) : θ b z ⬝ᵥ D b z w = 0 := by
  have e (y : V 2) : rad (sph.param b y) = 1 := rad_eq_one.mpr (sph.param_unit ..)
  have ne := rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (e (tail z)).symm)
  have hp := (sph.contDiff_param b 1).contDiffAt (x := tail z) |>.differentiableAt one_ne_zero
  have he := fderiv_comp _ (differentiableAt_rad ne) hp
  rw [show rad ∘ sph.param b = fun _ => 1 from funext e, fderiv_fun_const] at he
  have hw := DFunLike.congr_fun he.symm w
  rw [ContinuousLinearMap.comp_apply, fderiv_rad ne, dir_eq (e _)] at hw
  exact hw

lemma fderiv_r (a : ℝ) (z v : V 4) : fderiv ℝ (r a) z v = -v 1 := by
  change fderiv ℝ (fun z => a⁻¹ - ContinuousLinearMap.proj (R := ℝ) 1 z) z v = _
  rw [fderiv_const_sub, ContinuousLinearMap.fderiv]
  rfl

lemma fderiv_x (b : Bool) (a : ℝ) (z v : V 4) :
    fderiv ℝ (x b a) z v =
      tx (v 0) (r a z • D b z (tail v) - v 1 • θ b z) := by
  have hr := (cd_r a).contDiffAt (x := z) |>.differentiableAt one_ne_zero
  have hθ := (cd_θ b).contDiffAt (x := z) |>.differentiableAt one_ne_zero
  unfold x
  rw [fderiv_tx (cd_zero.contDiffAt.differentiableAt one_ne_zero) (hr.fun_smul hθ),
    fderiv_zero_slot, fderiv_fun_smul hr hθ, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_θ, fderiv_r, neg_smul, sub_eq_add_neg]

/-! ## Jacobian -/

def action (b : Bool) (a : ℝ) (z : V 4) : V 4 →ₗ[ℝ] V 4 where
  toFun v := tx (v 0) ((1 - a * z 1) • D b z (tail v) - v 1 • θ b z)
  map_add' v w := by
    rw [← tx_add, Pi.add_apply, Pi.add_apply, map_add, map_add, add_smul, smul_add,
      add_sub_add_comm]
  map_smul' c v := by
    rw [RingHom.id_apply, ← tx_smul, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul,
      smul_sub, smul_comm c, smul_smul c, smul_eq_mul, smul_eq_mul]

/-- Extended Jacobian between slow-partial coordinates. -/
def J (b : Bool) (a : ℝ) (z : V 4) : Mat 4 4 := LinearMap.toMatrix' (action b a z)

lemma J_apply (b : Bool) (a : ℝ) (z : V 4) (i j : Fin 4) :
    J b a z i j = action b a z (Pi.single j 1) i := by
  rw [J, LinearMap.toMatrix'_apply]

lemma cd_D (b : Bool) : ContDiff ℝ k (D b) :=
  ((sph.contDiff_param ..).fderiv_right le_rfl).comp tail.contDiff

lemma cd_action (b : Bool) (v : V 4) :
    ContDiff ℝ k (fun y : ℝ × V 4 => action b y.1 y.2 v) :=
  contDiff_const.tx
    (((contDiff_const.sub (contDiff_fst.mul ((contDiff_apply ..).comp contDiff_snd))).smul
      (((cd_D b).comp contDiff_snd).clm_apply contDiff_const)).sub
        (contDiff_const.fun_smul ((cd_θ b).comp contDiff_snd)))

lemma cd_J (b : Bool) :
    ContDiff ℝ k (fun y : ℝ × V 4 => J b y.1 y.2) := by
  refine contDiff_matrix.mpr fun i j => ?_
  simp only [J_apply]
  exact contDiff_pi.mp (cd_action ..) i

lemma J_vec (b : Bool) (a : ℝ) (z v : V 4) :
    J b a z *ᵥ v = tx (v 0) ((1 - a * z 1) • D b z (tail v) - v 1 • θ b z) := by
  rw [J, LinearMap.toMatrix'_mulVec]
  rfl

lemma radial (b : Bool) (a : ℝ) (z v : V 4) :
    (-θ b z) ⬝ᵥ sp (J b a z *ᵥ v) = v 1 := by
  rw [J_vec, sp_tx, neg_dotProduct, dotProduct_sub, dotProduct_smul, dot_D, smul_zero,
    dotProduct_smul, rad_eq_one.mp (rad_θ ..), smul_eq_mul, mul_one, zero_sub, neg_neg]

lemma det (b : Bool) (hz : 1 - a * z 1 ≠ 0) : (J b a z).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h1 : v 1 = 0 := by rw [← radial b a z v, eq]; exact dotProduct_zero _
  rw [J_vec, h1, zero_smul, sub_zero] at eq
  have h0 := congrFun eq 0
  have ht := congrArg sp eq
  rw [tx_zero, Pi.zero_apply] at h0
  rw [sp_tx] at ht
  have hd := (smul_eq_zero.mp ht).resolve_left hz
  have ht' : tail v = 0 := D_inj b z (hd.trans (map_zero _).symm)
  apply hv
  rw [← split v, h0, h1, ht']
  exact split 0

lemma J_axis (b : Bool) (a : ℝ) (z v : V 4) (h : tail v = 0) :
    J b a z *ᵥ v = tx (v 0) (v 1 • -θ b z) := by
  rw [J_vec, h, map_zero, smul_zero, zero_sub, smul_neg]

lemma spatial (b : Bool) (a : ℝ) (z : V 4) : Pull.Spatial (J b a z) where
  row i := by
    rw [J_apply]
    change (Pi.single i 1 : V 4) 0 = _
    simp only [Pi.single_apply, eq_comm (a := (0 : Fin 4))]
  col i := by
    let v : V 4 := Pi.single 0 1
    have h : tail v = 0 := by funext j; fin_cases j <;> rfl
    have he : J b a z *ᵥ v = v := by
      rw [J_axis b a z v h, show v 1 = 0 from rfl, zero_smul]
      funext j; fin_cases j <;> rfl
    rw [J_apply, ← Pi.single_apply]
    rw [J, LinearMap.toMatrix'_mulVec] at he
    exact congrFun he i

def chart (b : Bool) (a : ℝ) : Pull.Change where
  x := x b a
  β := a
  j := J b a

open Sweep.Pull.Change in
lemma stretch_tail (a : ℝ) (v : V 4) :
    tail (stretch a v) = a • tail v := by funext i; fin_cases i <;> rfl

open Sweep.Pull.Change in
lemma stretch_x (b : Bool) (ha : 0 < a) (z v : V 4) :
    fderiv ℝ (x b a) z (stretch a v) = J b a z *ᵥ v := by
  have hr : r a z * a = 1 - a * z 1 := by
    rw [r, sub_mul, inv_mul_cancel₀ ha.ne', mul_comm (z 1)]
  rw [fderiv_x, J_vec, stretch_tail, map_smul, smul_smul, hr,
    stretch_apply, stretch_apply, show slow a 0 = 1 from rfl, show slow a 1 = 1 from rfl,
    one_mul, one_mul]

open Sweep.Pull.Change in
lemma slow_x (b : Bool) (ha : 0 < a) (z : V 4) (i : Fin 4) :
    slowParts a (x b a) z i = action b a z (Pi.single i 1) := by
  have e : stretch a (Pi.single i 1) = slow a i • (Pi.single i 1 : V 4) := by
    funext j; by_cases h : j = i <;> simp [stretch_apply, h]
  change slow a i • fderiv ℝ (x b a) z (Pi.single i 1) = _
  rw [← map_smul, ← e, stretch_x b ha, J, LinearMap.toMatrix'_mulVec]

lemma good (b : Bool) (ha : 0 < a) (hz : 0 < r a z) :
    (chart b a).Good 1 z where
  α_ne := one_ne_zero
  β_ne := ha.ne'
  cd_x := (cd_x ..).contDiffAt
  cd_j := ((cd_J b).comp ((contDiff_const (c := a)).prodMk contDiff_id)).contDiffAt
  spatial := spatial b a z
  det := det b (by
    have h := mul_pos ha hz
    rw [r, mul_sub, mul_inv_cancel₀ ha.ne'] at h
    exact h.ne')
  jac i j := by
    rw [show slow 1 j = 1 by fin_cases j <;> rfl, mul_one]
    change slowParts a (x b a) z i j = J b a z j i
    rw [slow_x b ha, J_apply]

lemma near_r (hz : 0 < r a z) : ∀ᶠ z in 𝓝 z, 0 < r a z :=
  (cd_r (k := 0) a).continuous.continuousAt.eventually (lt_mem_nhds hz)

lemma regular (b : Bool) (ha : 0 < a) (hz : 0 < r a z) :
    (chart b a).Regular 1 z :=
  (near_r hz).mono fun _ => good b ha

/-! ## Wall -/

lemma plane_allows (wall : Bool) (ha : 0 < a) : (plane wall).Allows a :=
  ⟨ha, Or.inr (by cases wall; exact Or.inl rfl; exact Or.inr rfl)⟩

lemma x_wall (wall b : Bool) (ha : 0 < a) (hz : 0 < r a z) :
    x b a z ∈ (drum wall a).wall ↔ z ∈ (plane wall).wall := by
  cases wall with
  | false => exact Iff.rfl
  | true =>
    rw [drum_true ha]
    change radius (x b a z) = a⁻¹ ↔ z 1 = 0
    rw [radius_x b hz, r]; simp

lemma x_tube (wall b : Bool) (ha : 0 < a) (hz : 0 < r a z) :
    x b a z ∈ (drum wall a).tube ↔ z ∈ (plane wall).tube := by
  cases wall with
  | false => exact Iff.rfl
  | true =>
    rw [drum_true ha]
    change radius (x b a z) ≤ a⁻¹ ↔ 0 ≤ z 1
    rw [radius_x b hz, r]; simp

lemma plane_conormal (h : z ∈ (plane wall).wall) :
    (plane wall).conormal z = Pi.single 1 1 := by
  cases wall with
  | false => cases h
  | true =>
    change Drum.half.conormal _ = _
    rw [Drum.conormal_eq, Drum.normal_half]
    funext i; fin_cases i <;> rfl

lemma x_conormal (b : Bool) (ha : 0 < a) (hz : 0 < r a z) (h : z ∈ (plane wall).wall) :
    (drum wall a).conormal (x b a z) = tx 0 (-θ b z) := by
  cases wall with
  | false => cases h
  | true =>
    have hx := (x_wall true b ha hz).mpr h
    rw [drum_true ha] at hx ⊢
    rw [Drum.conormal_eq, Drum.normal_ball hx, ← angle_x b hz]
    rfl

lemma align (b : Bool) (ha : 0 < a) (hz : 0 < r a z) (h : z ∈ (plane wall).wall) :
    Pull.Align (drum wall a) (plane wall) (x b a z) z (J b a z) := by
  have col : J b a z *ᵥ Pi.single 1 1 = tx 0 (-θ b z) := by
    have t : tail (Pi.single 1 1) = 0 := by funext i; fin_cases i <;> rfl
    rw [J_axis b a z _ t, Pi.single_eq_same, one_smul]; rfl
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : V 4) = v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Drum.tang_mulVec, Drum.tang_mulVec,
    x_conormal b ha hz h, plane_conormal h,
    Matrix.mulVec_sub, Matrix.mulVec_smul, col,
    Rig.tx_dot, zero_mul, zero_add, radial, single_dotProduct, one_mul]

lemma boundary (wall b : Bool) (ha : 0 < a) (hz : 0 < r a z) :
    (chart b a).Boundary (drum wall a) (plane wall) z where
  allows := plane_allows wall ha
  wall := (x_wall wall b ha hz).symm
  align := align b ha hz

lemma x_retract (wall b : Bool) (ha : 0 < a) (hz : 0 < r a z) :
    x b a ((plane wall).retract z) = (drum wall a).retract (x b a z) := by
  cases wall with
  | false =>
    change x b a (tx (z 0) (sp z)) = tx (x b a z 0) (sp (x b a z))
    rw [tx_sp, tx_sp]
  | true =>
    have h1 : (plane true).retract z 1 = 0 := rfl
    have ht : θ b ((plane true).retract z) = θ b z := by
      apply congrArg (sph.param b)
      funext i; fin_cases i <;> rfl
    rw [x, Drum.retract_zero, r, h1, sub_zero, ht, drum_true ha,
      Drum.retract, Drum.project_ball, ← angle_x b hz]
    rfl

lemma tendsto_tube (wall b : Bool) (ha : 0 < a) (hz : 0 < r a z) :
    Tendsto (x b a) (𝓝[(plane wall).tube] z) (𝓝[(drum wall a).tube] (x b a z)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(cd_x (k := 0) b a).continuous.continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (near_r hz), self_mem_nhdsWithin]
    with y hy hm using (x_tube wall b ha hy).mpr hm

/-! ## The triangle of coordinate maps -/

structure Link (A : Rig) (b : Bool) (a : ℝ) (p z : V 4) : Prop where
  source : Source A b p
  rig : A.Source a p
  pos : 0 < a
  left : enc A b p = z

namespace Link
variable (h : Link A b a p z)
include h

lemma right : dec A b z = p := by rw [← h.left]; exact h.source.dec_enc

lemma cart : (chart b a).x z = A.cast a p := by rw [← h.left]; exact h.source.x_enc a

lemma time : A.T p = z 0 := by rw [← h.left, enc₀]

lemma depth : 0 < r a z := by rw [← h.left, r_enc]; exact h.rig.R

lemma near : ∀ᶠ p in 𝓝 p, Link A b a p (enc A b p) := by
  filter_upwards [h.source.eventually, h.rig.eventually] with y hy hr using ⟨hy, hr, h.pos, rfl⟩

lemma near_cap : ∀ᶠ z in 𝓝 z, Link A b a (dec A b z) z := by
  rw [← h.left]
  apply h.source.of_near
  filter_upwards [h.near] with y hy
  exact hy.right.symm ▸ hy

lemma regular {β : ℝ} (he : β = 1) : (chart b a).Regular β z :=
  he.symm ▸ Cap.regular b h.pos h.depth

lemma boundary (wall : Bool) : (chart b a).Boundary (drum wall a) (plane wall) z :=
  Cap.boundary wall b h.pos h.depth

lemma wall_iff (wall : Bool) :
    A.cast a p ∈ (drum wall a).wall ↔ z ∈ (plane wall).wall := by
  rw [← h.cart]; exact (h.boundary wall).wall.symm

lemma good : (chart b a).Good 1 z := (h.regular rfl).good

lemma cd_cart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : V 4 → E}
    (hf : ContDiffAt ℝ k (F ∘ A.cast a) p) :
    ContDiffAt ℝ k F ((chart b a).x z) := by
  rw [h.cart]
  have hc : ContDiffAt ℝ k ((F ∘ A.cast a) ∘ A.tag a) (A.cast a p) :=
    ContDiffAt.comp _ (by rw [h.rig.tag_cast]; exact hf) (A.cd_tag h.rig.target.pos)
  exact hc.congr_of_eventuallyEq (h.rig.target.eventually.mono (fun _ hy => congrArg F hy.cast_tag.symm))

end Link

/-! ## States back to Cartesian coordinates -/

def localField (b : Bool) (a : ℝ) (v : V 4 → State) (z : V 4) : State :=
  Pull.state (J b a z)⁻¹ (v z)

def back (A : Rig) (b : Bool) (a : ℝ) (v : V 4 → State) : V 4 → State :=
  localField b a v ∘ enc A b ∘ A.tag a

namespace Link
variable (h : Link A b a p z)
include h

lemma back_eq (v : V 4 → State) :
    back A b a v (A.cast a p) = localField b a v z := by
  simp only [back, Function.comp_apply, h.rig.tag_cast, h.left]

lemma field_back (v : V 4 → State) :
    (chart b a).field (back A b a v) z = v z := by
  rw [Pull.Change.field, h.cart, h.back_eq]
  exact h.good.spatial.state_inv h.good.det _

lemma back_field (w : V 4 → State) :
    localField b a ((chart b a).field w) z = w (A.cast a p) := by
  rw [← h.cart]
  exact h.good.spatial.inv_state h.good.det _

lemma back_sub (v w : V 4 → State) :
    back A b a v (A.cast a p) - w (A.cast a p) =
    localField b a (v - (chart b a).field w) z := by
  rw [h.back_eq, ← h.back_field w]
  exact ((Pull.linear_state _).map_sub ..).symm

lemma back_of_eq {v w : V 4 → State} (he : v z = (chart b a).field w z) :
    back A b a v (A.cast a p) = w (A.cast a p) := by
  rw [h.back_eq, ← h.back_field w]
  exact congrArg (Pull.state _) he

lemma cd_back {v : V 4 → State} (hk : k ≤ ∞) (hv : ContDiffAt ℝ k v z) :
    ContDiffAt ℝ k (back A b a v) (A.cast a p) := by
  have hl : ContDiffAt ℝ k (localField b a v) z :=
    Pull.cd_state ((h.good.cd_j.of_le hk).matrix_inv h.good.det) hv
  have hs := h.source.cd_enc (k := k)
  refine ContDiffAt.comp _ ?_ (ContDiffAt.comp _ ?_ (A.cd_tag h.rig.target.pos))
  · rw [Function.comp_apply, h.rig.tag_cast, h.left]; exact hl
  · rw [h.rig.tag_cast]; exact hs

end Link

end Cap

/-! ## Jet estimates -/

lemma bound_near_real {x : Hy ℝ} {x₀ : ℝ} (h : Near (𝓝 x₀) x) : x ≲ 1 :=
  let ⟨C, _, hc⟩ := h.bounded
  bound_one_iff.mpr ⟨C, hc.mono (fun hx => hx.le)⟩

lemma near_bound_norm {E : Type} [SeminormedAddCommGroup E] [ProperSpace E] {x : Hy E}
    (h : ‖x‖ ≲ 1) : ∃ x₀, Near (𝓝 x₀) x :=
  let ⟨_, hc⟩ := bound_one_iff.mp h
  exists_near_of_norm_le (hc.mono (fun hx => (le_abs_self _).trans hx))

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E} {k : ℕ} {σ : Hy ℝ}

lemma jet_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Hy (E → ℝ)} {f : Hy (E → F)}
    (hc : JetAt .base k 1 c x) (hf : JetAt .base k σ f x) :
    JetAt .base k σ (fun y => c y • f y) x := by
  simpa only [one_mul] using hc.smul hf (.const _)

variable {M : Hy (E → Mat 4 4)}

lemma jet_entry (hm : JetAt .base k 1 M x) (i j : Fin 4) :
    JetAt .base k 1 (fun y => M y i j) x := by
  have h : JetAt .base k 1 (fun y => (M y : Fin 4 → Fin 4 → ℝ)) x := hm
  exact (h.apply i).apply j

lemma jet_state {f : Hy (E → State)}
    (hm : JetAt .base k 1 M x) (hf : JetAt .base k σ f x) :
    JetAt .base k σ (fun y => Pull.state (M y) (f y)) x := by
  refine JetAt.prodMk (JetAt.prodMk hf.fst.fst ?_) hf.snd
  refine JetAt.pi fun i => ?_
  unfold Pull.cov
  refine JetAt.sum (fun j _ => ?_)
  exact jet_smul (jet_entry hm _ _) (hf.fst.snd.apply j)

lemma jet_shadow {f : Hy (E → Shadow)}
    (hm : JetAt .base k 1 M x) (hf : JetAt .base k σ f x) :
    JetAt .base k σ (fun y => Pull.shadow (M y) (f y)) x := by
  refine JetAt.prodMk hf.fst (JetAt.pi fun i => ?_)
  simp only [pull₁, push, sum4_eq, Matrix.transpose_apply]
  refine JetAt.sum (fun j _ => ?_)
  exact jet_smul (jet_entry hm _ _) (hf.snd.apply j)

end

namespace Cap

variable {A : Rig} {wall b : Bool} {a : Hy ℝ} {z p : Hy (V 4)} {k : ℕ}

lemma jet_J {z₀ : V 4} (ha : Near (𝓝 0) a) (hz : Near (𝓝 z₀) z) :
    JetAt .base k 1 (J b a) z := by
  have h : JetAt .base k 1 (fun y => (a, y)) z :=
    (JetAt.const (Budget.bound_base.mpr (bound_near_real ha.norm))).prodMk (.of_near contDiffAt_id hz)
  exact h.comp_left (JetAt.of_near (cd_J b).contDiffAt (ha.prodMk hz)) (.const _)

lemma det_zero (b : Bool) (z : V 4) : (J b 0 z).det ≠ 0 := det b (by simp)

lemma jet_inv {z₀ : V 4} (ha : Near (𝓝 0) a) (hz : Near (𝓝 z₀) z) :
    JetAt .base k 1 (fun y => (J b a y)⁻¹) z := by
  have h : JetAt .base k 1 (fun y => (a, y)) z :=
    (JetAt.const (Budget.bound_base.mpr (bound_near_real ha.norm))).prodMk (.of_near contDiffAt_id hz)
  exact h.comp_left (JetAt.of_near (((cd_J b).contDiffAt (x := (0,z₀))).matrix_inv (det_zero b z₀))
    (ha.prodMk hz)) (.const _)

/-- Points in the two coordinate systems corresponding near a
standard tag in the cap. -/
structure Pair (A : Rig) (b : Bool) (a : Hy ℝ) (p z : Hy (V 4)) : Prop where
  tiny : Tiny a
  near : ∃ p₀, Source A b p₀ ∧ Near (𝓝 p₀) p
  eqn : Ev (enc A b p = z)

namespace Pair

variable (h : Pair A b a p z)
include h

lemma link : Ev (Link A b a p z) := by
  obtain ⟨_, s, n⟩ := h.near
  filter_upwards [n.ev s.eventually, Rig.source_near s.ne h.tiny.near h.tiny.pos n s.pos,
    h.tiny.pos, h.eqn] with _ hs hr ha he using ⟨hs, hr, ha, he⟩

lemma near_z : ∃ z₀, Near (𝓝 z₀) z :=
  let ⟨_, s, n⟩ := h.near
  ⟨_, (n.map (s.cd_enc (k := 0)).continuousAt).congr h.eqn⟩

lemma j : JetAt .base k 1 (chart b a).j z :=
  let ⟨_, n⟩ := h.near_z
  jet_J h.tiny.near n

variable {σ : Hy ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pull {F : Hy (V 4 → E)} (hf : JetAt .base k σ (F ∘ A.cast a) p) :
    JetAt .base k σ (F ∘ (chart b a).x) z := by
  have j : JetAt .base k 1 (dec A b) z :=
    let ⟨_, n⟩ := h.near_z
    .of_near (cd_dec ..).contDiffAt n
  refine (j.comp_left (hf.congr_point (h.link.mono (fun hl => hl.right.symm))) (.const _)).congr ?_
  exact h.link.mono (fun hl => hl.near_cap.mono (fun _ hy => congrArg _ hy.cart))

lemma push {F : Hy (V 4 → E)} (hf : JetAt .base k σ F z) :
    JetAt .base k σ (F ∘ enc A b) p :=
  let ⟨_, s, n⟩ := h.near
  (JetAt.of_near s.cd_enc n).comp_left (hf.congr_point (h.eqn.mono (fun he => he.symm))) (.const _)

lemma field {w : Hy (V 4 → State)} (hw : JetAt .base k σ (w ∘ A.cast a) p) :
    JetAt .base k σ ((chart b a).field w) z :=
  jet_state h.j (h.pull hw)

lemma shadow {P : Hy Problem} (hp : JetAt .base k 1 (P.shadow ∘ A.cast a) p) :
    JetAt .base k 1 ((chart b a).problem P).shadow z :=
  jet_shadow h.j (h.pull hp)

lemma force {P : Hy Problem} {τ : Hy ℝ} (ht : τ ≲ 1)
    (hf : JetAt .base k 1 (fun y : V 4 × ℝ => P.force (A.cast a y.1, y.2)) (p, τ)) :
    JetAt .base k 1 ((chart b a).problem P).force (z, τ) := by
  obtain ⟨_, nt⟩ := near_bound_norm (E := ℝ) ht.abs
  obtain ⟨_, nz⟩ := h.near_z
  have j : JetAt .base k 1 Prod.fst (z, τ) := .of_near contDiffAt_fst (nz.prodMk nt)
  refine jet_state (j.comp_left h.j (.const _)) ?_
  have jd : JetAt .base k 1 (fun y : V 4 × ℝ => (dec A b y.1, y.2)) (z, τ) :=
    .of_near (((cd_dec A b).comp contDiff_fst).prodMk contDiff_snd).contDiffAt (nz.prodMk nt)
  refine (jd.comp_left (hf.congr_point (h.link.mono (fun hl => Prod.ext hl.right.symm rfl)))
    (.const _)).congr ?_
  refine h.link.mono (fun hl => ?_)
  exact (continuous_fst.continuousAt.eventually hl.near_cap).mono
    (fun _ hy => congrArg _ (Prod.ext hy.cart rfl))

lemma back_close {v w : Hy (V 4 → State)}
    (hv : JetAt .base k σ (v - (chart b a).field w) z) :
    JetAt .base k σ ((back A b a v - w) ∘ A.cast a) p := by
  have hl : JetAt .base k σ (localField b a (v - (chart b a).field w)) z :=
    let ⟨_, nz⟩ := h.near_z
    jet_state (jet_inv h.tiny.near nz) hv
  exact (h.push hl).congr (h.link.mono (fun hy => hy.near.mono (fun _ hl => hl.back_sub ..)))

end Pair

end Cap

/-! ## Inputs from pointwise PEC calculus -/

public structure Calculus : Prop where
  corner {d : Drum} {P : Problem} {v : V 4 → State} {y : V 3} (hy : y ∈ d.rim)
    (hn : P.Nice d (tx 0 y)) (ha : SmoothNear P.a (tx 0 y))
    (hv : SmoothNear v (tx 0 y))
    (hs : ∀ᶠ z in 𝓝[d.tube] (tx 0 y), P.Sol d v z) :
    P.Corner d (v ∘ tx 0) y
  congr {d : Drum} {P : Problem} {v w : V 4 → State} {z : V 4}
    (hz : z ∈ d.tube) (hv : P.Sol d v z) (hw : ContDiffAt ℝ 2 w z)
    (he : v =ᶠ[𝓝[d.tube] z] w) : P.Sol d w z

def rate (σ : Hy ℝ) : Hy ℝ → Prop := fun x => x ≲[Budget.base] σ

namespace Cap

/-! ## Lifting the trial -/

section

variable {A : Rig} {b wall : Bool} {a : ℝ} {p z : V 4}
variable {P : Problem} {w : V 4 → State}

lemma Link.resid [TransformAPI] (h : Link A b a p z) (speed : P.α = 1)
    (hw : ContDiffAt ℝ 1 (w ∘ A.cast a) p)
    (ha : ContDiffAt ℝ 1 (P.a ∘ A.cast a) p) :
    ((chart b a).problem P).resid ((chart b a).field w)
      =ᶠ[𝓝 z] (chart b a).field (P.resid w) := by
  have cw := h.cd_cart hw
  have ca := h.cd_cart ha
  have t := h.good.cd_x.continuousAt
  filter_upwards [(h.regular speed).near, t.eventually (cw.eventually (by simp)),
    t.eventually (ca.eventually (by simp))] with y hr hy hy' using hr.resid hy hy'

lemma gap_point (ha : 0 < a) (hz : 0 < r a z) (hw : (plane wall).retract z ∈ (plane wall).wall) :
    ((chart b a).problem P).gap (plane wall) ((chart b a).field w) ((plane wall).retract z) =
      Pull.state ((chart b a).j ((plane wall).retract z))
        ((P.gap (drum wall a) w ∘ (drum wall a).retract) ((chart b a).x z)) := by
  have he : (plane wall).retract z 1 = 0 := by cases wall; cases hw; exact hw
  have hr : 0 < r a ((plane wall).retract z) := by
    rw [r, he, sub_zero]; exact inv_pos.mpr ha
  rw [(good b ha hr).gap ((boundary wall b ha hr).align hw), Pull.Change.field]
  congr 1
  exact congrArg _ (x_retract wall b ha hz)

lemma cd_retract (wall : Bool) (k : ℕ∞ω) : ContDiff ℝ k (plane wall).retract := by
  cases wall with
  | false => exact cd_zero.tx contDiff_sp
  | true => exact cd_zero.tx (contDiff_const.tx contDiff_sp.sp)

lemma Link.seam [TransformAPI] (h : Link A b a p z) (speed : P.α = 1)
    (hs : ∀ᶠ q in 𝓝[(drum wall a).tube] (A.cast a p), P.Sol (drum wall a) w q) :
    ∀ᶠ y in 𝓝[(plane wall).tube] z,
      ((chart b a).problem P).Sol (plane wall) ((chart b a).field w) y := by
  rw [← h.cart] at hs
  filter_upwards [h.near_cap.filter_mono nhdsWithin_le_nhds,
    (tendsto_tube wall b h.pos h.depth).eventually hs] with y hy hs'
  exact (hy.regular speed).sol (hy.boundary wall) hs'

lemma smooth_trace {y : V 3} (h : SmoothNear w (tx 0 y)) :
    SmoothNear (w ∘ tx 0) y := by
  have c : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) := contDiff_const.tx contDiff_id
  exact (c.continuous.continuousAt.eventually h).mono (fun _ hw => hw.comp _ c.contDiffAt)

end

lemma thread_one : Thread 1 0 := by
  have tt : timelike (CEFE.join 1 0) := by
    have t : CEFE.tail (CEFE.join 1 0) = (0 : V 3) := by funext i; fin_cases i <;> rfl
    refine ⟨zero_lt_one, ?_⟩
    rw [mdot, t]
    change -(1 * (1 : ℝ)) + _ < _
    simp [dot, sum3]
  refine ⟨⟨by simp, ?_⟩, by rwa [Matrix.one_mulVec]⟩
  rw [inv_one, show (1 : Mat 4 4) 0 = CEFE.join 1 0 by funext i; fin_cases i <;> rfl]
  exact tt

variable {A : Rig} {b wall smooth : Bool} {k : ℕ} {σ a : Hy ℝ}
variable {p z : Hy (V 4)} {K : Set (V 4)}
variable {P : Hy Problem} {w u₀ : Hy (V 4 → State)}

lemma Pair.robust (h : Pair A b a p z)
    (hn : Near (𝓝 1) (P.cof w (A.cast a p))) :
    Robust (((chart b a).problem P).cof ((chart b a).field w) z) := by
  obtain ⟨z₀, nz⟩ := h.near_z
  refine ⟨1 * J b 0 z₀, ((spatial ..).thread_iff (det_zero b z₀) 1).mpr thread_one, ?_⟩
  have nj := (h.tiny.near.prodMk nz).map (cd_J (k := 0) b).continuous.continuousAt
  have n : Near (𝓝 (1 * J b 0 z₀)) (P.cof w (A.cast a p) * J b a z) :=
    hn.tendsto.mul nj.tendsto
  refine n.congr (h.link.mono fun hl => ?_)
  rw [hl.good.cof, hl.cart]; rfl

lemma Pair.on_wall (h : Pair A b a p z) (hz : Ev (z ∈ (plane wall).wall)) :
    Ev (A.cast a p ∈ (drum wall a).wall) := by
  filter_upwards [h.link, hz] with _ hl hz using (hl.wall_iff wall).mpr hz

lemma Pair.time {y : Hy (V 3)} (h : Pair A b a p (tx 0 y)) : Ev (A.T p = 0) :=
  h.link.mono (fun hl => hl.time.trans (tx_zero ..))

lemma Pair.resid [TransformAPI] (h : Pair A b a p z)
    (t : Test A smooth k (rate σ) a (drum wall a) P w u₀ p) (hk : 1 ≤ k)
    (speed : Ev (P.α = 1)) :
    JetAt .base (k-1) σ (((chart b a).problem P).resid ((chart b a).field w)) z := by
  refine (h.field (err_big.mp t.resid)).congr ?_
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  filter_upwards [h.link, speed, t.bound.cd, t.coeff.cd] with _ hl hs hw hc
    using hl.resid hs (hw.of_le hk') (hc.of_le hk')

lemma Pair.gap (h : Pair A b a p z)
    (t : Test A smooth k (rate σ) a (drum wall a) P w u₀ p)
    (hz : Ev (z ∈ (plane wall).wall)) :
    JetAt .base k σ
      (((chart b a).problem P).gap (plane wall) ((chart b a).field w) ∘ (plane wall).retract)
      z := by
  obtain ⟨_, nz⟩ := h.near_z
  have hj : JetAt .base k 1 ((chart b a).j ∘ (plane wall).retract) z :=
    (JetAt.of_near (cd_retract wall _).contDiffAt nz).comp_left
      (h.j.congr_point (hz.mono (fun hz => (Drum.retract_eq hz).symm))) (.const _)
  have hjg : JetAt .base k σ
      ((P.gap (drum wall a) w ∘ (drum wall a).retract) ∘ (chart b a).x) z :=
    h.pull (err_big.mp (t.gap (h.on_wall hz)))
  refine (jet_state hj hjg).congr ?_
  filter_upwards [h.link, hz] with _ hl hz
  filter_upwards [near_r hl.depth, (Drum.tendsto_retract hz) self_mem_nhdsWithin]
    with z hr hr' using gap_point hl.pos hr hr'

lemma Pair.bottom {y : Hy (V 3)} (h : Pair A b a p (tx 0 y))
    (t : Test A smooth k (rate σ) a (drum wall a) P w u₀ p) :
    JetAt .base k σ (fun v =>
      (chart b a).field w (tx 0 v) - (chart b a).field u₀ (tx 0 v)) y := by
  have jw := h.field (err_big.mp (t.seam_err h.time))
  have jw' : JetAt .base k σ
      (fun z => (chart b a).field w z - (chart b a).field u₀ z) (tx 0 y) := by
    refine jw.neg.congr (.of_forall (.of_forall (fun z => ?_)))
    simp only [Pull.Change.field, Pi.sub_apply, (Pull.linear_state _).map_sub, neg_sub]
  obtain ⟨z₀, nz⟩ := h.near_z
  have ny : Near (𝓝 (sp z₀)) y :=
    (nz.map continuous_sp.continuousAt).congr (.of_forall (sp_tx ..))
  exact (JetAt.of_near (contDiffAt_const.tx contDiffAt_id) ny).comp_left jw' (.const _)

lemma Pair.nice [TransformAPI] (h : Pair A b a p z)
    (t : Test A smooth k (rate σ) a (drum wall a) P w u₀ p)
    (speed : Ev (P.α = 1)) :
    Ev (((chart b a).problem P).Nice (plane wall) z) := by
  filter_upwards [h.link, speed, t.nice] with _ hl hs hn
  exact (hl.regular hs).nice (hl.boundary wall) (hl.cart.symm ▸ hn)

lemma Pair.corner [TransformAPI] (c : Calculus) {y : Hy (V 3)} (h : Pair A b a p (tx 0 y))
    (t : Test A smooth k (rate σ) a (drum wall a) P w u₀ p)
    (speed : Ev (P.α = 1)) (hy : Ev (y ∈ (plane wall).rim)) :
    Ev (SmoothNear ((chart b a).problem P).a (tx 0 y) ∧
        SmoothNear ((chart b a).field u₀ ∘ tx 0) y ∧
        ((chart b a).problem P).Corner (plane wall) ((chart b a).field u₀ ∘ tx 0) y) := by
  have hc := t.corner h.time (h.on_wall (hy.mono (fun hy => Drum.tx_mem_wall.mpr hy)))
  filter_upwards [hc, hy, h.link, speed, h.nice t speed, t.seam h.time] with _ hc hy hl hs hn hb
  rw [← hl.cart] at hc
  have ha := (hl.regular hs).smooth_a hc.1
  have hu := (hl.regular hs).smooth_field hc.2
  exact ⟨ha, smooth_trace hu, c.corner hy hn ha hu (hl.seam hs hb)⟩

/-- Trial supported on one cap. -/
structure Single (wall b : Bool) (A : Rig) (K : Set (V 4))
    (smooth : Bool) (k : ℕ) (σ a : Hy ℝ) (P : Hy Problem)
    (w u₀ : Hy (V 4 → State)) : Prop where
  trial : Trial wall A K smooth (price k) (rate σ) a P w u₀
  cap : ∀ p ∈ K, Source A b p
  pos : Ev (0 < σ)

namespace Single
variable (h : Single wall b A K smooth k σ a P w u₀)
include h

lemma pair (hp : Halo wall A K p) : Pair A b a p (enc A b p) :=
  let ⟨_, hk, n⟩ := hp.near
  ⟨h.trial.tiny, ⟨_, h.cap _ hk, n⟩, .of_forall rfl⟩

lemma send (hp : Halo wall A K p) :
    (plane wall).Halo (enc A b '' K) (enc A b p) :=
  let ⟨_, hk, n⟩ := hp.near
  ⟨hp.mem.mono (fun hm => enc_mem.mpr hm),
   _, mem_image_of_mem _ hk, n.map ((h.cap _ hk).cd_enc (k := 0)).continuousAt⟩

lemma receive (hz : (plane wall).Halo (enc A b '' K) z) :
    Pair A b a (dec A b z) z ∧
      Test A smooth (price k) (rate σ) a (drum wall a) P w u₀ (dec A b z) := by
  obtain ⟨_, ⟨_, hk, rfl⟩, n⟩ := hz.near
  have s := h.cap _ hk
  refine ⟨⟨h.trial.tiny, ⟨_, s, n.map s.tendsto_dec⟩, n.ev s.enc_dec_near⟩,
    h.trial.test ⟨?_, _, hk, n.map s.tendsto_dec⟩⟩
  filter_upwards [n.ev s.enc_dec_near, hz.mem] with _ he hm
  apply (enc_mem (b := b)).mp
  rwa [he]

lemma small : σ ≺ 1 := h.trial.tolerance.tiny (Budget.Bound.refl σ)

lemma lift [TransformAPI] (c : Calculus) :
    Sweep.Trial (plane wall) (enc A b '' K) (price k) σ
      ((chart b a).problem P) ((chart b a).field u₀ ∘ tx 0) ((chart b a).field w) where
  compact := h.trial.basin.compact.image_of_continuousOn
    (fun y hy => ((h.cap y hy).cd_enc (k := 0)).continuousAt.continuousWithinAt)
  sub := image_subset_iff.mpr (fun _ hy => enc_mem.mpr (h.trial.basin.sub hy))
  pos := h.pos
  small := h.small
  nice _ hz := let ⟨r, t⟩ := h.receive hz; r.nice t h.trial.speed
  α_bound := bound_near_real h.trial.tiny.near
  c_bound := h.trial.c_bound
  a_bound _ hz := let ⟨r, t⟩ := h.receive hz; r.pull t.coeff
  force_bound _ hz τ ht := let ⟨r, t⟩ := h.receive hz; r.force ht (t.force τ ht)
  shadow_bound _ hz hw := let ⟨r, t⟩ := h.receive hz; r.shadow (t.shadow (r.on_wall hw))
  bound _ hz := let ⟨r, t⟩ := h.receive hz; r.field t.bound
  robust _ hz := let ⟨r, t⟩ := h.receive hz; r.robust t.flat
  resid _ hz := let ⟨r, t⟩ := h.receive hz; r.resid t (by unfold price; omega) h.trial.speed
  gap _ hz := let ⟨r, t⟩ := h.receive hz; r.gap t
  bottom _ hy := let ⟨r, t⟩ := h.receive hy; r.bottom t
  corner _ hy := let ⟨r, t⟩ := h.receive hy; r.corner c t h.trial.speed

lemma fine (s : smooth = true) :
    Fine (plane wall) (enc A b '' K)
      ((chart b a).problem P) ((chart b a).field u₀ ∘ tx 0) where
  time _ hz := by
    obtain ⟨r, t⟩ := h.receive hz
    filter_upwards [r.link, t.fine s] with _ hl ha
    rw [← hl.cart] at ha
    exact (hl.regular rfl).smooth_a ha
  bottom _ hy := by
    obtain ⟨r, t⟩ := h.receive hy
    filter_upwards [r.link, t.fine_seam s r.time] with _ hl ha
    rw [← hl.cart] at ha
    exact smooth_trace ((hl.regular rfl).smooth_field ha)

end Single
end Cap

/-! ## Completing a solution on the halo -/

def cofLin : (State × TAlg) →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x.1.cof x.2
    map_add' := by intros; funext i j; fin_cases j <;> rfl
    map_smul' := by intros; funext i j; fin_cases j <;> rfl
  }

lemma cof_shift (P : Problem) (w u : V 4 → State) (q : V 4) :
    P.cof w q + cofLin (u q - w q, 0) = P.cof u q := by
  change cofLin (w q, P.a q) + _ = _
  rw [← map_add, Prod.mk_add_mk, add_sub_cancel, add_zero]; rfl

lemma flat_close {P : Hy Problem} {w u : Hy (V 4 → State)} {q : Hy (V 4)}
    (h : Near (𝓝 1) (P.cof w q))
    (he : ‖u q - w q‖ ≺ 1) :
    Near (𝓝 1) (P.cof u q) := by
  have n : Near (𝓝 0) (u q - w q) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr ((Asymptotics.isLittleO_one_iff ℝ).mp
      (little_iff_isLittleO.mp (little_one_iff.mpr he)))
  have hn := h.tendsto.add
    (cofLin.continuous.continuousAt.tendsto.comp (n.tendsto.prodMk_nhds
      (tendsto_const_nhds (x := (0 : TAlg)))))
  rw [show cofLin (0,0) = 0 from map_zero cofLin, add_zero] at hn
  exact hn.congr (fun _ => cof_shift ..)

lemma seam_unique [Propagation] {P : Problem} {d : Drum} {u u₀ : V 4 → State} {q : V 4}
    (speed : P.α = 1) (hq : q ∈ d.tube) (ht : q 0 = 0)
    (hs : ∀ᶠ y in 𝓝[d.tube] q, P.Sol d u y ∧ (y 0 = 0 → u y = u₀ y))
    (hs₀ : ∀ᶠ y in 𝓝[d.tube] q, P.Sol d u₀ y) :
    u =ᶠ[𝓝[d.tube] q] u₀ := by
  have hd : Drained d (P.lor u) {q} :=
    drained_of_zero isCompact_singleton (singleton_subset_iff.mpr hq)
      (by rintro _ rfl; exact ht)
  refine Propagation.unique speed hd.toEmpty ?_ ?_ (by simp) q (mem_singleton q)
  · rintro _ rfl
    exact ((hs.mono (fun _ h => h.1)).and hs₀)
  · rintro x rfl
    exact ((d.tendsto_tx 0 x).eventually hs).mono (fun _ h => h.2 (tx_zero ..))

lemma cast_eventually {wall : Bool} {A : Rig} {a : ℝ} {p : V 4}
    (h : A.Source a p) (ha : 0 < a) {R : V 4 → Prop}
    (hr : ∀ᶠ y in 𝓝 p, y ∈ tube wall A → R (A.cast a y)) :
    ∀ᶠ q in 𝓝[(drum wall a).tube] (A.cast a p), R q := by
  rw [eventually_nhdsWithin_iff, ← h.map_nhds, eventually_map]
  filter_upwards [hr, h.eventually] with y hy hs
  exact fun hm => hy ((cast_mem hs ha).mp hm)

section
variable {wall smooth : Bool} {A : Rig} {K : Set (V 4)} {k : ℕ} {a σ : Hy ℝ}
variable {P : Hy Problem} {w u₀ u : Hy (V 4 → State)} {p : Hy (V 4)}

lemma Halo.eventually_cast (h : Halo wall A K p)
    (r : Region wall A K) (t : Tiny a) {R : Hy (V 4 → Prop)}
    (hr : ∀ y : Hy (V 4), Halo wall A K y → Ev (R (A.cast a y))) :
    Ev (∀ᶠ q in 𝓝[(drum wall a).tube] (A.cast a p), R q) := by
  obtain ⟨z, hz, np⟩ := h.near
  obtain ⟨S, hS, he⟩ := exists_set_of_near (l := 𝓝 z)
    (fun y => y ∈ tube wall A → R (A.cast a y))
    (fun y ny => ev_imp.mpr (fun hy => hr y ⟨hy, z, hz, ny⟩))
  filter_upwards [h.source r t, t.pos, np.ev (eventually_eventually_nhds.mpr hS), he]
    with _ hs ha hn he
  exact cast_eventually hs ha (hn.mono he)

lemma complete [Propagation]
    (h : Trial wall A K smooth (price k) (rate σ) a P w u₀)
    (error : ∀ p : Hy (V 4), Halo wall A K p → JetAt .base k σ ((u - w) ∘ A.cast a) p)
    (sol : ∀ p : Hy (V 4), Halo wall A K p → Ev (P.Sol (drum wall a) u (A.cast a p)))
    (bottom : ∀ p : Hy (V 4), Halo wall A K p → Ev (A.T p = 0) →
      Ev (u (A.cast a p) = u₀ (A.cast a p)))
    (cd : ∀ p : Hy (V 4), Halo wall A K p →
      Ev (∀ᶠ q in 𝓝 (A.cast a p), ContDiffAt ℝ (grade smooth k) u q)) :
    Repair wall A K smooth k (rate σ) a P w u₀ u where
  sol := ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
    (h.basin.halo hp).eventually_cast h.basin.toRegion h.tiny sol
  cd := ev_forall.mpr fun _ => ev_imp.mpr fun hp => cd _ (h.basin.halo hp)
  error p hp := err_big.mpr (error p (h.basin.halo hp))
  flat p hp :=
    let hh := h.basin.halo hp
    flat_close (h.test hh).flat (h.tolerance.tiny (error p hh).val)
  seam := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun ht => ?_
    have hh := h.basin.halo hp
    have s : Ev (∀ᶠ q in 𝓝[(drum wall a).tube] (A.cast a p),
        P.Sol (drum wall a) u q ∧ (q 0 = 0 → u q = u₀ q)) := by
      refine hh.eventually_cast h.basin.toRegion h.tiny fun y hy => ?_
      exact ev_and.mpr ⟨sol y hy, ev_imp.mpr (bottom y hy)⟩
    filter_upwards [h.speed, hh.cast h.basin.toRegion h.tiny, ht, s, (h.test hh).seam ht]
      with _ hs hm ht hu hu₀ using seam_unique hs hm ht hu hu₀

end

namespace Cap

variable {A : Rig} {wall b smooth : Bool} {k : ℕ}

lemma Link.sol_back [TransformAPI] (c : Calculus)
    {a : ℝ} {p z : V 4} {P : Problem} {v : V 4 → State}
    (h : Link A b a p z) (speed : P.α = 1)
    (hz : z ∈ (plane wall).tube) (hn : P.Nice (drum wall a) (A.cast a p))
    (hs : ((chart b a).problem P).Sol (plane wall) v z) :
    P.Sol (drum wall a) (back A b a v) (A.cast a p) := by
  have cd := h.cd_back (by decide) hs.cd
  rw [← h.cart] at hn cd ⊢
  refine (h.regular speed).of_sol (h.boundary wall) hn.toValid cd ?_
  exact c.congr hz hs (h.good.cd_field (by decide) cd)
    ((h.near_cap.mono (fun _ hl => (hl.field_back v).symm)).filter_mono nhdsWithin_le_nhds)

lemma Link.smooth_back {a : ℝ} {p z : V 4} {v : V 4 → State}
    (h : Link A b a p z) (hs : SmoothNear v z) :
    SmoothNear (back A b a v) (A.cast a p) := by
  rw [← h.left] at hs
  rw [SmoothNear, ← h.rig.map_nhds, eventually_map]
  filter_upwards [h.near, (h.source.cd_enc (k := 0)).continuousAt.eventually hs]
    with y hl hc using hl.cd_back le_rfl hc

lemma bottom_ext {d : Drum} {K : Set (V 4)} {σ : Hy ℝ} {P : Hy Problem}
    {w v v₀ : Hy (V 4 → State)} {z : Hy (V 4)}
    (r : Sweep.Repair d K k σ P (v₀ ∘ tx 0) w v)
    (hz : d.Halo K z) (ht : Ev (z 0 = 0)) :
    Ev (v z = v₀ z) := by
  have e : Ev (z = tx 0 (sp z)) := ht.mono (fun ht => by rw [← ht, tx_sp])
  have hh : d.Halo K (tx 0 (sp z)) := by
    obtain ⟨_, hk, n⟩ := hz.near
    refine ⟨?_, _, hk, n.congr e⟩
    filter_upwards [hz.mem, e] with _ hm he using he ▸ hm
  filter_upwards [r.bottom (sp z) hh, e] with _ h he
  rw [he]
  exact h

theorem Single.solve [TransformAPI] [Propagation] [WP] (c : Calculus)
    {K : Set (V 4)} {σ a : Hy ℝ} {P : Hy Problem} {w u₀ : Hy (V 4 → State)}
    (h : Single wall b A K smooth k σ a P w u₀) :
    ∃ u : Hy (V 4 → State), Repair wall A K smooth k (rate σ) a P w u₀ u := by
  have t := h.lift c
  obtain ⟨v, r⟩ := WP.solve t
  refine ⟨back A b a v, complete h.trial (fun p hp => (h.pair hp).back_close
    (r.close _ (h.send hp))) ?_ ?_ ?_⟩
  · intro p hp
    have hz := h.send hp
    filter_upwards [(h.pair hp).link, h.trial.speed, hz.mem, (h.trial.test hp).nice, r.sol _ hz]
      with _ hl hs hm hn hv using hl.sol_back c hs hm hn hv
  · intro p hp ht
    filter_upwards [(h.pair hp).link, bottom_ext r (h.send hp) ht] with _ hl he
    exact hl.back_of_eq he
  · intro p hp
    have hz := h.send hp
    cases smooth with
    | true =>
      filter_upwards [(h.pair hp).link, r.smooth (h.fine rfl) _ hz] with _ hl hs
      exact hl.smooth_back hs
    | false =>
      have hk : k ≤ price k := by unfold price; omega
      filter_upwards [(h.pair hp).link, (r.close _ hz).cd,
        ((t.bound _ hz).of_le (.of_forall hk)).cd] with i hl ce cw
      have cv : ContDiffAt ℝ k v (enc A b p) :=
        (ce.add cw).congr_of_eventuallyEq (.of_forall (fun _ => (sub_add_cancel ..).symm))
      change ∀ᶠ q in 𝓝 (A.cast a p), ContDiffAt ℝ k _ q
      exact (hl.cd_back (WithTop.coe_le_coe.mpr le_top) cv).eventually (by simp)

end Cap
/-!
# Gluing the annular caps

Finish the annular repair of ADh4.1 and ADi2, given drainage of
regular basins. Split the basin into two smaller basins, one in each
stereographic cap. Obtain solutions by `Cap`. Uniqueness on the
overlap lets us glue them; use a convex combination through the wall
for regularity.

Also includes normalizing the tolerance to a single O(σ) rate before
solving.
-/

/-! ## Normalization -/

variable {wall smooth : Bool} {A : Rig} {K : Set (V 4)} {k : ℕ} {a σ : Hy ℝ}
variable {G : Hy ℝ → Prop} {P : Hy Problem} {w u₀ u : Hy (V 4 → State)}

/-- Uniform rate for an internal family of (nonnegative) errors. -/
lemma Tolerance.uniform (t : Tolerance G) (S : Hy (Set ℝ))
    (h : ∀ y : Hy ℝ, Ev (y ∈ S) → G y) :
    ∃ σ : Hy ℝ, Ev (0 < σ) ∧ G σ ∧ Ev (∀ y ∈ S, y ≤ 2 * σ) := by
  obtain ⟨x, hx, gx⟩ := t.nontrivial
  have hg (y : Hy ℝ) (hy : Ev (y ∈ insert x S)) : G y := by
    rcases ev_or.mp hy with he | hy
    · exact t.down gx (Bound.of_ev_eq he)
    · exact h y hy
  have hb : Ev (∀ y ∈ insert x S, y ≤ 1) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    by_contra hn
    exact t.tiny (hg y hy) (Bound.of_le (.of_forall zero_le_one)
      ((ev_not.mpr hn).mono (fun e => le_of_not_ge e)))
  have e : Ev (∃ σ ∈ insert x S, 0 < σ ∧ ∀ y ∈ S, y ≤ 2 * σ) := by
    filter_upwards [hx, hb] with _ hx hb
    have b : BddAbove (insert x S) := ⟨1, fun y => hb y⟩
    have pos : 0 < sSup (insert x S) := hx.trans_le (le_csSup b (mem_insert _ _))
    obtain ⟨y, hy, he⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) (half_lt_self pos)
    exact ⟨y, hy, (half_pos pos).trans he, fun z hz =>
      (le_csSup b (mem_insert_of_mem x hz)).trans ((div_lt_iff₀' zero_lt_two).mp he).le⟩
  obtain ⟨y, hy⟩ := ev_exists.mp e
  exact ⟨y, hy.mono (fun h => h.2.1), hg _ (hy.mono (fun h => h.1)), hy.mono (fun h => h.2.2)⟩

lemma Err.to_rate {p : Hy (V 4)} (e : Err G k w p) (he : Ev (jnorm k w p ≤ 2 * σ)) :
    Err (rate σ) k w p :=
  ⟨e.1, Budget.base.of_bound
    ((Bound.of_le (.of_forall (jnorm_nonneg ..)) he).trans (.const_mul _ .rfl))⟩

lemma Trial.normalize (h : Trial wall A K smooth k G a P w u₀) :
    ∃ σ : Hy ℝ, Ev (0 < σ) ∧ G σ ∧ Trial wall A K smooth k (rate σ) a P w u₀ := by
  obtain ⟨D, contains, test⟩ := h.tests
  let d : Hy Drum := drum wall a
  let r : Hy (V 4 → ℝ) := jnorm (k-1) (P.resid w ∘ A.cast a)
  let g : Hy (V 4 → ℝ) := jnorm k (P.gap d w ∘ d.retract ∘ A.cast a)
  let s : Hy (V 4 → ℝ) := jnorm k ((u₀ - w) ∘ A.cast a)
  let S : Hy (Set ℝ) := {y | ∃ p ∈ D,
    y = r p ∨ (A.cast a p ∈ d.wall ∧ y = g p) ∨ (A.T p = 0 ∧ y = s p)}
  have hs (y : Hy ℝ) (hy : Ev (y ∈ S)) : G y := by
    obtain ⟨p, hp⟩ := ev_exists.mp hy
    obtain ⟨hm, he⟩ := ev_and.mp hp
    rcases ev_or.mp he with hr | he
    · exact h.tolerance.down (test p hm).resid.2 (Bound.of_ev_eq hr)
    rcases ev_or.mp he with hg | hs
    · obtain ⟨hw, he⟩ := ev_and.mp hg
      exact h.tolerance.down ((test p hm).gap hw).2 (Bound.of_ev_eq he)
    · obtain ⟨ht, he⟩ := ev_and.mp hs
      exact h.tolerance.down ((test p hm).seam_err ht).2 (Bound.of_ev_eq he)
  obtain ⟨σ, pos, gs, bound⟩ := h.tolerance.uniform S hs
  refine ⟨σ, pos, gs, { h with
    tolerance := Tolerance.big pos (Budget.strict_base.mpr (h.tolerance.tiny gs))
    tests := ⟨D, contains, fun p hm => ?_⟩
  }⟩
  refine { test p hm with
    resid := (test p hm).resid.to_rate ?_
    gap hw := ((test p hm).gap hw).to_rate ?_
    seam_err ht := ((test p hm).seam_err ht).to_rate ?_
  }
  · filter_upwards [bound, hm] with _ hb hm using hb _ ⟨p, hm, Or.inl rfl⟩
  · filter_upwards [bound, hm, hw] with _ hb hm hw using hb _ ⟨p, hm, .inr (.inl ⟨hw, rfl⟩)⟩
  · filter_upwards [bound, hm, ht] with _ hb hm ht using hb _ ⟨p, hm, .inr (.inr ⟨ht, rfl⟩)⟩

lemma Repair.denormalize (r : Repair wall A K smooth k (rate σ) a P w u₀ u)
    (t : Tolerance G) (gs : G σ) : Repair wall A K smooth k G a P w u₀ u :=
  { r with error := fun p hp =>
    ⟨(r.error p hp).1, t.down gs (Budget.bound_base.mp (r.error p hp).2)⟩ }

lemma Trial.restrict (h : Trial wall A K smooth k G a P w u₀)
    {L : Set (V 4)} (sub : L ⊆ K) (b : Basin wall A L) :
    Trial wall A L smooth k G a P w u₀ :=
  { h with basin := b
           tests :=
             let ⟨D, c, t⟩ := h.tests
             ⟨D, fun p hp =>
               let ⟨_, hm, n⟩ := hp.near
               c p ⟨hp.mem, _, sub hm, n⟩, t⟩ }

/-! ## Splitting into two basins

Add a top: signed latitude above a (negative) threshold. To ensure
strictness despite the tops being angular, make the threshold
increase strictly with T.
-/

def latitude (p : V 4) := angle p (Fin.last 2)

def top (A : Rig) (b : Bool) (p : V 4) :=
  (-1 - Real.exp (-A.T p)) - (4 * sph.sign b) * latitude p

lemma cd_lat {p : V 4} {n : ℕ∞ω} (hp : 0 < radius p) :
    ContDiffAt ℝ n latitude p :=
  contDiffAt_pi.mp (cd_angle hp) _

lemma top_good (hne : A.C ≠ 0) (b : Bool) {p : V 4} (hp : 0 < radius p) :
    TopAt A p (top A b) := by
  have hlat := (cd_lat hp).differentiableAt one_ne_zero
  have he := (A.cd_T (k := 1) hp).neg.exp
  refine top_at (D := fun u r => Real.exp (-A.T p) * (A.t * u - A.C * r)) hp
    ((contDiffAt_const.sub he).sub (contDiffAt_const.mul (cd_lat hp))) ?_ ?_ ?_
  · intro u r
    have ht := (A.cd_T hp).differentiableAt one_ne_zero
    have el : fderiv ℝ latitude p (tx u (r • angle p)) = 0 := by
      let L : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last 2)
      change fderiv ℝ (L ∘ angle) p _ = _
      rw [fderiv_comp _ L.differentiableAt ((cd_angle hp).differentiableAt one_ne_zero),
        ContinuousLinearMap.comp_apply, fderiv_angle_tx hp, map_zero]
    unfold top
    rw [fderiv_fun_sub ((he.differentiableAt one_ne_zero).const_sub _) (hlat.const_mul _),
      fderiv_const_mul hlat, sub_apply, smul_apply, el, smul_zero, sub_zero,
      fderiv_const_sub, fderiv_exp (show DifferentiableAt ℝ (fun y => -A.T y) p from ht.neg), fderiv_fun_neg,
      neg_apply, smul_apply, neg_apply, smul_eq_mul, mul_neg, neg_neg,
      A.fderiv_T hp, tx_zero, sp_tx, dotProduct_smul, rad_eq_one.mp (rad_angle hp),
      smul_eq_mul, mul_one]
  · rw [mul_zero, mul_neg, mul_inv_cancel₀ hne, zero_sub, neg_neg, mul_one]
    exact Real.exp_pos _
  · rw [mul_sub A.C, mul_inv_cancel₀ hne,
      show A.t * (2 * A.C) = A.C * (2 * A.t) by ring,
      sub_sub_cancel, mul_one]
    exact Real.exp_pos _

def patch (A : Rig) (K : Set (V 4)) (b : Bool) := K ∩ {p | top A b p ≤ 0}

lemma patch_basin (h : Basin wall A K) (b : Bool) :
    Basin wall A (patch A K b) :=
  h.cut (fun _ hp => top_good h.ne b (h.positive _ hp))

lemma patch_overlap (h : Basin wall A K) :
    Basin wall A (patch A K false ∩ patch A K true) := by
  have e : patch A K false ∩ patch A K true = patch A (patch A K false) true := by
    exact Set.ext fun _ =>
      ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  rw [e]
  exact patch_basin (patch_basin h _) _

lemma patch_cap (h : Basin wall A K) (b : Bool) (p : V 4) (hp : p ∈ patch A K b) :
    Cap.Source A b p := by
  refine ⟨h.ne, h.positive p hp.1, ?_⟩
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.time _ hp.1))
  have ht : (-1 - Real.exp (-A.T p)) - 4 * (sph.sign b * latitude p) ≤ 0 := by
    rw [← mul_assoc]; exact hp.2
  change 1 + sph.sign b * latitude p ≠ 0
  linarith only [he, ht]

lemma coverage {p : V 4} (hp : p ∈ K) (A : Rig) :
    (p ∈ patch A K false ∧ latitude p < 0) ∨
    (p ∈ patch A K true ∧ 1 < 4 * latitude p) ∨
    p ∈ patch A K false ∩ patch A K true := by
  have he := Real.exp_pos (-A.T p)
  have hf : 4 * latitude p ≤ 1 → p ∈ patch A K false := by
    intro hl; refine ⟨hp, ?_⟩
    change (-1 - _) - (4 * -1) * latitude p ≤ 0
    linarith only [hl, he]
  have ht : 0 ≤ latitude p → p ∈ patch A K true := by
    intro hl; refine ⟨hp, ?_⟩
    change (-1 - _) - (4 * 1) * latitude p ≤ 0
    linarith only [hl, he]
  rcases lt_or_ge (latitude p) 0 with hl|hl
  · exact .inl ⟨hf (by linarith only [hl]), hl⟩
  rcases lt_or_ge 1 (4 * latitude p) with hu|hu
  · exact .inr (.inl ⟨ht hl, hu⟩)
  · exact .inr (.inr ⟨hf hu, ht hl⟩)

/-! ## Regularity of gluing -/

def weight (q : V 4) := Real.smoothTransition (4 * latitude q)

def glue (v z : V 4 → State) (q : V 4) := v q + weight q • (z q - v q)

section
variable {q : V 4} {v z v₀ : V 4 → State}

lemma cd_weight (hq : 0 < radius q) :
    ContDiffAt ℝ ∞ weight q :=
  Real.smoothTransition.contDiffAt.comp q (contDiffAt_const.mul (cd_lat hq))

lemma glue_left (hq : 0 < radius q) (hl : latitude q < 0) :
    glue v z =ᶠ[𝓝 q] v := by
  filter_upwards [(cd_lat (n := 0) hq).continuousAt.eventually (gt_mem_nhds hl)] with y hy
  rw [glue, weight, Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy.le), zero_smul, add_zero]

lemma glue_right (hq : 0 < radius q) (hl : 1 < 4 * latitude q) :
    glue v z =ᶠ[𝓝 q] z := by
  filter_upwards [(continuousAt_const.mul (cd_lat (n := 0) hq).continuousAt).eventually
    (lt_mem_nhds hl)] with y hy
  change 1 < 4 * latitude y at hy
  rw [glue, weight, Real.smoothTransition.one_of_one_le hy.le,
    one_smul, add_sub_cancel]

lemma glue_agree {d : Drum} (he : v =ᶠ[𝓝[d.tube] q] z) :
    glue v z =ᶠ[𝓝[d.tube] q] v := by
  filter_upwards [he] with y hy
  rw [glue, hy, sub_self, smul_zero, add_zero]

structure Good (d : Drum) (P : Problem) (n : ℕ∞ω) (v₀ v : V 4 → State) (q : V 4) : Prop where
  mem : q ∈ d.tube
  sol : ∀ᶠ y in 𝓝[d.tube] q, P.Sol d v y
  cd : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ n v y
  seam : q 0 = 0 → v =ᶠ[𝓝[d.tube] q] v₀

variable {d : Drum} {Q : Problem} {n : ℕ∞ω}

lemma Good.replace (c : Calculus) (g : Good d Q n v₀ v q)
    (cd : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ n z y)
    (cd₂ : ContDiffAt ℝ 2 z q) (he : z =ᶠ[𝓝[d.tube] q] v) :
    Good d Q n v₀ z q := by
  refine ⟨g.mem, ?_, cd, fun ht => he.trans (g.seam ht)⟩
  filter_upwards [g.sol, (cd₂.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin] with y hs hc he hy
  exact c.congr hy hs hc (EventuallyEq.symm he)

lemma Good.cd₂ (g : Good d Q n v₀ v q) : ContDiffAt ℝ 2 v q :=
  (g.sol.self_of_nhdsWithin g.mem).cd

lemma Good.of_near (c : Calculus) (g : Good d Q n v₀ v q) (he : z =ᶠ[𝓝 q] v) :
    Good d Q n v₀ z q := by
  refine g.replace c ?_ (g.cd₂.congr_of_eventuallyEq he) (he.filter_mono nhdsWithin_le_nhds)
  filter_upwards [g.cd, eventually_eventually_nhds.mpr he] with y hc he
  exact hc.congr_of_eventuallyEq he

lemma Good.both (c : Calculus) (hn : n ≤ ∞) (hq : 0 < radius q)
    (gv : Good d Q n v₀ v q) (gz : Good d Q n v₀ z q)
    (he : v =ᶠ[𝓝[d.tube] q] z) :
    Good d Q n v₀ (glue v z) q := by
  refine gv.replace c ?_ (gv.cd₂.add (((cd_weight hq).of_le (by decide)).smul
    (gz.cd₂.sub gv.cd₂))) (glue_agree he)
  filter_upwards [gv.cd, gz.cd, near_radius hq] with y cv cz hy
  exact cv.add (((cd_weight hy).of_le hn).smul (cz.sub cv))

end

/-! ## Gluing with estimates -/

structure At (wall : Bool) (A : Rig) (smooth : Bool) (k : ℕ) (σ a : Hy ℝ)
    (P : Hy Problem) (w u₀ u : Hy (V 4 → State)) (p : Hy (V 4)) : Prop where
  good : Ev (Good (drum wall a) P (grade smooth k) u₀ u (A.cast a p))
  error : JetAt .base k σ ((u - w) ∘ A.cast a) p
  flat : Near (𝓝 1) (P.cof u (A.cast a p))

lemma repair_iff (r : Region wall A K) (t : Tiny a) :
    Repair wall A K smooth k (rate σ) a P w u₀ u ↔
      ∀ p : Hy (V 4), Ev (p ∈ K) → At wall A smooth k σ a P w u₀ u p := by
  constructor
  · intro h p hp
    refine ⟨?_, err_big.mp (h.error p hp), h.flat p hp⟩
    filter_upwards [hp, r.cast t, h.sol, h.cd, h.seam] with _ hp hm hs hc he
    exact ⟨hm p hp, hs p hp, hc p hp, he p hp⟩
  · intro h
    exact {
      sol := ev_forall.mpr fun p => ev_imp.mpr fun hp => (h p hp).good.mono (fun g => g.sol)
      cd := ev_forall.mpr fun p => ev_imp.mpr fun hp => (h p hp).good.mono (fun g => g.cd)
      seam := ev_forall.mpr fun p => ev_imp.mpr fun hp => (h p hp).good.mono (fun g => g.seam)
      error := fun p hp => err_big.mpr (h p hp).error
      flat := fun p hp => (h p hp).flat
    }

variable {p : Hy (V 4)} {v z : Hy (V 4 → State)}

lemma At.of_near (c : Calculus) (h : At wall A smooth k σ a P w u₀ v p)
    (s : Ev (A.Source a p)) (he : Ev (z =ᶠ[𝓝 (A.cast a p)] v)) :
    At wall A smooth k σ a P w u₀ z p := by
  refine ⟨?_, h.error.congr ?_, h.flat.congr ?_⟩
  · filter_upwards [h.good, he] with _ g he using g.of_near c he
  · filter_upwards [s, he] with _ s he
    filter_upwards [(A.cd_cast (k := 0) s.pos).continuousAt.eventually he] with _ hy
    simp only [Function.comp_apply, Pi.sub_apply, hy]
  · filter_upwards [he] with _ he
    rw [Problem.cof, Problem.cof, he.eq_of_nhds]

lemma glue_jet {a : ℝ} {y : V 4} (s : A.Source a y) (v z w : V 4 → State) :
    (glue v z - w) ∘ A.cast a =ᶠ[𝓝 y] fun p =>
      ((v - w) ∘ A.cast a) p + weight p •
        (((z - w) ∘ A.cast a) p - ((v - w) ∘ A.cast a) p) := by
  filter_upwards [s.eventually] with p hp
  have e : weight (A.cast a p) = weight p := by
    simp only [weight, latitude, hp.angle_cast]
  simp only [Function.comp_apply, Pi.sub_apply, glue, e]
  rw [sub_sub_sub_cancel_right, sub_add_eq_add_sub]

lemma At.both (c : Calculus)
    (r : Region wall A K) (t : Tiny a) (hp : Halo wall A K p)
    (hv : At wall A smooth k σ a P w u₀ v p) (hz : At wall A smooth k σ a P w u₀ z p)
    (he : Ev (v =ᶠ[𝓝[(drum wall a).tube] (A.cast a p)] z)) :
    At wall A smooth k σ a P w u₀ (glue v z) p := by
  refine ⟨?_, ?_, hv.flat.congr ?_⟩
  · have hn : grade smooth k ≤ ∞ := by
      cases smooth
      · exact WithTop.coe_le_coe.mpr le_top
      · exact le_rfl
    filter_upwards [hp.source r t, hv.good, hz.good, he] with _ s gv gz he
    exact gv.both c hn s.target.pos gz he
  · obtain ⟨_, hy, n⟩ := hp.near
    have jw : JetAt .base k 1 weight p :=
      .of_near ((cd_weight (r.positive _ hy)).of_le (WithTop.coe_le_coe.mpr le_top)) n
    refine (hv.error.add (jet_smul jw (hz.error.sub hv.error))).congr ?_
    filter_upwards [hp.source r t] with _ s using glue_jet s v z w
  · filter_upwards [hv.good, he] with _ g he
    rw [Problem.cof, Problem.cof, (glue_agree he).self_of_nhdsWithin g.mem]

/-! ## Overlap -/

/-- Required input for overlap gluing. -/
@[expose] public def Drains : Prop :=
  ∀ {wall : Bool} {A : Rig} {K : Set (V 4)}
    {a : Hy ℝ} {P : Hy Problem} {u : Hy (V 4 → State)},
    Basin wall A K → Tiny a →
    Ev (∀ p ∈ K, ∀ᶠ q in 𝓝[(drum wall a).tube] (A.cast a p), P.Sol (drum wall a) u q) →
    (∀ p : Hy (V 4), Ev (p ∈ K) → Near (𝓝 1) (P.cof u (A.cast a p))) →
    Ev (Drained (drum wall a) (P.lor u) (A.cast a '' K))

lemma agree_unique [Propagation] (hd : Drains)
    {L M : Set (V 4)} (hL : K ⊆ L) (hM : K ⊆ M)
    (b : Basin wall A K) (t : Tiny a) (speed : Ev (P.α = 1))
    (hv : Repair wall A L smooth k G a P w u₀ v)
    (hz : Repair wall A M smooth k G a P w u₀ z)
    (hp : Ev (p ∈ K)) :
    Ev (v =ᶠ[𝓝[(drum wall a).tube] (A.cast a p)] z) := by
  have dr := hd b t (hv.sol.mono (fun h y hy => h y (hL hy)))
    (fun p hp => hv.flat p (hp.mono (fun hm => hL hm)))
  filter_upwards [dr, speed, hv.sol, hz.sol, hv.seam, hz.seam, hp]
    with _ d s sv sz ev ez hp
  refine Propagation.unique s d.toEmpty ?_ ?_ (by simp) _ (mem_image_of_mem _ hp)
  · rintro _ ⟨y, hy, rfl⟩
    exact (sv y (hL hy)).and (sz y (hM hy))
  · rintro x ⟨y, hy, hx⟩
    have ht : A.T y = 0 := congrFun hx 0
    have e := (ev y (hL hy) ht).trans (ez y (hM hy) ht).symm
    rw [hx] at e
    exact ((drum wall a).tendsto_tx 0 x).eventually e

lemma assemble [Propagation] (c : Calculus) (hd : Drains)
    (b : Basin wall A K) (t : Tiny a) (speed : Ev (P.α = 1))
    (hv : Repair wall A (patch A K false) smooth k (rate σ) a P w u₀ v)
    (hz : Repair wall A (patch A K true) smooth k (rate σ) a P w u₀ z) :
    Repair wall A K smooth k (rate σ) a P w u₀ (glue v z) := by
  refine (repair_iff b.toRegion t).mpr fun p hp => ?_
  have lf := (repair_iff (patch_basin b false).toRegion t).mp hv p
  have rt := (repair_iff (patch_basin b true).toRegion t).mp hz p
  have hh := b.halo hp
  have s := hh.source b.toRegion t
  rcases ev_or.mp (hp.mono (fun hp => coverage hp A)) with hl | h
  · refine (lf (hl.mono (fun h => h.1))).of_near c s ?_
    filter_upwards [s, hl] with _ s hl
    exact glue_left s.target.pos (by rw [latitude, s.angle_cast]; exact hl.2)
  rcases ev_or.mp h with hr | ho
  · refine (rt (hr.mono (fun h => h.1))).of_near c s ?_
    filter_upwards [s, hr] with _ s hr
    exact glue_right s.target.pos (by rw [latitude, s.angle_cast]; exact hr.2)
  · exact At.both c b.toRegion t hh (lf (ho.mono (fun h => h.1))) (rt (ho.mono (fun h => h.2)))
      (agree_unique hd inter_subset_left inter_subset_right (patch_overlap b) t speed hv hz ho)

public theorem solve [TransformAPI] [Propagation] [WP] (c : Calculus) (hd : Drains)
    (h : Trial wall A K smooth (price k) G a P w u₀) :
    ∃ u : Hy (V 4 → State), Repair wall A K smooth k G a P w u₀ u := by
  obtain ⟨σ, pos, gs, hn⟩ := h.normalize
  have cap (b : Bool) :
      Cap.Single wall b A (patch A K b) smooth k σ a P w u₀ :=
    ⟨hn.restrict inter_subset_left (patch_basin h.basin b), patch_cap h.basin b, pos⟩
  obtain ⟨_, hv⟩ := (cap false).solve c
  obtain ⟨_, hz⟩ := (cap true).solve c
  exact ⟨_, (assemble c hd h.basin h.tiny h.speed hv hz).denormalize h.tolerance gs⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch
