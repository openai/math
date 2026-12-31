module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.ResponseSwitch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.Analysis.AsymptoticField.Piola

/-!
# Getting an actual scan

## Coverage geometry

From CW shape to our material motion. Lengths of derivative
images are the same, in sharp norm; we also have small discrepancies.
Hence non-resonance for the scans, and broad backgrounds.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField StableCascade TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale] [p : Params]

open RotatingShear

variable [FarApart] [Capacity]

namespace Reel

variable {c} (r : Reel c) {t : 𝓡} {x : AsymptoticVector3}

lemma sep (ht : t ∈ times) :
    Skin a.domain raysWide (fun x => r.F t x - c.X t x) (V (-0.91)) :=
  ((r.ok.wide ht).sub ((r.warp.wide ht).restrict domain_deck)).charge
    domain_roomy (r.close _ ht)

lemma A_sep (ht : t ∈ times) :
    Skin a.domain raysWide (fun x => r.A t x - jac c.X t x) (V (-0.9)) := by
  refine (((r.sep ht).jac a.isOpen_domain (Real.exp_pos _) Subset.rfl).congr
    a.isOpen_domain (fun _ hx => ?_)).mono (by trop [])
  exact (jacobianWithin_sub (r.ok.regAt ht hx).diff
    (r.warp.regAt ht (domain_deck hx)).diff).symm

lemma length (ht : t ∈ times) (hx : x ∈ a.domain) (v) :
    ‖r.A t x *ᵥ v‖ = ‖jac c.X t x *ᵥ v‖ := by
  have k := norm_le_mulVec (by rw [r.ok.det ht hx, norm_one])
    ((r.ok.jac_skin ht).norm hx) v
  rw [show jac c.X t x = r.A t x - (r.A t x - jac c.X t x) from
    (sub_sub_cancel ..).symm, Matrix.sub_mulVec]
  trop [k, (r.A_sep ht).norm hx]

omit p [FarApart] [Capacity] in
private lemma columns {A : AsymptoticMatrix3} {b}
    (h : ∀ v, ‖v‖ ≤ 1 → ‖A *ᵥ v‖ ≤ b) : ‖A‖ ≤ b := by
  rw [Matrix.norm_le_iff ((norm_nonneg _).trans (h 0 (by simp)))]
  intro i j
  have e := h (asymptoticUnitVec j) (norm_asymptoticUnitVec _).le
  rw [asymptoticUnitVec, Matrix.mulVec_single_one] at e
  exact (norm_le_pi_norm (Matrix.col A j) i).trans e

/-- Frame comparison. -/
lemma skew (ht : t ∈ times) (hx : x ∈ a.domain) (v) :
    ‖r.A t x *ᵥ v‖ ≤ toll t * ‖c.D t *ᵥ v‖ ∧
    ‖c.D t *ᵥ v‖ ≤ toll t ^ 2 * ‖r.A t x *ᵥ v‖ := by
  rw [A, r.ok.factor ht, ← Matrix.mulVec_mulVec]
  have b := (r.ok.shape ht).norm hx
  exact ⟨norm_mulVec_le_of_le b le_rfl,
    norm_le_mulVec (by rw [r.ok.det_frame ht hx, norm_one]) b _⟩

lemma skew_flat (ht : t ∈ times) (hx : x ∈ a.domain) {v : AsymptoticVector3}
    (hv : ‖v‖ ≤ 1) (hn : v 1 = 0) : ‖r.A t x *ᵥ v‖ ≤ toll t := by
  refine (r.skew ht hx v).1.trans (mul_le_of_le_one_right (by trop []) ?_)
  have j i := (norm_le_pi_norm v i).trans hv
  rw [Script.D, diagonal_act, hn, mul_zero, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> simp
  · trop [j 0, r.script.k_one ht]
  · exact j 2

lemma broad_k (ht : t ∈ times) (hx : x ∈ a.domain)
    (hk : toll t ^ 3 ≤ ‖c.k t‖) {v : AsymptoticVector3}
    (hv : ‖v‖ ≤ 1) (hn : v 1 = 1) :
    ‖r.A t x‖ ≤ ‖r.A t x *ᵥ v‖ := by
  have j := (norm_le_pi_norm _ 1).trans (r.skew ht hx v).2
  rw [Script.D, diagonal_act, hn, mul_one] at j
  change ‖c.k t‖ ≤ _ at j
  apply columns
  intro w hw
  have h := (norm_le_pi_norm w 1).trans hw
  have b := r.skew_flat ht hx (v := w - w 1 • v) (by trop [hv, h, hw]) (by simp [hn])
  rw [← sub_add_cancel w (w 1 • v), Matrix.mulVec_add, Matrix.mulVec_smul]
  trop [b, h, hk, j]

include r in
private lemma echo (ht : t ∈ Shear.window) {G : Field}
    (he : EqOn (c.chart t) (G t) (TwoRegionControl.aperture c.base.Q))
    (hx : x ∈ a.domain) :
    jac c.X t x = Stage.conj (jac G t (axesᵀ *ᵥ x)) := by
  have h := domain_deck hx
  rw [jac, Script.X, jacobianWithin_move (r.script.chart_regularAt (shear_window_times ht) h),
    jacobianWithin_congr (Filter.mem_of_superset
      ((TwoRegionControl.isOpen_aperture _).mem_nhds (r.script.slot h)) he)]
  rfl

private lemma echo_length (ht : t ∈ Shear.window) {G : Field}
    (he : EqOn (c.chart t) (G t) (TwoRegionControl.aperture c.base.Q))
    (hx : x ∈ a.domain) (v) :
    ‖r.A t x *ᵥ v‖ = ‖jac G t (axesᵀ *ᵥ x) *ᵥ axesᵀ *ᵥ v‖ := by
  rw [r.length (shear_window_times ht) hx, r.echo ht he hx, Stage.conj,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, norm_axes_mulVec]

lemma broad (ht : t ∈ Shear.window) (hx : x ∈ a.domain) {v : AsymptoticVector3}
    (hv : ‖v‖ ≤ 1) (hn : v 1 = 1) :
    ‖r.A t x‖ ≤ ‖r.A t x *ᵥ v‖ := by
  obtain ⟨G, g, e⟩ := r.script.sweep.shear
  have b := g.broad t ht _ (r.script.tube (domain_deck hx)) (axesᵀ *ᵥ v)
    (by simpa) (by rw [axesT_form, hn]; rfl)
  refine columns fun w hw => ?_
  rw [r.echo_length ht (e t ht) hx, r.echo_length ht (e t ht) hx, jac, b]
  exact (norm_mulVec_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa))

private lemma avoid_swath (ht : t ∈ Shear.window) (hx : x ∈ a.domain) {u}
    (hl : Shear.gap u TwoRegionControl.tTurn)
      (hr : Shear.gap u TwoRegionControl.tReset) (h : Shear.gap u t) :
    ‖r.A t x *ᵥ asymptoticUnitVec 2‖ ≤ exp (-0.1 * a.ω) * ‖r.A t x *ᵥ ![-Shear.base u, 1, 0]‖ := by
  obtain ⟨G, g, e⟩ := r.script.sweep.shear
  rw [r.echo_length ht (e t ht) hx, r.echo_length ht (e t ht) hx,
    show axesᵀ *ᵥ asymptoticUnitVec 2 = -asymptoticUnitVec 1 by
      rw [axesT_form]; ext i; fin_cases i <;> simp [asymptoticUnitVec],
    Matrix.mulVec_neg, norm_neg,
    show axesᵀ *ᵥ ![-Shear.base u, 1, 0] = ![-Shear.base u, 0, 1] by
      rw [axesT_form]; simp]
  exact g.avoid t ht u hl hr h _ (r.script.tube (domain_deck hx))

private lemma avoid_flat (ht : t ∈ times) (hx : x ∈ a.domain) (hh : t ∉ swath)
    {b : 𝓡} (hb : TwoRegionControl.e 195 ≤ ‖b‖) :
    ‖r.A t x *ᵥ asymptoticUnitVec 2‖ ≤ exp (-0.1 * a.ω) * ‖r.A t x *ᵥ ![-b, 1, 0]‖ := by
  have f := r.skew_flat ht hx (v := asymptoticUnitVec 2)
    (norm_asymptoticUnitVec _).le (by simp [asymptoticUnitVec])
  have j := (r.skew ht hx ![-b, 1, 0]).2
  rw [Script.D, diagonal_act] at j
  have g : toll t = TwoRegionControl.e 201 := ite_eq_right hh
  have s := (norm_le_pi_norm _ (0 : Fin 3)).trans j
  have n := (norm_le_pi_norm _ (1 : Fin 3)).trans j
  change ‖(c.k t)⁻¹ * -b‖ ≤ _ at s
  change ‖c.k t * 1‖ ≤ _ at n
  trop [g, f, s, n, hb, r.script.k_one ht]

omit [Capacity] in
private lemma gap {s i u} (hu : u ∈ (win s i).core) (ht : t ∉ (win s i).span) :
    Shear.gap u t := by
  unfold Shear.gap
  rw [norm_sub_rev, show (-0.9 : ℝ) = -9/10 by norm_num]
  exact Window.core_gap hu fun h => ht h.1

lemma avoid (s : Stops) (i : Bool) (hx : x ∈ a.domain) {u}
    (hu : u ∈ (win s i).core) (ht : t ∈ times \ (win s i).span) :
    ‖r.A t x *ᵥ asymptoticUnitVec 2‖ ≤ exp (-0.1 * a.ω) * ‖r.A t x *ᵥ ![-Shear.base u, 1, 0]‖ := by
  have ht0 : (0.00001 : 𝓡) ≤ start -
    TwoRegionControl.tTurn := by norm_num [start, TwoRegionControl.tTurn]
  by_cases h : t ∈ swath
  · refine r.avoid_swath ⟨h.1.le, h.2.le⟩ hx (gap hu ?_) (gap hu ?_) (gap hu ht.2)
    · rw [span]
      exact fun w => (sub_nonpos.mpr w.1).not_gt (lt_of_lt_of_le (by norm_num) ht0)
    · rw [span]
      have k : full < TwoRegionControl.tReset := sub_lt_self _ (inv_pos.mpr (cpowN_pos _))
      exact fun w => k.not_ge (w.2.trans (s.stop_le i))
  apply r.avoid_flat ht.1 hx h
  have j := hu.1
  rw [span] at j
  have g := gap_lower (ht0.trans (sub_le_sub j.1 le_rfl))
  unfold Shear.base
  trop [g]

end Reel

namespace Session

variable {c} (r : Session c) (i : Bool) {t : 𝓡} {x : AsymptoticVector3}

/-- Setting up the band argument. -/
lemma initial (ht : t ∈ (win c.stops i).span) (hx : x ∈ a.domain) :
    ‖r.F t x - center - r.stage.M t *ᵥ x‖ ≤ (TwoRegionControl.e 191)⁻¹ ∧
    ‖r.A t x - r.stage.M t‖ ≤ (TwoRegionControl.e 191)⁻¹ := by
  obtain ⟨G, g, e⟩ := r.script.sweep.shear
  have hs := buffer_scan _ _ (span_buffer _ _ ht)
  have h := scan_window hs
  have he := e t h
  let v := axesᵀ *ᵥ x
  have hv : v ∈ Shear.tube := r.script.tube (domain_deck hx)
  have hv' := r.script.slot (domain_deck hx)
  have j := g.close t hs v hv
  have et : r.stage.M t = Stage.conj (Shear.basis c.base.pilot t) := by
    rw [← r.pilot]; exact (r.stage.conj_basis _).symm
  have ht' := span_times _ _ ht
  constructor
  · have k : ‖c.X t x - center - r.stage.M t *ᵥ x‖ ≤ (TwoRegionControl.e 190)⁻¹ := by
      rw [Script.X, move, loc, he hv', add_sub_cancel_left, et, Stage.conj,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_sub, norm_axes_mulVec]
      exact j.norm
    rw [← sub_add_cancel (r.F t x) (c.X t x), add_sub_assoc, add_sub_assoc]
    trop [r.close _ ht' _ hx, k]
  · have k : ‖jac c.X t x - r.stage.M t‖ ≤ (TwoRegionControl.e 191)⁻¹ := by
      let M := Shear.basis c.base.pilot t
      have b := (j.cjac (by trop []) (fun _ w => mem_closedBall_zero_iff.mp w)).norm
      have l : RegularAt (fun y => M *ᵥ y) v := (RegularAt.const M).mulVec .id
      have d := jacobianWithin_sub (g.jet _ h _ hv).reg.diff l.diff
      rw [jacobianWithin_mulVec_id] at d
      change ‖jacobianWithin univ (G t - fun y => M *ᵥ y) v‖ ≤ _ at b
      rw [d] at b
      rw [r.echo h he hx, et, Stage.conj, Stage.conj, ← sub_mul, ← mul_sub]
      change ‖axes * (jacobianWithin univ (G t) v - M) * axesᵀ‖ ≤ _
      trop [b]
    rw [← sub_add_sub_cancel _ (jac c.X t x)]
    trop [(r.A_sep ht').norm hx, k]

/-!
## The actual scan

Bandwidth of the deformation through the test windows.
Undoing the ideal rotating shear, we bootstrap by Picard through
the band algebra: substitution along small band offsets, and integration
on the span. Do this first for the position and then Jacobian.
We can take the actual (smooth) residual velocity in this argument,
since we already absorbed its nongood part through band discount.

We get the CF windows of observation, kinematics, and spatial jitter
estimates.
-/

open Function

local notation "W" => win c.stops i

/-- Position discrepancy in the moving basis. -/
private def pErr (x : AsymptoticVector3) (t) :=
  r.stage.N t *ᵥ (r.F t x - center) - x

private def liftPos (x : AsymptoticVector3) (t) (y : AsymptoticVector3) :=
  center + r.stage.M t *ᵥ (x + y)

private lemma lift_p (x t) : r.liftPos x t (r.pErr x t) = r.F t x := by
  rw [liftPos, pErr, add_sub_cancel, Matrix.mulVec_mulVec, r.stage.MN,
    Matrix.one_mulVec, add_sub_cancel]

private lemma lift_band (hx : x ∈ a.domain) {g} (h : Band W g (TwoRegionControl.e 192)⁻¹) :
    Band W (fun t => r.liftPos x t (g t) - center) (TwoRegionControl.wi 0.01) := by
  simp only [liftPos, add_sub_cancel_left, Matrix.mulVec_add]
  exact ((r.stage.label_band _ i hx).add ((r.stage.M_band _ i).mulVec h)).mono (by trop [])

private lemma p_band (hx : x ∈ a.domain) : Band W (r.pErr x) (TwoRegionControl.e 192)⁻¹ := by
  have n := r.stage.N_band c.stops i
  refine Band.picard (fun t y => r.stage.N t *ᵥ r.residual t (r.liftPos x t y))
    (q := (TwoRegionControl.e 192)⁻¹)
    ?_ ?_ ?_ ?_ (by trop []) (by trop []) ?_
  · exact (r.stage.regular_N.mulVec ((regular_time r.reg x).sub (.const _))).sub (.const _)
  · intro t ht
    have b := norm_mulVec_le (r.stage.N t) (r.F t x - center - r.stage.M t *ᵥ x)
    conv_lhs at b => rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, r.stage.NM, Matrix.one_mulVec]
    exact b.trans (by trop [(r.initial i ht hx).1, n.norm t ht])
  · intro t ht
    rw [r.lift_p]
    have h := r.d_F (span_times _ _ ht) hx
    refine (((r.stage.d_N ht).mulVec (h.sub (.const _))).sub (.const _)).eqn.trans ?_
    rw [sub_zero, sub_zero, Matrix.neg_mulVec, residual,
      Matrix.mulVec_sub (r.stage.N t), Matrix.mulVec_mulVec]
    abel
  · intro g hg
    exact (n.mulVec (r.residual_band (r.lift_band i hx hg))).mono (by trop [])
  · intro t ht y hy
    have a : r.liftPos x t (r.pErr x t) ∈ zone := by
      rw [r.lift_p]
      exact r.ok.in_zone (span_times _ _ ht) hx
    have b : r.liftPos x t y ∈ zone :=
      zone_of_small (y := fun u => r.liftPos x u y) (r.lift_band i hx ((Band.const y).mono hy)) ht
    have l := r.residual_lip ht a b
    have e : r.liftPos x t (r.pErr x t) - r.liftPos x t y = r.stage.M t *ᵥ (r.pErr x t - y) := by
      rw [liftPos, liftPos, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, add_sub_add_left_eq_sub]
    rw [e] at l
    rw [← Matrix.mulVec_sub]
    trop [l, n.norm t ht, (r.stage.M_band _ i).norm t ht]

lemma F_error (hx : x ∈ a.domain) :
    Band W (fun t => r.F t x - center - r.stage.M t *ᵥ x) (TwoRegionControl.e 193)⁻¹ := by
  refine (((r.stage.M_band _ i).mulVec (r.p_band i hx)).congr
    (fun t _ => ?_)).mono (by trop [])
  rw [pErr, Matrix.mulVec_sub, Matrix.mulVec_mulVec, r.stage.MN, Matrix.one_mulVec]

lemma B_error (hx : x ∈ a.domain) :
    Band W (fun t => r.B t x - r.stage.D t) (TwoRegionControl.e 186)⁻¹ := by
  have b := r.lift_band i hx (r.p_band i hx)
  simp only [lift_p] at b
  exact r.gradient_band b

private def err (x : AsymptoticVector3) (t) := r.stage.N t * r.A t x - 1

private lemma err_band (hx : x ∈ a.domain) :
    Band W (r.err x) (TwoRegionControl.e 192)⁻¹ := by
  have n := r.stage.N_band c.stops i
  let L (t) := r.stage.N t * (r.B t x - r.stage.D t) * r.stage.M t
  have l : Band W L (TwoRegionControl.e 192)⁻¹ :=
    ((n.matMul (r.B_error i hx)).matMul (r.stage.M_band _ i)).mono (by trop [])
  refine Band.picard (fun t y => L t * (y + 1)) (q := (TwoRegionControl.e 192)⁻¹)
    ?_ ?_ ?_ ?_ (by trop []) (by trop []) ?_
  · exact (r.stage.regular_N.matMul (regular_time r.regular_A x)).sub (.const _)
  · intro t ht
    rw [err, ← r.stage.NM t, ← mul_sub]
    trop [(r.initial i ht hx).2, n.norm t ht]
  · intro t ht
    have h := r.d_A (span_times _ _ ht) hx
    refine (((r.stage.d_N ht).matMul h).sub (.const _)).eqn.trans ?_
    unfold L
    rw [sub_zero, neg_mul, err, sub_add_cancel, mul_assoc _ (r.stage.M t),
      ← mul_assoc (r.stage.M t), r.stage.MN, one_mul, mul_sub, sub_mul,
      ← mul_assoc _ (r.B t x)]
    abel
  · intro g hg
    exact (l.matMul (hg.add (.const _))).mono (by trop [])
  · intro t ht y _
    rw [← mul_sub, add_sub_add_right_eq_sub]
    trop [l.norm t ht]

lemma A_error (hx : x ∈ a.domain) :
    Band W (fun t => r.A t x - r.stage.M t) (TwoRegionControl.e 193)⁻¹ := by
  refine (((r.stage.M_band _ i).matMul (r.err_band i hx)).congr
    (fun t _ => ?_)).mono (by trop [])
  rw [err, mul_sub, ← mul_assoc, r.stage.MN, one_mul, mul_one]

lemma B_band (hx : x ∈ a.domain) :
    Band W (fun t => r.B t x) (TwoRegionControl.e 195) :=
  (r.B_error i hx).rejoin (r.stage.D_band _ i) (by trop [])

lemma A_band (hx : x ∈ a.domain) :
    Band W (fun t => r.A t x) (TwoRegionControl.e 195) :=
  (r.A_error i hx).rejoin (r.stage.M_band _ i) (by trop [])

lemma A'_band (hx : x ∈ a.domain) :
    Band W (fun t => A' r.motion t x) (exp a.d) :=
  (((r.B_band i hx).matMul (r.A_band i hx)).congr
    (fun _ ht => r.A'_eq (span_times _ _ ht) hx)).mono (by trop [])

open scoped MatRules in
lemma A'_error {t} (ht : t ∈ (W).span) (hx : x ∈ a.domain) :
    ‖A' r.motion t x - r.stage.D t * r.stage.M t‖ ≤ (TwoRegionControl.e 194)⁻¹ := by
  rw [r.A'_eq (span_times _ _ ht) hx]
  trop [(r.B_band i hx).norm t ht, (r.A_error i hx).norm t ht, (r.B_error i hx).norm t ht,
    (r.stage.M_band _ i).norm t ht]

/-! ## Removing the scan shear -/

private def U (x : AsymptoticVector3) (t) := r.A t x * shear (-Shear.base t)

private lemma U_error (hx : x ∈ a.domain) :
    Band W (fun t => r.U x t - r.stage.R t) (exp (-5 * a.ω)) := by
  have e := (r.A_error i hx).matMul (Stage.shear_band (Stage.slow_base _ i).band.neg)
  have k := (r.stage.R_band c.stops i).matMul
    ((r.stage.slow_detune _ i).band.smul (.const (shear 1 - 1)))
  refine ((e.add k).congr (fun t _ => ?_)).mono (by trop [Angle.norm_delta])
  rw [U, sub_mul, Stage.M, mul_assoc, Angle.shear_mul, r.stage.b_eq]
  rw [add_right_comm _ _ (-(Shear.base t)), add_neg_cancel, zero_add,
    Angle.shear_line (r.stage.detune t), mul_add, mul_one]
  abel

private lemma U_band (hx : x ∈ a.domain) : Band W (r.U x) 1 :=
  (r.U_error i hx).rejoin (r.stage.R_band _ i) (by trop [])

lemma metric (hx : x ∈ a.domain) :
    Band W (fun t => reduced (Shear.base t) ((r.A t x)ᵀ * r.A t x) - 1) (exp (-a.ω)) := by
  have e := r.U_error i hx
  refine (((e.transpose.matMul (r.U_band i hx)).add
    ((r.stage.R_band _ i).transpose.matMul e)).congr
    (fun t _ => ?_)).mono (by trop [])
  rw [Matrix.transpose_sub, sub_mul, mul_sub, r.stage.ortho_R, sub_add_sub_cancel,
    U, reduced, Matrix.transpose_mul]
  simp only [mul_assoc]

omit [FarApart] [Capacity] in
private lemma signal (u : Stage) (t) :
    (u.R t)ᵀ * u.D t * u.R t = (u.speed t / 2) • Stage.clasp := by
  rw [Stage.D, ← mul_assoc, ← mul_assoc, u.ortho_R, one_mul, mul_assoc, u.ortho_R, mul_one]

open scoped MatRules in
lemma rate_entry (hx : x ∈ a.domain) {t} (ht : t ∈ (W).span) :
    TwoRegionControl.e 195 ≤ ‖reduced (Shear.base t) ((r.A t x)ᵀ * A' r.motion t x) 0 1‖ := by
  rw [show reduced (Shear.base t) ((r.A t x)ᵀ * A' r.motion t x) =
        (r.U x t)ᵀ * r.B t x * r.U x t by
    rw [r.A'_eq (span_times _ _ ht) hx, U, reduced, Matrix.transpose_mul]
    simp only [mul_assoc]]
  have f : ‖(r.U x t)ᵀ * r.B t x * r.U x t - (r.stage.speed t / 2) • Stage.clasp‖ ≤ 1 := by
    rw [← signal]
    trop [(r.U_error i hx).norm t ht, (r.U_band i hx).norm t ht,
      (r.B_band i hx).norm t ht, (r.B_error i hx).norm t ht,
      (r.stage.R_band _ i).norm t ht, (r.stage.D_band _ i).norm t ht]
  have g := (Matrix.norm_le_iff zero_le_one).mp f 0 1
  rw [Matrix.sub_apply, Matrix.smul_apply, show Stage.clasp 0 1 = 1 by rfl,
    smul_eq_mul, mul_one] at g
  rw [← sub_add_cancel (((r.U x t)ᵀ * r.B t x * r.U x t) 0 1) (r.stage.speed t / 2)]
  trop [r.stage.norm_speed t, g]

lemma scan : ScanHyp a r.motion W (-(TwoRegionControl.ω * TwoRegionControl.tTurn)) := by
  have e t : (W).s (-(TwoRegionControl.ω * TwoRegionControl.tTurn)) t = Shear.base t := by
    rw [Window.s, Shear.base, mul_sub]
    rfl
  refine ⟨?_, fun x hx => ?_, fun x hx t ht => ?_, fun x hx u hu t ht => ?_⟩
  · change _ ≤ TwoRegionControl.e 195
    trop [times_norm turn_mem_times]
  · simp only [e]
    exact r.metric i (a.core_subset_domain hx)
  · rw [e]
    exact r.rate_entry i (a.core_subset_domain hx) ht
  · rw [e, show -(W).ω / 10 = -0.1 * a.ω by change -a.ω / 10 = _; ring]
    exact r.avoid c.stops i (a.core_subset_domain hx) hu ht

lemma window_ok : WindowHyp a r.motion W c.r :=
  r.window i ⟨_, r.scan i⟩ fun _ hx =>
    let h := a.core_subset_domain hx
    ⟨(r.A_band i h).mono (by trop []), r.A'_band i h⟩

lemma kin : Decode.Kinematics a r.motion W (r.fields r.box.H) :=
  r.kinematics i r.box.regular_H (r.approx i)
    (fun _ hx => (r.B_band i (a.core_subset_domain hx)).mono (by trop []))

/-- Jitter in rotating coordinates at scaled flat labels. -/
lemma jitter {x : AsymptoticVector3} (hx : ‖x‖ ≤ 1) (hn : x 1 = 0) :
    Band W (fun t => (Decode.width a)⁻¹ •
      ((r.stage.R t)ᵀ *ᵥ (r.F t (Decode.width a • x) - center)) - x)
        (exp (-a.ω)) := by
  let w := Decode.width a
  have nw : ‖w‖ = exp (-2 * a.w) := norm_cpowN _
  have hw : w ≠ 0 := (cpowN_pos _).ne'
  have h : w • x ∈ a.domain :=
    ⟨by trop [hx, nw], by simp [hn, Real.exp_nonneg]⟩
  have b := ((r.stage.R_band _ i).transpose.mulVec (r.F_error i h)).smul_const w⁻¹
  refine (b.congr (fun t _ => ?_)).mono (by trop [nw])
  rw [Matrix.mulVec_sub _ (_ - center), Matrix.mulVec_mulVec, Stage.M, ← mul_assoc,
    r.stage.ortho_R, one_mul, smul_sub, Matrix.mulVec_smul, inv_smul_smul₀ hw,
    Angle.shear_action, hn, Pi.single_zero, smul_zero, add_zero]

lemma lit (dwell : MaterialKernel.Illuminates a r.motion)
    (pilot : ∃ p, Decode.PilotOK a r.motion (win c.stops) c.r p)
    {ε : ℝ} (small : ‖r.h‖ ≤ min ε (V (-100)))
    {l} (mir : ∃ ψ, Mirrors ε r.motion l ψ) :
    ∃ g, Works c l ε g := by
  obtain ⟨p, hp⟩ := pilot
  exact ⟨⟨r.motion, r.fields r.box.H, p, r.stage.R, r.h⟩, {
    controls := r.controls
    mirror := mir
    dwell := dwell
    window := r.window_ok
    kinematics := r.kin
    pilot := hp
    rotation := r.stage.R_band _
    orthogonal := fun t => mul_eq_one_comm.mp (r.stage.ortho_R t)
    jitter := fun i _ => r.jitter i
    h_pos := r.vel.fine.1
    h_bound := small
    offsets := fun _ ht _ hx => r.ok.in_zone ht hx
    model := fun i t ht => by
      filter_upwards [r.screen i t ht] with s hs x hx
      change r.box.H s _ = _
      rw [hs (loc_zone hx), wind, out_loc]
    variation := fun _ ht _ hx => r.variation.link_loc ht hx
  }⟩

end Session
end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
