module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar
public import OAI.Analysis.AsymptoticField.Regular
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.OpenImage

/-!
# Geometry of the rail collar

We get *expansive* charts at scale one, by tightness of the basis,
and we cover the open unit ball around each point of the collar
by using these charts at enlarged widths.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.EmissionCurve

open Analysis.AsymptoticField Gap Set Filter Metric
open scoped Matrix FastCol Topology

namespace Track
variable [Scale] [Params] [EmissionCurve] [Props]

public theorem pReg : Regular pos := regular_r.prod regular_z
public theorem nReg : Regular nu := regular_nr.prod regular_nz

public theorem pJet (x) : JetBound cap pos x span :=
  ((jet_r x).prod (jet_z x)).mono (max_le (r_le _) le_rfl)

public theorem nJet (x) : JetBound cap nu x 1 :=
  ((jet_nr x).prod (jet_nz x)).mono (max_self _).le

public theorem reg : Regular chart := by
  have v (i : Fin 3) : Regular (fun y : AsymptoticVector3 => y i) := RegularOn.id.apply i
  have m := (pReg.after (v 0)).add ((v 2).smul (nReg.after (v 0)))
  have a := (v 1).wave
  apply RegularOn.pi
  intro i
  fin_cases i
  · exact m.fst.mul a.cre
  · exact m.fst.mul a.cim
  · exact m.snd

public theorem jet (y : AsymptoticVector3) (h : ‖y 2‖ < 1) :
    JetBound (closedBall 0 1) chart y span := by
  have id : PositiveOrderJetBound (closedBall 0 1) (fun x => x) y (closedBall 0 1) :=
    .id (by simp) Subset.rfl
  have v (i) : PositiveOrderJetBound (closedBall 0 1) (fun x => x i) y {d | ‖d‖ ≤ 1} :=
    id.clm (ContinuousLinearMap.proj i)
      fun d hd => (norm_le_pi_norm d i).trans (mem_closedBall_zero_iff.mp hd)
  have vx := (v 0).mono (Q' := cap) (fun _ (hd : ‖_‖ ≤ 1) => hd.trans one_le_span)
  have m := (((pJet _).comp vx).add
    (((v 2).cjet h.le).smul ((nJet _).comp vx))).mono
      (max_le (le_refl span) (by simpa using one_le_span))
  have a := (cjet_wave _).comp (v 1)
  apply JetBound.pi span_pos'.le
  intro i
  fin_cases i
  · exact (m.fst.mul a.cre).mono (mul_one _).le
  · exact (m.fst.mul a.cim).mono (mul_one _).le
  · exact m.snd

public theorem size (y : AsymptoticVector3) (h : ‖y 2‖ < 1) : ‖chart y‖ ≤ span :=
  (jet y h).norm

omit [Props] [EmissionCurve] in
theorem coupon : closedBall 0 span ⊆ cap :=
  fun _ => mem_closedBall_zero_iff.mp

theorem tight (x) : Tight (nu x) (dirDerivWithin univ 1 pos x) where
  normal := (nJet x).norm
  tangent := by
    simpa only [div_self span_pos'.ne', norm_one, mul_one] using
      (((pJet x).mono_set coupon).dirDerivWithin_ball span_pos' 1).norm
  det := by
    unfold pos
    rw [(jet_r x).reg.cdr.dirDerivWithin_prod (jet_z x).reg.cdr]
    exact norm_g x

variable {x y h k : 𝓡}

theorem sep (hy : ‖y - x‖ < 1) (hk : ‖k‖ < 1) (h) :
    ‖meridian y k - meridian x h‖ = max ‖y - x‖ ‖k - h‖ := by
  have hd := hy.trans_le one_le_span
  refine (tight x).chord ((div_lt_one span_pos').mpr hd) ?_ ?_ h hk
  · rw [← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]
    simpa only [div_self span_pos'.ne', mul_one] using
      short_linear pReg hd (fun _ _ => (pJet _).mono_set coupon)
  · simpa only [div_self span_pos'.ne', mul_one] using
      short_secant nReg hd (fun _ _ => ((nJet _).mono_set coupon).mono one_le_span)

public theorem meridian_height (x h) : ‖meridian x h - pos x‖ ≤ ‖h‖ := by
  rw [meridian, add_sub_cancel_left]
  exact um_smul_right le_rfl (nJet x).norm

theorem tiny (hh : ‖h‖ < 1) (x) : ‖meridian x h - pos x‖ < 1 :=
  (meridian_height x _).trans_lt hh

public theorem radius (hh : ‖h‖ < 1) (x) :
    0 < (meridian x h).1 ∧ ‖(meridian x h).1‖ = ‖r x‖ := by
  exact radius_of_near (r_pos x) (y := meridian x h) (x := pos x)
    ((tiny hh x).trans_le (one_le_r x))

theorem pEq (e : (y - x) / per ∈ cInt) : pos y = pos x :=
  Prod.ext (eq_of_periodic per_pos regular_r.ni periodic_r e)
    (eq_of_periodic per_pos regular_z.ni periodic_z e)

theorem mEq (e : (y - x) / per ∈ cInt) (h) : meridian y h = meridian x h := by
  have n : nu y = nu x := Prod.ext (eq_of_periodic per_pos regular_nr.ni periodic_nr e)
    (eq_of_periodic per_pos regular_nz.ni periodic_nz e)
  rw [meridian, pEq e, n, meridian]

theorem shift (x y : 𝓡) : (y - (x + cbar per (y - x))) / per ∈ cInt := by
  obtain ⟨k, hk, h⟩ := cbar_eq_add per (y - x)
  rw [h, ← add_assoc, add_sub_cancel, sub_add_eq_sub_sub, sub_self,
    zero_sub, neg_div, mul_div_cancel_right₀ _ per_pos.ne']
  exact cInt.neg_mem hk

public theorem chord_cbar (x y : 𝓡) : ‖pos x - pos y‖ = ‖cbar per (x - y)‖ := by
  rw [pEq (shift y x)]
  exact chord _ (abs_cbar_le_half per_pos _)

theorem same (hh : ‖h‖ < 1) (hk : ‖k‖ < 1) (e : meridian y k = meridian x h) :
    (y - x) / per ∈ cInt ∧ k = h := by
  let w := x + cbar per (y - x)
  have hw : (y - w) / per ∈ cInt := shift x y
  have ds : ‖w - x‖ < 1 := by
    rw [show w - x = cbar per (y - x) by exact add_sub_cancel_left .., ← chord_cbar]
    exact um_trans_lt (um_symm_lt (tiny hk _)) (e.symm ▸ tiny hh x)
  rw [mEq hw] at e
  have := (sep ds hk h).ge
  rw [e, sub_self, norm_zero, max_le_iff, norm_le_zero_iff, norm_le_zero_iff,
    sub_eq_zero, sub_eq_zero] at this
  exact ⟨this.1 ▸ hw, this.2⟩

section
variable {a b : AsymptoticVector3}

omit [Params] [Props] in
theorem rev (a) : chart a = MovingLoop.rev (a 1) (meridian (a 0) (a 2)) := rfl

public theorem surface (y : AsymptoticVector3) :
    ‖chart y - chart (coord (label y) 0)‖ ≤ ‖y 2‖ := by
  change ‖MovingLoop.rev (y 1) (meridian (y 0) (y 2)) - MovingLoop.rev (y 1) (meridian (y 0) 0)‖ ≤ _
  rw [MovingLoop.norm_rev_sub, show meridian (y 0) 0 = pos (y 0) by simp [meridian]]
  exact meridian_height ..

/-- Global injectivity modulo periods throughout the enlarged
height zone. Uses the chord law after shifting the label representative. -/
public theorem eq_iff (ha : ‖a 2‖ < 1) (hb : ‖b 2‖ < 1) :
    chart b = chart a ↔ Like per (label b) (label a) ∧ b 2 = a 2 := by
  rw [rev, rev, MovingLoop.rev_eq_iff (radius hb _).1 (radius ha _).1.le]
  constructor
  · rintro ⟨e, ap⟩
    obtain ⟨he, he2⟩ := same ha hb e
    exact ⟨⟨he, ap⟩, he2⟩
  · rintro ⟨⟨hw, ap⟩, hh⟩
    rw [hh, mEq (x := a 0) (y := b 0) hw]
    exact ⟨rfl, ap⟩

omit [Params] [EmissionCurve] [Props] in
theorem small (ha : ‖a 2‖ < 1) (hd : ‖b - a‖ < 1) : ‖b 2‖ < 1 := by
  exact um_pass_lt ((norm_le_pi_norm (b - a) 2).trans_lt hd) ha

theorem metric (ha : ‖a 2‖ < 1) (hd : ‖b - a‖ < 1) :
    ‖chart b - chart a‖ = tariff 1 ‖r (a 0)‖ (b - a) := by
  have hb := small ha hd
  have hi (i) : ‖b i - a i‖ < 1 := (norm_le_pi_norm (b - a) i).trans_lt hd
  rw [rev, rev, rev_chord (radius ha _).1.le (radius hb _).1.le (hi 1),
    sep (hi 0) hb, (radius ha _).2, tariff, one_mul]
  rfl

theorem rate (ha : ‖a 2‖ < 1) (v) :
    ‖fderiv 𝓡 chart a v‖ = tariff 1 ‖r (a 0)‖ v := by
  refine rate_of_chord (differentiableOn_univ.mp reg.diff _) ?_ v
  filter_upwards [ball_mem_nhds a zero_lt_one] with b hb
  exact metric ha (by simpa only [mem_ball, dist_eq_norm] using hb)

public theorem bij (ha : ‖a 2‖ < 1) : Function.Bijective (fderiv 𝓡 chart a) :=
  bijective_of_rate zero_lt_one (zero_lt_one.trans_le (one_le_r _)) (rate ha)

theorem expand (x) (v) : ‖v‖ ≤ tariff 1 ‖r x‖ v := by
  rw [tariff, one_mul, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · exact le_max_of_le_left (le_max_left ..)
  · exact le_max_of_le_right (le_mul_of_one_le_left (norm_nonneg _) (one_le_r x))
  · exact le_max_of_le_left (le_max_right ..)

open scoped Matrix.Norms.Elementwise in
public theorem det (a : AsymptoticVector3) (ha : ‖a 2‖ < 1) :
    1 ≤ ‖(jacobianWithin univ chart a).det‖ := by
  let A := jacobianWithin univ chart a
  have h (v) : ‖v‖ ≤ 1 * ‖A *ᵥ v‖ := by
    rw [one_mul, jacobianWithin_mulVec, dirDerivWithin_univ, rate ha]
    exact expand ..
  have bd : ‖A⁻¹.det‖ ≤ 1 :=
    (norm_det_le _).trans (pow_le_one₀ (norm_nonneg _) (inv_of_norm_lower h zero_le_one))
  simpa only [← norm_mul, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ (unit_of_norm_lower h),
    Matrix.det_one, norm_one] using mul_le_of_le_one_right (norm_nonneg A.det) bd

/-- Coverage in the enlarged zone: expansion on short chords plus
open mapping gives a local inverse throughout the unit ball. -/
public theorem cover (ha : ‖a 2‖ < 1) (b : AsymptoticVector3) (hx : ‖chart a - b‖ < 1) :
    ∃ z, chart z = b ∧ ‖z - a‖ ≤ ‖chart a - b‖ := by
  obtain ⟨d, hx, hd⟩ := exists_between hx
  obtain ⟨K, hk, inc, sub⟩ := exists_kSet_between_balls a hd
  have sm {z} (hz : z ∈ K) : ‖z - a‖ < 1 := by rw [← dist_eq_norm]; exact sub hz
  have near {z} (hz : z ∈ K) (he : ‖chart z - b‖ ≤ ‖chart a - b‖) :
      ‖z - a‖ ≤ ‖chart a - b‖ := by
    refine (expand (a 0) _).trans ?_
    rw [← metric ha (sm hz)]
    exact um_trans' he le_rfl
  have ak := inc (mem_closedBall_self ((norm_nonneg _).trans hx.le))
  have : b ∈ chart '' K := by
    refine hk.surj_near (reg.ni.mono (subset_univ K)) ak fun z hz he =>
      ⟨?_, differentiableOn_univ.mp reg.diff z, bij (small ha (sm hz))⟩
    have : dist z a < d := by rw [dist_eq_norm]; exact (near hz he).trans_lt hx
    exact mem_of_superset (closedBall_mem_nhds_of_mem this) inc
  obtain ⟨z, hz, rfl⟩ := this
  exact ⟨z, rfl, near hz (by simp)⟩

theorem core (hx : ‖x‖ ≤ neck) : ‖r x - 1‖ < 1 :=
  (neck_r hx).norm.trans_lt
    (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) (by norm_num)))

public theorem chart_size {y : AsymptoticVector3} (hy : ‖y 2‖ < 1) :
    ‖chart y‖ = max 1 ‖cbar per (y 0)‖ := by
  have o : ‖pos 0‖ = 1 := by
    simp [pos, Prod.norm_def, z_zero, um_eq_one (core (by simp; positivity) : ‖r 0 - 1‖ < 1)]
  have h : 1 ≤ ‖pos (y 0)‖ := (one_le_r (y 0)).trans (norm_fst_le (pos (y 0)))
  rw [rev, rev_norm, um_eq_of_near ((tiny hy _).trans_le h)]
  have d : ‖pos (y 0) - (pos (y 0) - pos 0)‖ ≤ 1 := by rw [sub_sub_cancel, o]
  simpa only [max_eq_left h, chord_cbar, sub_zero] using (um_max_eq d).trans (max_comm ..)

theorem center_clear (hb : ‖b‖ ≤ neck) (h0 : |b 0| ≤ 1 / 4)
    (h1 : |b 1| ≤ 1 / 4) (a : AsymptoticVector3) (ha : ‖a 2‖ < 1) : 1 ≤ ‖b - chart a‖ := by
  by_contra! hx
  rw [norm_sub_rev] at hx
  obtain ⟨v, rfl, hv⟩ := cover ha b hx
  have hv' := small ha (hv.trans_lt hx)
  rw [chart_size hv', max_le_iff] at hb
  let u := meridian (v 0) (v 2)
  have hr : ‖u.1 - 1‖ < 1 := by
    refine um_trans_lt ((norm_fst_le _).trans_lt (tiny hv' _)) ?_
    rw [pEq (shift 0 (v 0)), zero_add, sub_zero]
    exact core hb.2
  have lo : 1 / 2 ≤ u.1 := by
    have h : |u.1 - 1| < 1 / 2 := col_abs_lt (by norm_num) (by simpa using hr)
    linarith only [(abs_lt.mp h).1]
  have hi {x : 𝓡} (h : |x| ≤ 1 / 4) := sq_le_sq.mpr (h.trans (le_abs_self _))
  have id : chart v 0 ^ 2 + chart v 1 ^ 2 = u.1 ^ 2 := by
    change (u.1 * ccos (v 1)) ^ 2 + (u.1 * csin (v 1)) ^ 2 = _
    rw [mul_pow, mul_pow, ← mul_add, add_comm (ccos _ ^ 2), csin_sq_add_ccos_sq, mul_one]
  exact (not_le_of_gt (by norm_num : (1 / 4 : 𝓡) ^ 2 + (1 / 4) ^ 2 < (1 / 2) ^ 2))
    (((pow_le_pow_left₀ (by norm_num) lo _).trans id.ge).trans (add_le_add (hi h0) (hi h1)))

/-- Clearance of a fixed aperture about the moving center, in terminal units. -/
public theorem aperture_clear {t : 𝓡} (ht : ‖t‖ ≤ ‖emissionTimescale‖) {x : AsymptoticVector3}
    (hx : cmag x ≤ 1 / 4) (a : AsymptoticVector3) (ha : ‖a 2‖ < 1) :
    1 ≤ ‖(-(t * U)) • asymptoticUnitVec 2 + x - chart a‖ := by
  apply center_clear _ _ _ a ha
  · refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_smul, norm_asymptoticUnitVec, mul_one, norm_neg, norm_mul]
      refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
      rw [emissionTimescale, U, norm_cpowN, norm_cpowN, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      norm_num [Ex.T, Ex.U, Ex.Bd, Ex.b, Ex.N]
    · calc
        _ ≤ ‖(1 : 𝓡)‖ := norm_mono_cmag (hx.trans (by norm_num))
        _ ≤ neck := by rw [norm_one]; exact Real.one_le_exp (by positivity)
  · simpa [asymptoticUnitVec, cmag_real] using (cmag_apply_le _ 0).trans hx
  · simpa [asymptoticUnitVec, cmag_real] using (cmag_apply_le _ 1).trans hx

end

omit [Props] [Params] in
public theorem narrow {B} {s} (hs : s ∈ (collar B).tube) : ‖s.2 2‖ < 1 := by
  have t : |s.2 2 - 0| < width := hs.2
  rw [sub_zero] at t
  exact (norm_le_of_abs_le t.le).trans_lt (by
    rw [width, norm_cpowN, Real.exp_lt_one_iff]
    norm_num)

public theorem valid {B} (hb : OpenRep B) : (collar B).Valid := by
  have hw : 0 < width := cpowN_pos _
  refine {
    open_base := hb
    per_pos := per_pos
    center := {
      ni := NearlyInternalOn.const 0
      per := fun _ _ => rfl
      near := fun _ _ => (show |(0 : 𝓡) - 0| < width by simpa)
    }
    width := ⟨.const _, fun _ _ => rfl⟩
    reg := reg.after RegularOn.id.snd
    nonsing := fun hs => bij (narrow hs)
    chart_eq_iff := fun ha hb => eq_iff (narrow hb) (narrow ha)
  }

end Track
end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
