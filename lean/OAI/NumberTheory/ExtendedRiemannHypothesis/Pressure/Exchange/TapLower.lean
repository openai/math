module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial

/-!
# Cost of perturbing a tap

A consequence of the single tap upper bound: lowering a tap by h
changes pressure by at most O(h) if an existing read has a strict
intercept gap there. We need a uniform continuity statement.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter Topology

private lemma small_integral {f g : PL} (hfg : f 0 < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (k : PL) (_ : g ≤ k) (_ : f - .const h ≤ k) (t : ℝ),
      (∫ x, (f x - k x)⁺ ∂bose t) ≤ ε := by
  let S := {x | g x ≤ f x}
  have hs : Sᶜ ∈ 𝓝 (0 : Plane) :=
    (f.continuous.continuousAt.eventually_lt g.continuous.continuousAt hfg).mono
      fun _ hx => not_le.mpr hx
  have hfin := radial_lt_top hs
  obtain ⟨h, hh, hm⟩ := exists_pos_mul_lt he (radial.real S)
  refine ⟨h, hh, fun k hgk hfk t => ?_⟩
  have hl := bose_le_radial t S
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · calc
      _ ≤ h * (bose t).real S := by
        apply (le_abs_self _).trans
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const (hl.trans_lt hfin) fun x _ => ?_
        rw [Real.norm_of_nonneg (posPart_nonneg _)]
        exact max_le (sub_le_comm.mp (hfk x)) hh.le
      _ ≤ h * radial.real S := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hl) hh.le
      _ ≤ ε := by simpa [mul_comm] using hm.le
  · intro x hx
    exact posPart_eq_zero.mpr (sub_nonpos.mpr ((not_le.mp hx).le.trans (hgk x)))

/-- Lower a tap's intercept by `h`, with pressure change bounded by
ε uniformly in prices, scale and weight. -/
public lemma press_addTap_lower [Mask.Law] {R K L X : Type} [CommRing R] [Field K]
    [Finite L] [Finite X] {T : Bose R L X}
    {a : Pair} {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (P : Pricing R K) (t : ℝ) (_ : 0 < t) (w : BoseWeight K L X),
      (T.addTap a z).press P t w ≤
        (T.addTap ⟨a.site, a.b - h⟩ z).press P t w + ε := by
  obtain ⟨h, hh, hlo⟩ := small_integral (f := a.pl) (g := g) (by simpa using ha) he
  refine ⟨h, hh, fun P t ht w => ?_⟩
  let b : Pair := ⟨a.site, a.b - h⟩
  let U := T.addTap b z
  have emb : T.Embeds U id := embeds_addTaps ..
  have hu : U.Read z (g ⊔ b.pl) :=
    (show U.Read z g by simpa using emb.read hr).sup (.tap (taps_addTaps _ _ _ ()))
  calc
    _ ≤ (U.addTap a z).press P t w := by
      have emb' : (T.addTap a z).Embeds (U.addTap a z) id := by
        unfold addTap
        refine (emb.trans (embeds_addTaps ..)).addTaps ?_
        intro i
        simp only [Function.comp_id, Signal.rename_id]
        exact taps_addTaps _ _ _ ()
      simpa using (Law.at_scale P ht).press_mono emb' w
    _ ≤ _ := by
      apply (Mask.Law.tap U P ht w a hu (ha.trans_le (le_max_left ..))).trans
      refine add_le_add_right (EReal.coe_le_coe_iff.mpr
        (hlo (g ⊔ b.pl) le_sup_left ?_ t)) _
      apply le_sup_of_le_right
      intro x
      simp [b, Pair.apply_def, add_sub_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
