module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Poly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore

/-!
# Local contact integrals for regular horizontal prescriptions

Extends code from `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Intersection`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Rx

open _root_.MeasureTheory MeasureTheory Filter

variable {F : Level} {P Q R S : Rx}

def seamTerm (P Q : Rx) (w : Place F) (x : F.Time) :=
  ∫ y, P.seam.down F x * Q.seam.down F (x*y) ∂gamma F w

def pinTerm (P Q : Rx) (w : Place F) (x : F.Time) :=
  P.seam.down F x * Q.x.down F (x.g • w)

def integrand (P Q : Rx) (w : Place F) (x : F.Time) :=
  x.R * (P.seamTerm Q w x + P.pinTerm Q w x + Q.pinTerm P w x)

/-- Local intersection number (at level F). The identity has measure zero for
the displacement integral (gamma_one). Both integrals exist under the hypotheses,
see below. -/
def localContact (P Q : Rx) (w : Place F) :=
  F.mass w * ∫ x, P.integrand Q w x

private lemma cofinite_pin (Q : Rx) :
    ∀ᶠ w in cofinite, ∀ g : F.G, Q.x.down F (g • w) = 0 := by
  have h : ∀ᶠ w in cofinite, Q.x.down F w = 0 :=
    eventually_cofinite.mpr (Q.x.finite_support_down F)
  exact eventually_all.mpr fun g =>
    (MulAction.toPerm g).injective.tendsto_cofinite.eventually h

private lemma integrable_pin (P Q : Rx) (w : Place F) :
    Integrable (fun x : F.Time => x.R * P.pinTerm Q w x) := by
  let f (g : F.G) := Q.x.down F (g • w)
  obtain ⟨r,hr⟩ := (Set.finite_range f).isBounded.exists_norm_le
  simp only [pinTerm, ← mul_assoc]
  apply (P.seam.integrable_R_down F).mul_bdd (c := r)
    ((continuous_of_discreteTopology (f := f)).comp TimeType.continuous_g).aestronglyMeasurable
  exact .of_forall fun x => hr _ (Set.mem_range_self x.g)

private lemma pinSum (hQ : Q.Reg F) (g : F.G) :
    ∑ᶠ w, F.mass w * Q.x.down F (g • w) = Q.x.width := by
  have h := hQ.level.x.width_pin
  rw [hQ.pin.pin_eq] at h
  rw [h]
  conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm g)]
  apply finsum_congr; intro; simp [Level.mass_smul, mul_comm]

private lemma hasSum_pin (hP : P.Reg F) (hQ : Q.Reg F) :
    HasSum (fun w => F.mass w * ∫ x : F.Time, x.R * P.pinTerm Q w x)
      (P.seam.nu * Q.x.width) := by
  let t := (eventually_cofinite.mp (cofinite_pin (F := F) Q)).toFinset
  have ht (w) (hw : w ∉ t) (g : F.G) : Q.x.down F (g • w) = 0 := by
    simp only [t,Set.Finite.mem_toFinset,_root_.Set.mem_ofPred_eq,not_not] at hw
    exact hw g
  convert hasSum_sum_of_ne_finset_zero (s := t) (L := .unconditional _) (fun w hw => ?_)
  · rw [hP.reg.atLevel.nu_eq, ← integral_mul_const]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ (fun w _ => (integrable_pin P Q w).const_mul _)]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [← pinSum hQ x.g, finsum_eq_sum_of_support_subset (s := t), Finset.mul_sum]
    · unfold pinTerm; apply Finset.sum_congr rfl; intros; ring
    · intro w hw; by_contra hn; exact hw (by simp [ht w hn])
  · simp [pinTerm,ht w hw]

open scoped Pointwise in
lemma finite_support_localContact (hp : P.seam.Compact) (hq : Q.seam.Compact) :
    (Function.support (P.localContact Q : Place F → ℝ)).Finite := by
  have h := ((hp.hasCompactSupport_down F).inv.mul (hq.hasCompactSupport_down F))
  refine eventually_cofinite.mp (show ∀ᶠ w : Place F in cofinite, P.localContact Q w = 0 from ?_)
  filter_upwards [cofinite_pin P, cofinite_pin Q, eventually_gamma_eq_zero h] with w hp hq hw
  have t (x) : P.seamTerm Q w x = 0 := by
    unfold seamTerm
    exact integral_eq_zero_of_ae (measure_mono_null (fun y hy => by
      have hy' : P.seam.down F x * Q.seam.down F (x*y) ≠ 0 := hy
      exact ⟨x⁻¹, Set.inv_mem_inv.mpr (subset_tsupport _ (left_ne_zero_of_mul hy')), x*y,
        subset_tsupport _ (right_ne_zero_of_mul hy'), inv_mul_cancel_left x y⟩) hw)
  simp [localContact,integrand,pinTerm,t,hp,hq]

private lemma integrand_eq (P Q : Rx) (w : Place F) :
    P.integrand Q w = fun x =>
      P.seam.down F x * potential F w Q.seam x
        + x.R * P.pinTerm Q w x + x.R * Q.pinTerm P w x := by
  funext; unfold integrand seamTerm potential; rw [integral_const_mul]; ring

lemma apart_smaller (hp : 0 ≤ P) (hq : 0 ≤ Q) (hr : P ≤ R) (hs : Q ≤ S) (d : R ⊓ S = 0) :
    P ⊓ Q = 0 :=
  le_antisymm ((inf_le_inf hr hs).trans_eq d) (le_inf hp hq)

lemma apart_seam (d : P ⊓ Q = 0) (x : TimeAxis) : P.seam x = 0 ∨ Q.seam x = 0 := by
  have h := congrArg (fun R => R.seam x) d
  simp only [seam_inf, Profile.inf_apply, seam_zero, Profile.zero_apply] at h
  rcases min_choice (P.seam x) (Q.seam x) with e|e
  · exact .inl (e.symm.trans h)
  · exact .inr (e.symm.trans h)

lemma ae_seam (d : P ⊓ Q = 0) : ∀ᵐ x, P.seam x * Q.seam x = 0 :=
  .of_forall fun x => mul_eq_zero.mpr (apart_seam d x)

section

variable (hp : P.Reg F) (hq : Q.Reg F) (hd : P ⊓ Q = 0)
include hp hq hd

lemma integrable_inner (w : Place F) (x : F.Time) :
    Integrable (fun y => P.seam.down F x * Q.seam.down F (x*y)) (gamma F w) := by
  by_cases h : P.seam.down F x = 0
  · simp [h]
  apply Integrable.const_mul
  let f := fun y => Q.seam.down F (x*y)
  have hc : HasCompactSupport f :=
    (hq.reg.compact.hasCompactSupport_down F).comp_homeomorph (.mulLeft x)
  have hs : 1 ∉ tsupport f := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have hp' : LowerSemicontinuous (fun y => P.seam.down F (x*y)) :=
      (hp.reg.lsc.down F).comp (continuous_const.mul continuous_id')
    have hx : 0 < P.seam.down F (x*1) := by
      rw [mul_one]; exact lt_of_le_of_ne' (hp.reg.nonneg _) h
    filter_upwards [hp' 1 _ hx] with y hy
    exact (apart_seam hd (F.liftTime (x*y))).resolve_left hy.ne'
  obtain ⟨C,hC⟩ := Q.seam.bounded
  have hm : Measurable f := by unfold f; fun_prop
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
  exact IntegrableOn.of_bound (gamma_lt_top F w hc hs) hm.aestronglyMeasurable C
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)

lemma integrable_integrand (w : Place F) : Integrable (P.integrand Q w) := by
  rw [integrand_eq]
  exact ((hp.reg.phase.integrable_potential hq.reg.phase (ae_seam hd) w).add
    (integrable_pin ..)).add (integrable_pin ..)

lemma localContact_split (w : Place F) :
    P.localContact Q w = seamContact F w P.seam Q.seam
      + F.mass w * (∫ x : F.Time, x.R * P.pinTerm Q w x)
      + F.mass w * (∫ x : F.Time, x.R * Q.pinTerm P w x) := by
  have h := hp.reg.phase.integrable_potential hq.reg.phase (ae_seam hd) w
  have h' := h.add (integrable_pin P Q w)
  simp only [Pi.add_def] at h'
  rw [localContact, integrand_eq, integral_add h' (integrable_pin Q P w),
      integral_add h (integrable_pin P Q w), mul_add, mul_add]
  rfl

lemma localContact_comm (w : Place F) : P.localContact Q w = Q.localContact P w := by
  rw [localContact_split hp hq hd, localContact_split hq hp ((inf_comm Q P).trans hd),
      hp.reg.phase.seamContact_comm hq.reg.phase (ae_seam hd), add_right_comm]

lemma hasSum_localContact : HasSum (P.localContact Q : Place F → ℝ) (P.contact Q) := by
  have e : P.seam.contact Q.seam + P.seam.nu * Q.x.width + Q.seam.nu * P.x.width =
      P.contact Q := by
    simp only [Profile.contact, contact, mu, nu, hp.y, hq.y, Pole.width_zero]
    ring
  rw [← e]
  exact (((hp.reg.phase.hasSum_seamContact hq.reg.phase (ae_seam hd)).add
    (hasSum_pin hp hq)).add (hasSum_pin hq hp)).congr_fun (localContact_split hp hq hd)

end

private lemma pinTerm_mono (hp : 0 ≤ P) (hq : 0 ≤ Q) (u : P ≤ R) (v : Q ≤ S)
    (w : Place F) (x : F.Time) :
    P.pinTerm Q w x ≤ R.pinTerm S w x :=
  mul_le_mul (u.1 _) (Pole.down_mono _ _ _ _ v.2.1) (Pole.down_nonneg hq.2.1 _)
    ((hp.trans u).1 _)

lemma localContact_mono (hp : P.Reg F) (hq : Q.Reg F) (hr : R.Reg F) (hs : S.Reg F)
    (u : P ≤ R) (v : Q ≤ S) (hd : R ⊓ S = 0) (w : Place F) :
    P.localContact Q w ≤ R.localContact S w := by
  have d := apart_smaller hp.nonneg hq.nonneg u v hd
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_integrand hp hq d w)
    (integrable_integrand hr hs hd w) (fun x => ?_)) (F.mass_pos w).le
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (integral_mono (integrable_inner hp hq d w x) (integrable_inner hr hs hd w x)
      (fun y => mul_le_mul (u.1 _) (v.1 _) (hq.reg.nonneg _) (hr.reg.nonneg _)))
    (pinTerm_mono hp.nonneg hq.nonneg u v w x))
    (pinTerm_mono hq.nonneg hp.nonneg v u w x)) x.R_pos.le

lemma localContact_add_left (hp : P.Reg F) (hq : Q.Reg F) (hr : R.Reg F)
    (hd : (P + Q) ⊓ R = 0) (w : Place F) :
    (P + Q).localContact R w = P.localContact R w + Q.localContact R w := by
  have dp := apart_smaller hp.nonneg hr.nonneg (le_add_of_nonneg_right hq.nonneg) le_rfl hd
  have dq := apart_smaller hq.nonneg hr.nonneg (le_add_of_nonneg_left hp.nonneg) le_rfl hd
  have e : (P+Q).integrand R w = fun x => P.integrand R w x + Q.integrand R w x := by
    simp only [integrand_eq, pinTerm, seam_add, Profile.down_add, x_add, Pole.down_add]
    funext; ring
  rw [localContact, e, integral_add (integrable_integrand hp hr dp w)
    (integrable_integrand hq hr dq w), mul_add]
  rfl

lemma localContact_add_right (hp : P.Reg F) (hq : Q.Reg F) (hr : R.Reg F)
    (hd : P ⊓ (Q + R) = 0) (w : Place F) :
    P.localContact (Q + R) w = P.localContact Q w + P.localContact R w := by
  have dq := apart_smaller hp.nonneg hq.nonneg le_rfl (le_add_of_nonneg_right hr.nonneg) hd
  have dr := apart_smaller hp.nonneg hr.nonneg le_rfl (le_add_of_nonneg_left hq.nonneg) hd
  rw [localContact_comm hp (hq.add hr) hd, localContact_add_left hq hr hp ((inf_comm ..).trans hd),
      localContact_comm hp hq dq, localContact_comm hp hr dr]

lemma localContact_nonneg (hp : 0 ≤ P) (hq : 0 ≤ Q) (w : Place F) : 0 ≤ P.localContact Q w :=
  mul_nonneg (F.mass_pos w).le (integral_nonneg fun x => mul_nonneg x.R_pos.le
    (add_nonneg (add_nonneg (integral_nonneg fun _ => mul_nonneg (hp.1 _) (hq.1 _))
      (mul_nonneg (hp.1 _) (Pole.down_nonneg hq.2.1 _)))
      (mul_nonneg (hq.1 _) (Pole.down_nonneg hp.2.1 _))))

lemma localContact_seam (p q : Profile) (w : Place F) :
    (ofSeam p).localContact (ofSeam q) w = seamContact F w p q := by
  simp [localContact, integrand_eq, pinTerm, seamContact]

lemma localContact_pin (P : Rx) (V : Pole) (w : Place F) :
    P.localContact (ofX V) w =
      F.mass w * ∫ x : F.Time, x.R * (P.seam.down F x * V.down F (x.g • w)) := by
  simp [localContact, integrand, seamTerm, pinTerm]

lemma localContact_zero (P : Rx) (w : Place F) : P.localContact 0 w = 0 := by
  simp [localContact, integrand, seamTerm, pinTerm]

lemma zero_localContact (P : Rx) (w : Place F) : localContact 0 P w = 0 := by
  simp [localContact, integrand, seamTerm, pinTerm]

end Rx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
