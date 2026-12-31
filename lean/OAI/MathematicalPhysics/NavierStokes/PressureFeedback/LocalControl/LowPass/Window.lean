module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.InputTuning
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Weight
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent

/-!
# Low-pass crossing

Towards Paper III Eq. `RJin` about the pressure response.
See also `Weight` for the raw low-pass operator (causality and kernel normalization).

* We may integrate transferred coefficients in the Col field for
  continuous proxies. This works even on the long interval: large
  early translation centers still have representatives.
* To compare with measurable inputs, the operator must be controlled
  more carefully: away from observation the moving transfer can be
  expensive, in particular at high port degree. But all lags here use
  only times with *small* normalized pole; multiplying by the kernel,
  we have a Lipschitz test at acceptable cost. So the weak approximation
  supplied by tuning is enough.
* Thus the Col unit-price quiet estimates read back to real quiet
  estimates with slight losses. In particular we control not just
  low-pass values but primitives of low-pass minus direct transfer.
  As in `QuietLP`, we integrate in parent time.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LocalControl
open Analysis.AsymptoticField _root_.MeasureTheory Set
open scoped FastCol FastVector FastRealJet

open scoped ExactCash

namespace LowPass
variable [p : Params]

/-- Primitive of LP minus direct transfer, as used in the quiet estimate. -/
def bill {u : Index} (R : Rig u) (g : ℝ → Ports₂) (a b : ℝ) :=
  ∫ t in a..b, R.lp g t - R.direct g t

variable [Scale]

/-! ## Representing transfers on continuous proxies -/

section Representation

open PressureFeedback

lemma represents_weight {T S : RepresentativeSequence ℝ}
    {t s : 𝓡} (ht : Represents T t) (hs : Represents S s) :
    Represents (fun i => (index i).weight (T i) (S i)) (LocalProgram.weight t s) := by
  have d : PressureLaw.gap 604 ≠ 0 := (cpowN_pos _).ne'
  have h := ((ht.sub hs).div represents_gap d).sub Represents.one
  exact (sm_cstep.fderiv_apply trivial h uniqueDiffWithinAt_univ Represents.one).div represents_gap d

variable [LocalProgram.Clock] [VJet.ColShiftRep]
variable (R : ∀ i, Rig (index i))
variable {g f : RepresentativeSequence (ℝ → Ports₂)} {H J : Ports.Line} {m : ℝ}
variable (h : Tuning g f H J m)
include h

lemma represents_direct {T t} (ht : Represents T t) :
    Represents (fun i => (R i).direct (f i) (T i)) (Slot.down t (H t)) := by
  have a := VJet.represents_cdown (p' := fun i => (index i).Rc⁻¹ • (index i).pole (T i))
    represents_n ((represents_pole ht).smul (represents_Rc.inv (cpowN_pos _).ne'))
    (h.repH ht) (cpowN_pos _).ne'
  exact a

variable [VJet.Translation]

lemma represents_lp {T t} (ht : Represents T t) :
    Represents (fun i => (R i).lp (f i) (T i)) (LocalProgram.lp H t) := by
  unfold Rig.lp LocalProgram.lp
  refine RepOn.intervalIntegral ?_ represents_start represents_E ?_
  · intro _ _ _ hs
    exact (represents_weight ht hs).smul (represents_direct R h hs)
  · filter_upwards [h.proxy] with i hi
    exact (((index i).weight_continuous _).smul
      ((R i).direct_continuous hi.continuous)).continuousOn

def invoice (H : Ports.Line) (a b : 𝓡) :=
  intervalIntegral a b (fun t => LocalProgram.lp H t - Slot.down t (H t))

lemma represents_bill {A B a b} (ha : Represents A a) (hb : Represents B b) :
    Represents (fun i => bill (R i) (f i) (A i) (B i)) (invoice H a b) := by
  unfold bill invoice
  refine RepOn.intervalIntegral ?_ ha hb ?_
  · intro _ _ _ ht
    exact (represents_lp R h ht).sub (represents_direct R h ht)
  · filter_upwards [h.proxy] with i hi
    exact (((R i).lp_continuous hi.continuous).sub
      ((R i).direct_continuous hi.continuous)).continuousOn

end Representation

/-! ## Affordable tests -/

section Prices

/-- Enlarged cavity left endpoint. -/
def left (u : Index) := 1 - (u.P 601)⁻¹

omit [Scale] in
lemma left_le (u : Index) : left u ≤ 1 :=
  sub_le_self _ (inv_pos.mpr (u.P_pos _)).le

def cut (u : Index) (s : ℝ) := max s (left u)

structure Prices (u : Index) : Prop where
  start : 0 ≤ u.start
  weight : ∀ t s, ‖u.weight t s‖ ≤ u.P 700
  weight_sub : ∀ t r s, ‖u.weight t r - u.weight t s‖ ≤ u.P 700 * |r - s|
  value {s} : s ≤ u.E → ‖u.send (cut u s)‖ ≤ u.P 700
  diff {r s} : r ≤ u.E → s ≤ u.E →
    ‖u.send (cut u r) - u.send (cut u s)‖ ≤ u.P 700 * |r - s|

omit [Scale] in
lemma squeeze (u : Index) (A : Port →L[ℝ] Port) :
    ‖(u.n⁻¹ • VJet.scale u.n⁻¹).comp A‖ ≤ ‖A‖ := by
  apply (ContinuousLinearMap.opNorm_comp_le ..).trans
  apply mul_le_of_le_one_left (norm_nonneg _)
  have h : |u.n⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr u.n_pos)]
    exact inv_le_one_of_one_le₀ u.one_lt_n.le
  have k := VJet.norm_scale_le degree u.n⁻¹
  rw [max_eq_left h, one_pow] at k
  rw [norm_smul]
  exact ProductBound.le_one h (norm_nonneg _) k

lemma prices [HarmonicTransfer.FarApart] [VJet.Translation] {R : ∀ i, Rig (index i)}
    (h : Ev i, (R i).Layout) : Ev i, Prices (index i) := by
  obtain ⟨C, C0, hc⟩ := Index.weight_bounds (p := p)
  obtain ⟨B, _, hb⟩ := VJet.translate_bound degree
  obtain ⟨L, hl⟩ := (VJet.contDiff_translate degree).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall 0 1) (isCompact_closedBall ..)
  filter_upwards [h, eventually_funded, holds_le_scalePower (p.B_pos 650) C,
    holds_le_scalePower (p.B_pos 650) B, holds_le_scalePower (p.B_pos 650) L] with i hi fu bC bB bL
  let u := index i
  let z s := u.Rc⁻¹ • u.pole (cut u s)
  have z1 {s} (hs : s ≤ u.E) : ‖z s‖ ≤ 1 := by
    have e := hi.pole_size (cut u s)
      ⟨le_max_right .., max_le hs ((left_le u).trans u.one_lt_E.le)⟩
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr u.Rc_pos).le,
      inv_mul_le_iff₀ u.Rc_pos, mul_one]
    exact e.trans (div_le_self u.Rc_pos.le (by norm_num))
  constructor
  · exact le_trans (by norm_num) (hi.early.trans hi.span.1)
  · intro t s; exact ((hc _ t).1 s).trans (by bank [C0, bC])
  · intro t r s; exact ((hc _ t).2 r s).trans (by bank [C0, bC])
  · intro s hs
    apply (squeeze ..).trans
    have e := hb (z s)
    rw [max_eq_left (z1 hs), one_pow, mul_one] at e
    exact e.trans (bB.trans (by bank []))
  · intro r s hr hs
    rw [Index.send, Index.send, ← ContinuousLinearMap.comp_sub]
    apply (squeeze ..).trans
    rw [← dist_eq_norm_sub]
    apply (hl.dist_le_mul (z r) (by simpa using z1 hr) (z s) (by simpa using z1 hs)).trans
    apply (mul_le_mul_of_nonneg_left (hi.scaled_lip ..) L.coe_nonneg).trans
    rw [Real.dist_eq]
    have hd : |cut (index i) r - cut (index i) s| ≤ |r - s| := abs_max_sub_max_le_abs ..
    bank [hd, bL, L.coe_nonneg]

end Prices

variable [HarmonicTransfer.FarApart]

/-! ## Comparing inputs with proxies -/

section Compare
variable {i : ℕ} [Funded i]

variable (R : Rig (index i)) (d : Prices (index i))
variable {g f : ℝ → Ports₂} (h : WeakProxy (index i) g f)
variable {a b : ℝ}
include d h

/-- Test the weak approximation against the transferred operator,
possibly multiplied by the LP kernel. Clip its time point where the
weight vanishes so the operator is cheap there too. -/
lemma compare (ha : a ∈ Icc 0 (index i).E) (hb : b ∈ Icc 0 (index i).E) (w : ℝ → ℝ)
    (hw : ∀ s, ‖w s‖ ≤ (index i).P 700)
    (hl : ∀ r s, ‖w r - w s‖ ≤ (index i).P 700 * |r - s|)
    (he : ∀ s ∈ uIcc a b, w s ≠ 0 → left (index i) ≤ s) :
    ‖(∫ s in a..b, w s • R.direct g s) - ∫ s in a..b, w s • R.direct f s‖ ≤
      ((index i).P 1001)⁻¹ := by
  let A s := w s • (index i).send s
  have e (s) (hs : s ∈ uIcc a b) : A s = w s • (index i).send (cut (index i) s) := by
    by_cases h0 : w s = 0
    · simp [A, h0]
    · rw [cut, max_eq_left (he s hs h0)]
  have m {s} (hs : s ∈ uIcc a b) : s ≤ (index i).E := hs.2.trans (max_le ha.2 hb.2)
  refine ((h.weak a ha b hb).fst A ?_ ?_).2.2
  · intro s hs
    rw [e s hs, norm_smul]
    bank [hw s, d.value (m hs)]
  · intro r hr s hs
    rw [e r hr, e s hs]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (w r • (index i).send (cut (index i) s)) _).trans
    rw [← smul_sub, ← sub_smul, norm_smul, norm_smul]
    bank [hw r, hl r s, d.diff (m hr) (m hs), d.value (m hs)]

lemma compare_lp (ha : a ∈ R.B.obs) :
    ‖R.lp g a - R.lp f a‖ ≤ ((index i).P 1001)⁻¹ := by
  refine compare R d h ⟨d.start, (index i).start_lt.le.trans (index i).one_lt_E.le⟩
    ⟨zero_le_one.trans (index i).one_lt_E.le, le_rfl⟩ _
    (d.weight a) (d.weight_sub a) ?_
  intro s _ hs
  have e := ((index i).weight_lag hs).2
  have : 2 * (index i).gap ≤ ((index i).P 601)⁻¹ := by bank []
  unfold left
  linarith [ha.1]

lemma compare_direct (ha : a ∈ R.B.obs) (hb : b ∈ R.B.obs) :
    ‖(∫ s in a..b, R.direct g s) - ∫ s in a..b, R.direct f s‖ ≤ ((index i).P 1001)⁻¹ := by
  have e := compare R d h ⟨zero_le_one.trans ha.1, ha.2⟩
    ⟨zero_le_one.trans hb.1, hb.2⟩ (fun _ => 1)
  simp only [one_smul, norm_one, sub_self, norm_zero] at e
  exact e (fun _ => by bank []) (fun _ _ => by bank []) (fun _ hs _ =>
    (left_le _).trans ((le_min ha.1 hb.1).trans hs.1))

lemma compare_bill [VJet.Translation] (hg : R.Inputs g)
    (ha : a ∈ R.B.obs) (hb : b ∈ R.B.obs) :
    ‖bill R g a b - bill R f a b‖ ≤ ((index i).P 800)⁻¹ := by
  have gI := hg.lp_continuous.intervalIntegrable (μ := volume) a b
  have fI := (R.lp_continuous h.continuous).intervalIntegrable (μ := volume) a b
  have e : R.B.E < 2 := (index i).E_lt_two
  have ab : |b - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  unfold bill
  rw [intervalIntegral.integral_sub gI (hg.direct_integrable ..),
    intervalIntegral.integral_sub fI ((R.direct_continuous h.continuous).intervalIntegrable ..),
    sub_sub_sub_comm, ← intervalIntegral.integral_sub gI fI]
  apply (norm_sub_le ..).trans
  apply (add_le_add (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs => compare_lp R d h
      ⟨(le_min ha.1 hb.1).trans hs.1.le, hs.2.trans (max_le ha.2 hb.2)⟩))
    (compare_direct R d h ha hb)).trans
  bank [ab]

end Compare

/-! ## Returning the precision estimates to real inputs -/

/-- Low-pass crossing. Given real incident histories and their tuned
approximation, the real low-pass outputs agree with `LocalProgram.lp` to high
precision throughout observation. In particular, the Col unit-price quiet
estimates give the real quiet estimates. -/
public lemma crossing [LocalProgram.Clock] [VJet.ColShiftRep] [VJet.Translation]
    {R : ∀ i, Rig (index i)} (l : Ev i, (R i).Layout)
    {g f H J m} (hg : Ev i, (R i).Inputs (g i)) (h : Tuning g f H J m)
    (q : LocalProgram.QuietLP H 1) :
    (Ev i, (R i).QuietLP (g i)) ∧
    ∀ {T t}, Represents T t → (Ev i, T i ∈ (R i).B.obs) →
      ValNear (fun i => (R i).lp (g i) (T i)) (LocalProgram.lp H t) (PressureLaw.cost 800)⁻¹ := by
  have lp_near {T t} (ht : Represents T t) (hT : Ev i, T i ∈ (R i).B.obs) :
      ValNear (fun i => (R i).lp (g i) (T i)) (LocalProgram.lp H t) (PressureLaw.cost 800)⁻¹ := by
    rw [PressureLaw.cost, ← Real.exp_neg, ValNear.exp_iff (represents_lp R h ht)]
    apply Growth.of_le_scalePower
    filter_upwards [eventually_funded, prices l, h.proxy, hT] with i hi d hf ha
    exact (compare_lp (R i) d hf ha).trans (by bank [])
  refine ⟨?_, lp_near⟩
  have cap : Ev i, ∀ t ∈ (R i).B.obs,
      ‖(R i).lp (g i) t‖ ≤ (index i).n ^ (-0.9 : ℝ) := by
    refine holds_all.mpr (fun T => holds_imp.mpr (fun hT => ?_))
    obtain ⟨t, ht, rt⟩ := capture_obs hT
    have e := q.sup _ ht
    rw [mul_one, HarmonicTransfer.Nscl, norm_cpowN, ← Real.exp_neg] at e
    have o := (lp_near rt hT).exit (s := Ex.N * (-0.9)) (by trop [])
      (e.trans_lt (by trop []))
    filter_upwards [o] with i hi
    rwa [scalePower, Real.rpow_mul (Scale.pos i).le] at hi
  have primitive : Ev i, ∀ a ∈ (R i).B.obs, ∀ b ∈ (R i).B.obs,
      ‖bill (R i) (g i) a b‖ ≤ (index i).tol := by
    refine holds_all.mpr (fun A => holds_imp.mpr (fun hA =>
      holds_all.mpr (fun B => holds_imp.mpr (fun hB => ?_))))
    obtain ⟨a, ha, ra⟩ := capture_obs hA
    obtain ⟨b, hb, rb⟩ := capture_obs hB
    have n : ValNear (fun i => bill (R i) (g i) (A i) (B i)) (invoice H a b)
        (Real.exp (-p.B 800)) := by
      rw [ValNear.exp_iff (represents_bill R h ra rb)]
      apply Growth.of_le_scalePower
      filter_upwards [eventually_funded, prices l, h.proxy, hg, hA, hB]
        with i hi d hf hg' ha' hb'
      rw [scalePower_neg]
      exact compare_bill (R i) d hf hg' ha' hb'
    have o := n.exit (s := -p.B 580) (by trop [])
      ((q.primitive _ ha _ hb).trans_lt (by trop []))
    rw [scalePower_neg] at o
    exact o
  filter_upwards [hg, cap, primitive] with i hi hc hp
  exact ⟨hi.lp_continuous.continuousOn, hc, hp⟩

end LowPass

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
