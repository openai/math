module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Integrable
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Sensor

/-!
# Sensor product formula

Completes the sensor laws. For `Law.pf`:

1. Apply the product formula to all sensors (old and new), with
   intercept penalties (see `Arch.pf_sensor`).
2. Restore the non-uniform penalties using the mask and dummy estimates.
3. Take `t` to infinity.
4. Restore the shifts on old sensors using their charge bound.
-/

noncomputable section

/-!
## Damping a sensor

Lower *all* intercepts of the mask by an amount `r`, then the
head branch by an extra `p` and the non-row taps of the side branch
by an extra `q`. Estimate the cost of those extra changes using a
`ValidCut` called `d`. We are free to choose `q` sufficiently small.

There are two types of costs.

* Covering the original (uniformly lowered) profile from the damped
  profile, with zero also available. This needs to pay only to
  the right of `d`, since the original mask profile is nonpositive
  further left, and the original profile exceeds the damped by
  at most `p` (when `q ≤ p`). We will apply this via the envelope
  theorem.
* The dummy change. The dummy integrand for a sensor is max of the two
  branches minus the row line. Uniform shifts have no effect. To the
  right of `d`, pay `p`. To the left, the side branch already
  dominated, so pay just `q` (zero on a neighborhood of zero,
  where the unchanged row line dominates).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace Tent

/-- Cost paid on a half line. -/
def fee (p d x : ℝ) : ℝ := if d < x then p else 0

lemma fee_nonneg {p : ℝ} (hp : 0 ≤ p) (d x : ℝ) : 0 ≤ fee p d x :=
  ite_nonneg hp le_rfl

@[simp] lemma fee_zero (d x : ℝ) : fee 0 d x = 0 := by simp [fee]

variable {p q d t : ℝ}

private lemma budget_aux {u : Plane} (ht : 0 < t) (hu : ‖u‖ = 1) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P => fee p d ⟪u, P⟫) (bose t) ∧
    (∫ P, fee p d ⟪u, P⟫ ∂(bose t)) ≤ p / d := by
  let s := {P | d < ⟪u, P⟫}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have h : bose t s = _ := BoseMeasure.mass ht hu hd
  have he : (fun P => fee p d ⟪u, P⟫) = s.indicator (fun _ => p) := by
    ext P; simp [fee, s, Set.indicator]
  rw [he]
  refine ⟨(integrable_indicator_iff hs).mpr
    (integrableOn_const (by rw [h]; exact ENNReal.ofReal_lt_top.ne)), ?_⟩
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def,
    h, ENNReal.toReal_ofReal (BoseMeasure.tail_nonneg ht hd), mul_comm _ p, div_eq_mul_inv p]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [BoseMeasure.tail, div_div, ← one_div]
  apply one_div_le_one_div_of_le hd
  exact (div_le_iff₀ ht).mp (by linarith only [Real.add_one_le_exp (d / t)])

lemma budget (ht : 0 < t) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P : Plane => fee p d (P 0)) (bose t) ∧
    (∫ P, fee p d (P 0) ∂(bose t)) ≤ p / d := by
  simpa using budget_aux ht norm_axis hp hd

variable {s : Tent} (r : ℝ) {x : ℝ}

private lemma row_damp : (s.damp r p q).row x = s.row x - max r 0 :=
  Line.lower_apply ..

private lemma f_damp (hp : 0 ≤ p) :
    (s.damp r p q).f x = s.f x - (max r 0 + p) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, damp, Line.lower_apply, max_eq_left hp]

private lemma g_damp (hq : 0 ≤ q) :
    s.g x ≤ (s.damp r p q).g x + (max r 0 + q) := by
  rw [g_le]
  constructor
  · have h := (s.damp r p q).row_le x
    rw [row_damp] at h
    linarith only [h, hq]
  · intro j
    rw [← sub_le_iff_le_add, ← Line.lower_apply]
    nth_rw 1 [← max_eq_left hq]
    exact (s.damp r p q).side_le x j

/-- Cover the uniformly lowered mask with the damped one and a half-line fee. -/
lemma lower_le_damp (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    (s.lower r).W x ≤ max ((s.damp r p q).W x) 0 + fee p d x := by
  rw [W_lower, fee]
  split_ifs with hx
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    unfold W
    rw [← min_add_add_right, sub_eq_add_neg, ← min_add_add_right]
    apply min_le_min
    · rw [f_damp _ (hq.trans hqp)]
      exact le_of_eq (by ring)
    · linarith only [g_damp (p := p) (s := s) (x := x) r hq, hqp]
  · rw [add_zero]
    exact le_max_of_le_right (sub_nonpos.mpr
      ((hd.nonpos (le_of_not_gt hx)).trans (le_max_right _ _)))

private lemma dummy_formula (s : Tent) (P : Plane) :
    s.mask.dummyProfile P = max (s.f (P 0)) (s.g (P 0)) - s.row (P 0) := by
  have hr : s.mask.row () P = s.row (P 0) := Line.pair_apply ..
  rw [Mask.dummyProfile_apply, Fintype.sum_unique, mask_headProfile, mask_sideProfile,
    mask_profile, hr, W]
  linarith only [min_add_max (s.f (P 0)) (s.g (P 0))]

private lemma row_near (hd : 0 < d) (s : Tent) :
    ∃ η, 0 < η ∧ η ≤ d ∧ ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), s.g x ≤ s.row x := by
    simp only [g_le, le_refl, true_and, eventually_all]
    intro j
    exact ((s.side j).continuous.continuousAt.eventually_lt
      s.row.continuous.continuousAt (by simpa using s.side_lt j)).mono
        fun _ h => h.le
  obtain ⟨η, hη, hn⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨min η d, lt_min hη hd, min_le_right .., fun x h =>
    hn (by simpa [Metric.mem_closedBall] using (le_min_iff.mp h).1)⟩

private lemma dummy_loss (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p)
    {η : ℝ} (hn : ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x) (P : Plane) :
    s.mask.dummyProfile P - (s.damp r p q).mask.dummyProfile P ≤
      fee p d (P 0) + (fee q η (P 0) + fee q η (-(P 0))) := by
  rw [dummy_formula, dummy_formula, row_damp]
  generalize P 0 = x
  have hp := hq.trans hqp
  have hf := le_max_left ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hg := le_max_right ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hf' := f_damp (s := s) (q := q) (x := x) r hp
  have hg' := g_damp (s := s) (p := p) (x := x) r hq
  have hnn := add_nonneg (fee_nonneg hq η x) (fee_nonneg hq η (-x))
  rcases lt_or_ge d x with hx | hx
  · rw [fee, ite_eq_left hx]
    rcases max_choice (s.f x) (s.g x) with e | e
    · linarith only [e, hf, hf', hnn]
    · linarith only [e, hg, hg', hnn, hqp]
  · rw [fee, ite_eq_right hx.not_gt, zero_add,
      max_eq_right ((s.f_mono hx).trans (hd.2.2.trans (s.g_anti hx)))]
    rcases le_or_gt |x| η with h | h
    · have hr := (s.damp r p q).row_le x
      rw [row_damp] at hr
      linarith only [hn x h, hg, hr, hnn]
    · have hz : q ≤ fee q η x + fee q η (-x) := by
        rcases lt_max_iff.mp h with h | h
        · rw [fee, ite_eq_left h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
        · rw [add_comm, fee, ite_eq_left h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
      linarith only [hg, hg', hz]

/-- Choose affordable positive side penalties. `a` allows factoring out a
shared scaling parameter as in the product formula inequality. -/
lemma exists_damp
    (hd : s.ValidCut d) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ a * δ ≤ p ∧ ∀ t : ℝ, 0 < t →
      s.mask.dummy t ≤ (s.damp r p (a * δ)).mask.dummy t + 3 * (p / d) := by
  obtain ⟨η, hη, hηd, hn⟩ := row_near hd.1 s
  let q := η * (p / d)
  have hq : 0 < q := mul_pos hη (div_pos hp hd.1)
  have hqp : q ≤ p := by
    unfold q
    calc
      _ ≤ d * (p / d) := mul_le_mul_of_nonneg_right hηd (div_pos hp hd.1).le
      _ = p := mul_div_cancel₀ p hd.1.ne'
  refine ⟨q / a, div_pos hq ha, ?_⟩
  rw [mul_div_cancel₀ q ha.ne']
  refine ⟨hqp, fun t ht => ?_⟩
  obtain ⟨if₁, hf₁⟩ := budget ht hp.le hd.1
  obtain ⟨if₂, hf₂⟩ := budget ht hq.le hη
  have hf₃ := budget_aux ht (u := -axis) (by simp) hq.le hη
  simp only [inner_neg_left, axis_inner] at hf₃
  obtain ⟨if₃, hf₃⟩ := hf₃
  have hi := s.mask.integrable_dummyProfile t
  have hi' := (s.damp r p q).mask.integrable_dummyProfile t
  rw [add_comm, ← sub_le_iff_le_add, Mask.dummy, Mask.dummy,
    ← integral_sub hi hi']
  have h := integral_mono (hi.sub hi')
    (if₁.add (if₂.add if₃)) (dummy_loss r hd hq.le hqp hn)
  rw [integral_add' if₁ (if₂.add if₃), integral_add' if₂ if₃] at h
  have : q / η = p / d := mul_div_cancel_left₀ (p / d) hη.ne'
  exact h.trans (by linarith only [hf₁, hf₂, hf₃, this])

end Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-!
## Barred limits

Existence by a mask bound uniform over scale `t > 0`. The key
simplification here (as compared to general masks) is that despite
the two potentially unbounded branches, each sensor profile `W`
is actually bounded above. Thus the upper bound suffices for a
**finite** ultralimit.

Also derive monotonicity, convexity, and generic `Charged` from
the mask bounds at fixed `t`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor Real NumberField MeasureTheory

variable [Mask.Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]

/-- Pay half-line fees to change systems, using per-sensor cover
or cover by zero. -/
lemma price_fee
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∀ x, (S.tent i).W x ≤ Tent.fee (p i) (d i) x) ∨
      ∃ τ, T.Has (S.z i) τ ∧ ∀ x,
        (S.tent i).W x ≤ max (τ.W x) 0 + Tent.fee (p i) (d i) x) :
    S.price V P t ≤ T.price V P t + ∑ i, p i / d i := by
  have aux (i : S.I) : ∃ g : PL,
      (T.bose V).Read (Signal.C (S.z i)) g ∧ (S.masks i).profile 0 < g 0 ∧
      ∀ x, (S.masks i).profile x ≤ g x + Tent.fee (p i) (d i) (x 0) := by
    have hz : (T.bose V).Read (Signal.C (S.z i)) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    rcases h i with h | ⟨τ, h, h'⟩
    · exact ⟨0, hz, S.neg i, fun x => by simpa [masks] using h (x 0)⟩
    · refine ⟨_, (Has.read V h).sup hz, (S.neg i).trans_le (le_max_right ..), ?_⟩
      exact fun x => by simpa [masks] using h' (x 0)
  choose g hr hg h using aux
  apply le_trans (Pricing.maskPrice_le_sum P ht V S.neg S.z T.neg T.z hr hg)
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hi, hb⟩ := Tent.budget ht (hp i) (hd i)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => posPart_nonneg _) hi ?_) hb
  exact .of_forall fun x => max_le (sub_le_iff_le_add'.mpr (h i x)) (Tent.fee_nonneg (hp i) _ _)

lemma price_mono
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    {S T : Sensors R L}
    (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
      ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.price V P t ≤ T.price V P t := by
  simpa using S.price_fee T V P ht (fun _ => 0) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => zero_lt_one) (by simpa using h)

lemma price_empty
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    empty.price V P t = P.price.center V := by
  have : IsEmpty (empty : Sensors R L).I := inferInstanceAs (IsEmpty Empty)
  exact Pricing.maskPrice_empty P ht V _ _

lemma tendsto_price (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P)) := by
  choose d hd using fun i => (S.tent i).exists_validCut
  let p (i : S.I) := max (S.tent i).row.b 0
  have bound : Set.Icc (P.price.center V) (P.price.center V + ∑ i, p i / d i)
      ∈ Ultrafilter.map (S.price V P) (Ultrafilter.of atTop) := by
    apply barFilter_pos.mono
    intro t ht
    rw [← price_empty V P ht]
    refine ⟨price_mono V P ht (fun i => Empty.elim i), ?_⟩
    refine S.price_fee _ V P ht p d (fun _ => le_max_right ..) (fun i => (hd i).1) ?_
    refine fun i => .inl (fun x => ?_)
    rw [Tent.fee]
    split_ifs with hx
    · exact ((S.tent i).W_le x).trans (le_max_left ..)
    · exact (hd i).nonpos (le_of_not_gt hx)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ bound
  exact tendsto_nhds_limUnder ⟨x, hx⟩

lemma convex_bar (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    (((tendsto_price ..).const_smul a).add ((tendsto_price ..).const_smul b))
  filter_upwards [barFilter_pos] with t ht
  let U := S ++ T
  let c (r : ℝ) : U.I → ℝ := Sum.elim (fun _ => 0) (fun _ => -r)
  have he (r : ℝ) (hr : 0 ≤ r) :
      (S ++ T.lower (fun _ => r)).price V P t =
      P.maskPrice t V (fun i => (U.masks i).shift (c r i)) U.z := by
    apply congrArg (fun M => P.maskPrice t V M U.z)
    funext i
    rcases i with i | i
    · change (S.tent i).mask = (S.tent i).mask.shift 0
      simpa only [Tent.lower_zero, max_self, neg_zero] using (S.tent i).mask_lower 0
    · change ((T.tent i).lower r).mask = (T.tent i).mask.shift (-r)
      rw [Tent.mask_lower, max_eq_left hr]
  have hc (r : ℝ) (hr : 0 ≤ r) (i : U.I) : (U.masks i).profile 0 + c r i < 0 := by
    apply add_neg_of_neg_of_nonpos (U.neg i)
    rcases i with i | i
    · exact le_rfl
    · exact neg_nonpos.mpr hr
  have hc' : c (a • x + b • y) = a • c x + b • c y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases i with i | i <;> simp [c, neg_add_rev, add_comm]
  rw [he _ ((convex_Ici 0) hx hy ha hb hab), he x hx, he y hy, hc']
  exact (Pricing.maskPrice_shift P ht V U.masks U.z).2 (hc x hx) (hc y hy) ha hb hab

private lemma bar_lower
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : ∀ i, (S.tent i).ValidCut (d i)) :
    (S ++ T).bar V P - (S.lower p ++ T).bar V P ≤ ∑ i, p i / d i := by
  rw [sub_le_iff_le_add']
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    ((tendsto_price ..).add_const _)
  filter_upwards [barFilter_pos] with t ht
  refine le_trans (price_fee (S ++ T) (S.lower p ++ T) V P ht
    (Sum.elim p (fun _ => 0)) (Sum.elim d (fun _ => 1))
    (Sum.rec hp fun _ => le_rfl)
    (Sum.rec (fun i => (hd i).1) (fun _ => zero_lt_one)) ?_) ?_
  · rintro (i | i)
    · refine .inr ⟨_, ((S.lower p).has i).inl T, fun x => ?_⟩
      change (S.tent i).W x ≤ max (((S.tent i).lower (p i)).W x) 0 +
        Tent.fee (p i) (d i) x
      rw [Tent.W_lower, max_eq_left (hp i), Tent.fee]
      split_ifs with hx
      · exact sub_le_iff_le_add.mp (le_max_left ..)
      · rw [add_zero]
        exact ((hd i).nonpos (le_of_not_gt hx)).trans (le_max_right ..)
    · refine .inr ⟨_, (T.has i).inr _, fun x => ?_⟩
      simp only [Sum.elim_inr, Tent.fee_zero, add_zero]
      exact le_max_left ..
  · simp [sum_append]

variable {K : Type} [Field K] [NumberField K]

lemma charged_generic (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U := by
  obtain ⟨h, hh, hw⟩ : ∃ h, 0 ≤ h ∧ ∀ i l, WidthLE (S.z i l) h := by
    let f (x : S.I × L × InfinitePlace K) := x.2.2 (S.z x.1 x.2.1)
    obtain ⟨h, h'⟩ := (Set.finite_range f).bddAbove
    refine ⟨max h 0, le_max_right .., fun i l => WidthLE.of_place fun v => ?_⟩
    exact (h' (Set.mem_range_self (i, l, v))).trans
      ((le_max_left h 0).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  choose d hd using fun i => (S.tent i).exists_validCut
  refine ⟨(∑ i, h / d i) + 4 * (∑ i, 1 / d i), ?_,
    fun _ => h, fun _ => 0, d, fun _ => hh, fun _ => le_rfl, hw, hd,
    fun T a ha => ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg hh (hd i).1.le)
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hd i).1.le))
  · simpa [Finset.mul_sum, mul_div_assoc] using
      S.bar_lower T V P (fun _ => a * h) d (fun _ => mul_nonneg ha hh) hd

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

/-! ## Product formula -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real

variable [Mask.Law]
section
variable {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
    (S : Sensors R L) (V : View Plane L)

private lemma press_eq (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    (S.bose V).press P t = ↑(S.price V P t + S.dummy t : ℝ) :=
  Pricing.press_maskBose P ht V S.neg S.z

/-- Choose side penalties and budget to pay for nonuniform damping. -/
private lemma restore
    (P : Pricing R A) {a : ℝ} (ha : 0 < a)
    (r p d : S.I → ℝ) (hp : ∀ j, 0 < p j) (cut : ∀ j, (S.tent j).ValidCut (d j)) :
    ∃ δ : S.I → ℝ, (∀ j, 0 < δ j) ∧ ∀ t : ℝ, 0 < t →
      let T := S.damp r p (fun j => a * δ j)
      (S.lower r).price V P t + S.dummy t ≤
        T.price V P t + T.dummy t + 4 * ∑ j, p j / d j := by
  choose δ hδ hδ' hd using fun j => Tent.exists_damp (r j)
    (cut j) (hp j) ha
  refine ⟨δ, hδ, ?_⟩
  intro t ht T
  have hdum : S.dummy t ≤ T.dummy t + 3 * ∑ j, p j / d j := by
    unfold dummy
    change (∑ j : S.I, _) ≤ (∑ j : S.I, (T.masks j).dummy t) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hd j t ht
  have hprice : (S.lower r).price V P t ≤ T.price V P t + ∑ j, p j / d j := by
    refine price_fee (S.lower r) T V P ht p d (fun j => (hp j).le) (fun j => (cut j).1) ?_
    exact fun j => .inr ⟨_, T.has j,
      Tent.lower_le_damp (r j) (cut j) (mul_pos ha (hδ j)).le (hδ' j)⟩
  linarith only [hdum, hprice]

end

section
variable {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {V : View Plane L} {S : Sensors (𝓞 K) L} {M c : ℝ}
    (h R d : S.I → ℝ)
    (hh : ∀ j, 0 ≤ h j + R j)
    (hw : ∀ j l, WidthLE (S.z j l) (h j))
    (cut : ∀ j, (S.tent j).ValidCut (d j))
    {D : Finset (FinPlace K)}
    (hm : M = ∑ v : D, v.val.place.weight)
    (hM : 0 < M) (hc : 0 < c)
include hPF hh hw cut hm hM hc

/-- Before limits. Combining the product formula with restoration and cancelling dummies. -/
private lemma pf_price :
    ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t),
    ∃ P : ∀ v : D, H.Sample i (c / t) v,
      M * (S.lower (fun j => c / M * (h j + R j))).price V (H.global i) t ≤
        (∑ v : D, v.val.place.weight *
          S.price V ((P v).pricing (div_pos hc ht).le) t) +
          c / t * C + c * (4 * ∑ j, exp (-R j) / d j) := by
  let r j := c / M * (h j + R j)
  let p j := c / M * exp (-R j)
  obtain ⟨δ, hδ, hr⟩ := S.restore V (H.global i) (div_pos hc hM) r p d
    (fun j => mul_pos (div_pos hc hM) (exp_pos _)) cut
  let T := S.damp r p (fun j => c / M * δ j)
  obtain ⟨C, hC⟩ := Arch.pf_sensor S V h R δ hh hδ (fun j l => (hw j l).place) hPF
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨P, hP⟩ := hC D M c t hm hM hc ht _
    (fun _ Q => S.price V (Q.pricing (div_pos hc ht).le) t + S.dummy t)
    (T.press_eq V (H.global i) ht) (fun _ _ => S.press_eq V _ ht)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm] at hP
  have hsum : M * (∑ j, p j / d j) = c * ∑ j, exp (-R j) / d j := by
    simp only [p, mul_div_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne']
  exact ⟨P, by linear_combination M * hr t ht + hP + 4 * hsum⟩

/-- Product formula at barred limits, without old sensors. -/
private lemma pf_bar {B : D → ℝ}
    (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          S.price V (p.pricing ht) t ≤ B v + ε) :
    M * (S.lower (fun j => c / M * (h j + R j))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (4 * ∑ j, exp (-R j) / d j) := by
  obtain ⟨C, hC⟩ := pf_price (V := V) (S := S) hPF h R d hh hw cut hm hM hc
  have hz : Tendsto (fun t => c / t * C) barFilter (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
      (a := c)).mul_const C)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_right_comm, ← add_zero ((∑ v : D, _) + ε)]
  apply le_of_tendsto_of_tendsto ((tendsto_price ..).const_mul M)
    ((hz.const_add _).add_const _)
  filter_upwards [barFilter_pos, hb _ (div_pos hε hM)] with t ht hb'
  obtain ⟨P, hP⟩ := hC t ht
  apply hP.trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (hb' v _ _) v.val.place.weight_pos.le)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm, mul_div_cancel₀ ε hM.ne']
  exact le_rfl

end

/-- Sensor laws from mask estimates and product formula. -/
public theorem law : Law where
  tendsto := tendsto_price
  mono V P _ _ h := le_of_tendsto_of_tendsto (tendsto_price ..) (tendsto_price ..)
    (barFilter_pos.mono fun _ ht => price_mono V P ht h)
  convex := convex_bar
  exists_charged := charged_generic
  pf := by
    intro K A L _ _ _ _ _ H i hPF V S T U h R M c d D B old hh hR hw cut hm hM hc hb
    obtain ⟨h', R', d', hh', hR', hw', cut', pay⟩ := old
    have bound := pf_bar (S := S ++ T) hPF
      (Sum.elim h' (fun _ => h)) (Sum.elim R' (fun _ => R)) (Sum.elim d' d)
      (Sum.rec (fun j => add_nonneg (hh' j) (hR' j)) (fun _ => add_nonneg hh hR))
      (Sum.rec hw' hw) (Sum.rec cut' cut) hm hM hc hb
    let r (_ : T.I) := c / M * (h + R)
    have e :
        (fun j : (S ++ T).I => c / M * (Sum.elim h' (fun _ => h) j +
          Sum.elim R' (fun _ => R) j)) =
        Sum.elim (fun j => c / M * (h' j + R' j)) r := by
      funext j; cases j <;> rfl
    rw [e, lower_append, sum_append] at bound
    simp only [Sum.elim_inl, Sum.elim_inr] at bound
    have paid := mul_le_mul_of_nonneg_left (pay (T.lower r) _ (div_pos hc hM).le) hM.le
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne'] at paid
    linear_combination bound + paid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
