module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Accounts
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Reach
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Envelope
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Holds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL

/-!
# Low sensor expenses

Apply the accounts via the grouped envelope bound, with one group per low
signal. We get:

* the excess normalized pressure after installing the sensors, at most the
  total charge plus n;
* the archimedean estimate r:lowarch, here in terms of the pressure drop
  possible when lowering intercepts, in the presence of arbitrary additional
  sensors.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open MeasureTheory Real NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace Sensors

open Filter
variable [Mask.Law] [Sensors.Law]
variable {R L A : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]

private lemma bar_empty (V : View Plane L) (P : Pricing R A) :
    empty.bar V P = P.price.center V := by
  have : IsEmpty (empty (R := R) (L := L)).I := inferInstanceAs (IsEmpty Empty)
  refine tendsto_nhds_unique (Law.tendsto _ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [barFilter_pos] with t ht
  exact (P.maskPrice_empty ht V _ _).symm

/-- Grouped allowance for comparing sensor costs: in passing from
reference T to S, profiles in S are paid to the extent that they
exceed existing reads in T. One allowance per group (sensors on
a common signal) suffices, by the envelope principle. -/
private lemma grouped
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    {ι : Type} [Fintype ι] (x : ι → L → R) (g : ι → Plane → ℝ)
    (hn : ∀ i X, 0 ≤ g i X) (hi : ∀ i, Integrable (g i) radial)
    (h : ∀ j, ∃ f, (T.bose V).Read (Signal.C (S.z j)) f ∧
      ((∀ X : Plane, (S.tent j).W (X 0) ≤ f X) ∨
        ∃ i, S.z j = x i ∧ ∀ X : Plane, (S.tent j).W (X 0) ≤ f X + g i X)) :
    S.bar V P ≤ T.bar V P + ∑ i, ∫ X, g i X ∂radial := by
  refine le_of_tendsto_of_tendsto (Law.tendsto _ _ _) ((Law.tendsto _ _ _).add_const _) ?_
  filter_upwards [barFilter_pos] with t ht
  suffices S.price V P t ≤ T.price V P t + ∑ i, ∫ X, g i X ∂OAI.NumberTheory.ExtendedRiemannHypothesis.bose t from
    this.trans (add_le_add_right (Finset.sum_le_sum fun i _ =>
      integral_mono_measure (bose_le_radial t) (.of_forall (hn i)) (hi i)) _)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, price, price, P.coe_maskPrice ht _ S.neg,
    P.coe_maskPrice ht _ T.neg]
  refine Bose.normPress_le_budget _ _ ht _ _ _ _ _ (fun i => Signal.C (x i))
    (fun i => (hi i).mono_measure (bose_le_radial t)) hn ?_
  intro j
  rw [Signal.rename_C]
  obtain ⟨f, hf, h⟩ := h j
  have h₀ : (T.bose V).Read (Signal.C (S.z j)) 0 := by
    rw [← Pair.pl_zero]
    exact .tap (.center _)
  refine ⟨_, hf.sup h₀, (S.neg j).trans_le (le_max_right _ _), ?_⟩
  rcases h with h | ⟨i, he, h⟩
  · exact .inl fun X =>
      ((S.tent j).mask_profile X).le.trans ((h X).trans (le_max_left _ _))
  · exact .inr ⟨i, congrArg _ he, fun X => ((S.tent j).mask_profile X).le.trans
      ((h X).trans (add_le_add_left (le_max_left _ _) _))⟩

end Sensors

namespace LowSensors.Resolution

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E ι : Type} [Fintype ι]
variable {r : Resolution} {b B M : ℝ} {n : ℕ}
variable {V : View Plane E} {lows : ι → Low Q E}
variable (ht : r.Tuned (log Q.q) B b) (hok : LowOK V n lows M B)

include hok

/-- Read common to all comparison systems, on a given low signal. -/
private lemma read_support [Finite E] (S : Sensors (𝓞 K) E) (i : ι) :
    (S.bose V).Read (Signal.C (lows i).x) (lows i).cell.support :=
  Bose.Read.sup' _ (fun _ hx => .tap (.holds
    (hok.holds i _ ((lows i).cell.vertices_subset hx))))

include ht

private lemma error : ∑ _ : ι, (1 / B) ≤ n := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  exact (div_le_iff₀ ht.bound_pos).mpr hok.card

private lemma entropy_sum :
    4 * ∑ ij : (r.sensors lows).I, exp (-(3 * b)) / ((lows ij.1).s / 2) ≤ n := by
  change 4 * (∑ ij : Σ i, r.Index (lows i).S, _) ≤ _
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ =>
    r.entropy _ ht (hok.card_S_le i) (hok.inv_s_le i)).trans (error ht hok)

variable [Mask.Law] [Sensors.Law] [Finite E] [Nonempty E] {A : Type} [Field A]
variable (P : Pricing (𝓞 K) A)

/-- Installation cost of low sensors. -/
lemma cost :
    (r.sensors lows).bar V P ≤ P.price.center V + charge lows + n := by
  choose g hn hi hc hg using fun i =>
    r.install _ ht (hok.card_S_le i) (hok.v_le i)
  refine (Sensors.grouped _ .empty _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · intro j
    exact ⟨_, read_support hok _ j.1, Or.inr ⟨j.1, rfl, hg _ j.2⟩⟩
  · rw [Sensors.bar_empty, add_assoc]
    refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [Finset.sum_add_distrib]
    exact add_le_add_right (error ht hok) _

/-- The low sensors are charged for archimedean expenses with any allowance
at least n times (b² times the budget + 1). -/
lemma charged {U : ℝ} (hU : b ^ 2 * (n * M) + n ≤ U) :
    (r.sensors lows).Charged V P U := by
  have hb : 0 ≤ b := by linarith only [ht.large]
  refine ⟨fun j => (lows j.1).h, fun _ => 3 * b, fun j => (lows j.1).s / 2,
    fun j => (lows j.1).h_nonneg, fun _ => by positivity, fun j => (lows j.1).width,
    fun j => r.low_validCut (lows j.1) j.2, ?_⟩
  intro T α hα
  choose g hn hi hc hg using fun i => r.lower _ ht (hok.card_S_le i) hα
  let S := (r.sensors lows).lower (fun j => α * ((lows j.1).h + 3 * b))
  rw [sub_le_iff_le_add']
  refine (Sensors.grouped _ (S ++ T) _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · rintro (j | j)
    · refine ⟨_, (read_support hok _ j.1).sup
        (Sensors.Has.read V ((S.has j).inl T)), Or.inr ⟨j.1, rfl, fun X => ?_⟩⟩
      rw [PL.sup_apply, Tent.mask_profile]
      exact hg _ j.2 X
    · exact ⟨_, Sensors.Has.read V ((T.has j).inr S),
        Or.inl fun X => ((T.tent j).mask_profile X).ge⟩
  · refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ?_) hα
    exact (add_le_add (mul_le_mul_of_nonneg_left hok.budget (sq_nonneg b))
      (entropy_sum ht hok)).trans hU

end LowSensors.Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
