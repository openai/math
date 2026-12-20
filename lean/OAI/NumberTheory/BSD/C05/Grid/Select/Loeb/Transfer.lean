module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Core
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Transferring expectations through support realizations
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
namespace OAI.NumberTheory.BSD.C05

namespace Samples.UI

variable {S : Samples} {f g : S.Space → ℝ}

lemma mono (hg : S.UI g) (h : ∀ w, |f w| ≤ |g w|) : S.UI f := by
  intro ε hε
  obtain ⟨K,hK,hg⟩ := hg ε hε
  refine ⟨K,hK, hg.mono fun n hn => le_trans (S.expect_mono ?_ _) hn⟩
  intro w
  gcongr 2
  exact h w

lemma mono' (hg : S.UI g) (h : ∀ w, |f w| ≤ g w) : S.UI f :=
  hg.mono fun w => (h w).trans (le_abs_self _)

lemma bounded_expect (hf : S.UI f) :
    ∃ C : ℝ, ∀ᶠ n in sampleFilter, S.expect (fun w => |f w|) n ≤ C := by
  obtain ⟨K, -, hf⟩ := hf 1 zero_lt_one
  refine ⟨1 + K, hf.mono fun n hn => sub_le_iff_le_add.mp ?_⟩
  have h := S.expect_mono (fun w => le_max_left (|f w| - K) 0) n
  rw [S.expect_sub, S.expect_const] at h
  exact h.trans hn

lemma add (hf : S.UI f) (hg : S.UI g) : S.UI (fun w => f w + g w) := by
  intro ε hε
  obtain ⟨K,hK,hf⟩ := hf _ (half_pos hε)
  obtain ⟨L,hL,hg⟩ := hg _ (half_pos hε)
  refine ⟨K + L, add_nonneg hK hL, ?_⟩
  filter_upwards [hf, hg] with n hn hn'
  have h := add_le_add hn hn'
  rw [← S.expect_add, add_halves] at h
  refine le_trans (S.expect_mono ?_ _) h
  intro w
  refine max_le ?_ (add_nonneg (le_max_right ..) (le_max_right ..))
  refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
  linarith [abs_add_le (f w) (g w)]

lemma of_tendsto (hf : Tendsto (S.expect (fun w => |f w|)) sampleFilter (𝓝 0)) :
    S.UI f := by
  intro ε hε
  refine ⟨0,le_rfl,?_⟩
  simpa only [sub_zero, show ∀ x : ℝ, max |x| 0 = |x| from fun _ => max_eq_left (abs_nonneg _)] using hf.eventually (ge_mem_nhds hε)

lemma of_bounded {K : ℝ} (hf : ∀ w, |f w| ≤ K) : S.UI f := by
  intro ε hε
  refine ⟨|K|,abs_nonneg _,.of_forall fun n => ?_⟩
  refine le_trans (S.expect_mono (g := fun _ => 0) ?_ _) ?_
  · intro w
    exact max_le (sub_nonpos.mpr ((hf w).trans (le_abs_self _))) le_rfl
  · simpa only [S.expect_const] using hε.le

lemma of_sq {C : ℝ}
    (hf : ∀ᶠ n in sampleFilter, S.expect (fun w => (f w) ^ 2) n ≤ C) :
    S.UI f := by
  intro ε hε
  obtain ⟨K,h⟩ := exists_gt (max 0 (C / ε))
  have hK := (le_max_left ..).trans_lt h
  have hc := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt h)
  refine ⟨K,hK.le,?_⟩
  filter_upwards [hf] with n hn
  apply (mul_le_mul_iff_right₀ hK).mp
  rw [← S.expect_const_mul]
  refine le_trans (S.expect_mono ?_ _) (hn.trans hc.le)
  intro w
  rcases max_choice (|f w| - K) 0 with h|h <;> rw [h]
  · nlinarith only [sq_nonneg (|f w| - K/2), sq_abs (f w), sq_nonneg K]
  · rw [mul_zero]
    exact sq_nonneg _

lemma sum {ι : Type*} {s : Finset ι} {f : ι → S.Space → ℝ}
    (h : ∀ i ∈ s, S.UI (f i)) : S.UI (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact of_bounded fun _ => le_rfl
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Samples.UI

namespace Loeb
variable {S : Samples} {P : OpenProb} {L : Loeb S P}

namespace Realizes

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : S.Space → X} {F : P.Ω → X}

lemma comp (hf : L.Realizes f F) (g : X → Y) (hg : Continuous g) :
    L.Realizes (fun w => g (f w)) (fun x => g (F x)) :=
  fun x => (hg.tendsto _).comp (hf x)

lemma continuous [RegularSpace X] (hf : L.Realizes f F) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x s hs
  obtain ⟨t,ht,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hs
  have ho : IsOpen {y | f ⁻¹' t ∈ L.point y} :=
    (ultrafilter_isOpen_basic _).preimage L.continuous
  rw [mem_map]
  refine mem_of_superset (ho.mem_nhds (hf x ht)) fun y hy => ?_
  exact hsub (hc.mem_of_tendsto (hf y) hy)
end

variable {f : S.Space → ℝ} {F : P.Ω → ℝ}

lemma nonneg (hf : L.Realizes f F) (hn : ∀ w, 0 ≤ f w) (x : P.Ω) : 0 ≤ F x :=
  ge_of_tendsto' (hf x) hn

lemma transfer_of_bounded (hf : L.Realizes f F) {K : ℝ} (hb : ∀ w, |f w| ≤ K) :
    Tendsto (S.expect f) sampleFilter (𝓝 (∫ x, F x ∂P.μ)) := by
  let f' : S.Space → Set.Icc (-K) K := fun w => ⟨f w, abs_le.mp (hb w)⟩
  let g := Ultrafilter.extend f'
  have h := L.tendsto (fun x => g x) (continuous_subtype_val.comp (continuous_ultrafilter_extend _))
  have h1 (w) : (g (pure w) : ℝ) = f w := by unfold g; rw [ultrafilter_extend_pure]
  have h2 (x) : (g (L.point x) : ℝ) = F x :=
    tendsto_nhds_unique (continuous_subtype_val.continuousAt.tendsto.comp
      (ultrafilter_extend_eq_iff.mp rfl)) (hf x)
  simpa only [h1, h2] using h

private lemma transfer_nonneg (hf : L.Realizes f F) (hn : ∀ w, 0 ≤ f w) (hu : S.UI f) :
    Integrable F P.μ ∧ Tendsto (S.expect f) sampleFilter (𝓝 (∫ x, F x ∂P.μ)) := by
  have hF := hf.nonneg hn
  have bound {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : |min x t| ≤ t := by
    rw [abs_of_nonneg (le_min hx ht)]
    exact min_le_right ..
  have ht {t : ℝ} (ht : 0 ≤ t) :
      Tendsto (S.expect (fun w => min (f w) t)) sampleFilter (𝓝 (∫ x, min (F x) t ∂P.μ)) :=
    (hf.comp (min · t) (continuous_id.min continuous_const)).transfer_of_bounded
      (fun w => bound (hn w) ht)
  have hi {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x => min (F x) t) P.μ :=
    .of_bound (hf.continuous.min continuous_const).aestronglyMeasurable t
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (bound (hF x) ht))
  have hi' (n : ℕ) := hi (Nat.cast_nonneg n)
  have hm (x) : Monotone (fun n : ℕ => min (F x) (n : ℝ)) :=
    fun _ _ h => min_le_min le_rfl (Nat.cast_le.mpr h)
  have hlim (x) : Tendsto (fun n : ℕ => min (F x) (n : ℝ)) atTop (𝓝 (F x)) :=
    tendsto_const_nhds.congr' <|
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F x))).mono
        fun _ h => (min_eq_left h).symm
  have hIF : Integrable F P.μ := by
    obtain ⟨C,hC⟩ := hu.bounded_expect
    refine ⟨hf.continuous.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hF)).mpr ?_⟩
    have hlim' := lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hi' n).aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (hm x h))
      (.of_forall fun x => (ENNReal.continuous_ofReal.tendsto _).comp (hlim x))
    refine lt_of_le_of_lt (le_of_tendsto' hlim' (b := ENNReal.ofReal C) ?_) ENNReal.ofReal_lt_top
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hi' n)
      (.of_forall fun x => le_min (hF x) (Nat.cast_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    refine le_of_tendsto (ht (Nat.cast_nonneg n)) <| hC.mono fun m hm' => ?_
    exact (S.expect_mono (fun w => (min_le_left ..).trans (le_abs_self _)) _).trans hm'
  refine ⟨hIF, tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a ha
    have h := integral_tendsto_of_tendsto_of_monotone hi' hIF (.of_forall hm) (.of_forall hlim)
    obtain ⟨n,hn'⟩ := (h.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(ht (Nat.cast_nonneg n)).eventually (lt_mem_nhds hn')] with m hm'
    exact hm'.trans_le (S.expect_mono (fun _ => min_le_left ..) _)
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    obtain ⟨t,ht',hu'⟩ := hu _ (sub_pos.mpr hba)
    have hb' := (integral_mono (hi ht') hIF (fun _ => min_le_left ..)).trans_lt hb
    filter_upwards [hu',(ht ht').eventually (gt_mem_nhds hb')] with n h h'
    have hh := add_lt_add_of_lt_of_le h' h
    rw [← S.expect_add, add_sub_cancel] at hh
    refine lt_of_le_of_lt (S.expect_mono ?_ _) hh
    intro w
    rw [abs_of_nonneg (hn w)]
    rcases min_choice (f w) t with h|h <;> rw [h]
    · exact le_add_of_nonneg_right (le_max_right ..)
    · exact sub_le_iff_le_add'.mp (le_max_left _ _)

private lemma integral_and_transfer (hf : L.Realizes f F) (hu : S.UI f) :
    Integrable F P.μ ∧ Tendsto (S.expect f) sampleFilter (𝓝 (∫ x, F x ∂P.μ)) := by
  have bound (x : ℝ) : |max x 0| ≤ |x| := by
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  obtain ⟨hi,h⟩ := (hf.comp (fun x => max x 0)
    (continuous_id.max continuous_const)).transfer_nonneg
      (fun _ => le_max_right ..) (hu.mono fun _ => bound _)
  obtain ⟨hi',h'⟩ := (hf.comp (fun x => max (-x) 0)
    (continuous_id.neg.max continuous_const)).transfer_nonneg
      (fun _ => le_max_right ..) (hu.mono fun _ => (bound _).trans_eq (abs_neg _))
  have id (x : ℝ) : max x 0 - max (-x) 0 = x := posPart_sub_negPart x
  have : F = fun x => max (F x) 0 - max (-(F x)) 0 := funext fun x => (id _).symm
  rw [this, integral_sub hi hi']
  refine ⟨hi.sub hi', (h.sub h').congr fun n => ?_⟩
  simp only [← S.expect_sub, id]

lemma integrable (hf : L.Realizes f F) (hu : S.UI f) : Integrable F P.μ :=
  (hf.integral_and_transfer hu).1

lemma transfer (hf : L.Realizes f F) (hu : S.UI f) :
    Tendsto (S.expect f) sampleFilter (𝓝 (∫ x, F x ∂P.μ)) :=
  (hf.integral_and_transfer hu).2

end Realizes

/-- Mean absolute error tending to zero forces *every* point to realize zero error. -/
lemma realizes_zero (L : Loeb S P) {f : S.Space → ℝ}
    (h : Tendsto (S.expect (fun w => |f w|)) sampleFilter (𝓝 0)) :
    L.Realizes f (fun _ => 0) := by
  classical
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [Real.dist_eq, sub_zero]
  let A := {u : Ultrafilter S.Space | {w | |f w| < ε} ∈ u}ᶜ
  have ha : IsClopen A := IsClopen.compl ⟨ultrafilter_isClosed_basic _, ultrafilter_isOpen_basic _⟩
  have ho := (ha.preimage L.continuous).isOpen
  have ht := L.tendsto (A.indicator (fun _ => ε)) (ha.continuous_indicator continuous_const)
  have he (x) : A.indicator (fun _ => ε) (L.point x) =
      (L.point ⁻¹' A).indicator (fun _ => ε) x :=
    (Set.indicator_comp_right (g := fun _ => ε) L.point).symm
  simp_rw [he, integral_indicator_const ε ho.measurableSet, smul_eq_mul] at ht
  by_contra hx
  have hp := ENNReal.toReal_pos (ho.measure_pos P.μ ⟨x,hx⟩).ne' (measure_ne_top _ _)
  refine (mul_pos hp hε).not_ge (le_of_tendsto_of_tendsto' ht h (S.expect_mono ?_))
  intro w
  by_cases hw : pure w ∈ A
  · rw [Set.indicator_of_mem hw]
    exact le_of_not_gt hw
  · rw [Set.indicator_of_notMem hw]
    exact abs_nonneg _

end Loeb
end OAI.NumberTheory.BSD.C05
