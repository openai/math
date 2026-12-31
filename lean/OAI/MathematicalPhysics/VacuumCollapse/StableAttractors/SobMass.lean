module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute summability and integrability estimates

Small calculus of bounds to justify linearity/interchanges while retaining constants.
Includes (rectangular) product estimates for absolute sums and Bochner integrals,
and mixed estimates via `MassSeries`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open MeasureTheory

namespace SumBd

variable {ι E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f : ι → E} {g : ι → F} {r s : ℝ}

theorem nonneg (h : SumBd f r) : 0 ≤ r := by simpa only [Finset.sum_empty] using h ∅

theorem each (h : SumBd f r) (i : ι) : ‖f i‖ ≤ r := by
  simpa only [Finset.sum_singleton] using h {i}

theorem summable_norm (h : SumBd f r) : Summable fun i => ‖f i‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) h

theorem summable [CompleteSpace E] (h : SumBd f r) : Summable f :=
  h.summable_norm.of_norm

theorem bound (h : SumBd f r) : ∑' i, ‖f i‖ ≤ r :=
  h.summable_norm.tsum_le_of_sum_le h

theorem le (h : SumBd f r) : ‖∑' i, f i‖ ≤ r :=
  (norm_tsum_le_tsum_norm h.summable_norm).trans h.bound

theorem of_tsum (hf : Summable fun i => ‖f i‖)
    (h : ∑' i, ‖f i‖ ≤ r) : SumBd f r :=
  fun t => (hf.sum_le_tsum t (fun _ _ => norm_nonneg _)).trans h

theorem of_abs (hf : Summable fun i => ‖f i‖) : SumBd f (∑' i, ‖f i‖) :=
  of_tsum hf le_rfl

theorem weaken (h : SumBd f r) (hrs : r ≤ s) : SumBd f s :=
  fun t => (h t).trans hrs

theorem mono (h : SumBd f r) (hfg : ∀ i, ‖g i‖ ≤ ‖f i‖) : SumBd g r :=
  fun t => (Finset.sum_le_sum fun i _ => hfg i).trans (h t)

theorem norm (h : SumBd f r) : SumBd (fun i => ‖f i‖) r :=
  h.mono fun _ => (norm_norm _).le

theorem of_nonneg {r : ℝ} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ t : Finset ι, ∑ i ∈ t, a i ≤ r) : SumBd a r := by
  simpa only [SumBd, Real.norm_of_nonneg (ha _)] using h

theorem zero : SumBd (fun _ : ι => (0 : E)) 0 := by
  simp [SumBd]

theorem add {f' : ι → E} (hf : SumBd f r) (hg : SumBd f' s) :
    SumBd (fun i => f i + f' i) (r + s) := by
  intro t
  apply (Finset.sum_le_sum fun i _ => norm_add_le (f i) (f' i)).trans
  rw [Finset.sum_add_distrib]
  exact add_le_add (hf t) (hg t)

theorem scale (h : SumBd f r) {c : ℝ} (hc : 0 ≤ c)
    (hfg : ∀ i, ‖g i‖ ≤ c * ‖f i‖) : SumBd g (c * r) := by
  intro t
  apply (Finset.sum_le_sum fun i _ => hfg i).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h t) hc

theorem comp (h : SumBd f r) {κ : Type*} {e : κ → ι} (he : Function.Injective e) :
    SumBd (fun i => f (e i)) r := by
  classical
  intro t
  simpa only [Finset.sum_image he.injOn] using h (t.image e)

theorem finite [Fintype ι] (h : ∑ i, ‖f i‖ ≤ r) : SumBd f r :=
  fun t => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
    (fun _ _ _ => norm_nonneg _)).trans h

variable {κ : Type*} {F' : ι × κ → E}

theorem prod (h : ∀ (t : Finset ι) (u : Finset κ),
    ∑ i ∈ t, ∑ j ∈ u, ‖F' (i, j)‖ ≤ r) : SumBd F' r := by
  classical
  intro t
  apply (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product
    (fun _ _ _ => norm_nonneg _)).trans
  rw [Finset.sum_product]
  exact h _ _

theorem bind {f : ι → F} (h : SumBd f r) (h' : ∀ i, SumBd (fun j => F' (i, j)) ‖f i‖) :
    SumBd F' r :=
  prod fun t u => (Finset.sum_le_sum fun i _ => h' i u).trans (h t)

theorem row (h : SumBd F' r) (i : ι) : SumBd (fun j => F' (i, j)) r :=
  h.comp fun _ _ => congrArg Prod.snd

theorem tsum (h : SumBd F' r) : SumBd (fun i => ∑' j, F' (i, j)) r := by
  intro t
  apply (Finset.sum_le_sum fun i _ => norm_tsum_le_tsum_norm (h.row i).summable_norm).trans
  have hs := h.summable_norm
  apply (hs.prod.sum_le_tsum _ (fun _ _ => tsum_nonneg (fun _ => norm_nonneg _))).trans
  rw [← hs.tsum_prod]
  exact h.bound

end SumBd

variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure α} {f : α → E} {g : α → F} {r s : ℝ}

theorem integral_count_eq [Countable α] [MeasurableSingletonClass α]
    [NormedSpace ℝ E] [CompleteSpace E] (h : Integrable f Measure.count) :
    ∫ x, f x ∂Measure.count = ∑' x, f x := by
  rw [integral_countable h]
  simp [measureReal_def]

namespace Mass

theorem of_integrable (h : Integrable f μ) : Mass μ f (∫ x, ‖f x‖ ∂μ) :=
  ⟨h, le_rfl⟩

theorem nonneg (h : Mass μ f r) : 0 ≤ r :=
  (integral_nonneg (fun _ => norm_nonneg _)).trans h.bound

theorem le [NormedSpace ℝ E] (h : Mass μ f r) : ‖∫ x, f x ∂μ‖ ≤ r :=
  (norm_integral_le_integral_norm f).trans h.bound

theorem weaken (h : Mass μ f r) (hrs : r ≤ s) : Mass μ f s :=
  ⟨h.int, h.bound.trans hrs⟩

theorem of_lintegral (hf : AEStronglyMeasurable f μ) (hr : 0 ≤ r)
    (h : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal r) : Mass μ f r :=
  have hi : Integrable f μ := ⟨hf, h.trans_lt ENNReal.ofReal_lt_top⟩
  ⟨hi, (ENNReal.ofReal_le_ofReal_iff hr).mp
    ((ofReal_integral_norm_eq_lintegral_enorm hi).trans_le h)⟩

theorem count_iff [Countable α] [MeasurableSingletonClass α] :
    Mass Measure.count f r ↔ SumBd f r := by
  constructor
  · intro h
    exact SumBd.of_tsum (integrable_count_iff.mp h.int)
      ((integral_count_eq h.int.norm) ▸ h.bound)
  · intro h
    have hi := integrable_count_iff.mpr h.summable_norm
    exact ⟨hi, (integral_count_eq hi.norm).trans_le h.bound⟩

theorem mono_ae (h : Mass μ f r) (hg : AEStronglyMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) : Mass μ g r :=
  have hi := h.int.mono hg hfg
  ⟨hi, (integral_mono_ae hi.norm h.int.norm hfg).trans h.bound⟩

theorem mono (h : Mass μ f r) (hg : AEStronglyMeasurable g μ)
    (hfg : ∀ x, ‖g x‖ ≤ ‖f x‖) : Mass μ g r :=
  h.mono_ae hg (Filter.Eventually.of_forall hfg)

theorem norm (h : Mass μ f r) : Mass μ (fun x => ‖f x‖) r :=
  h.mono h.int.norm.aestronglyMeasurable (fun _ => (norm_norm _).le)

theorem congr (h : Mass μ f r) {f' : α → E} (he : f =ᵐ[μ] f') : Mass μ f' r :=
  h.mono_ae (h.int.congr he).aestronglyMeasurable (he.mono fun _ hx => hx ▸ le_rfl)

theorem of_nonneg {a : α → ℝ} (ha : ∀ x, 0 ≤ a x) (hi : Integrable a μ)
    (hb : ∫ x, a x ∂μ ≤ r) : Mass μ a r :=
  ⟨hi, by simpa only [Real.norm_of_nonneg (ha _)] using hb⟩

theorem zero : Mass μ (fun _ => (0 : E)) 0 :=
  ⟨integrable_zero _ _ _, by simp⟩

theorem const [IsFiniteMeasure μ] (x : E) :
    Mass μ (fun _ => x) (μ.real Set.univ * ‖x‖) :=
  ⟨integrable_const x, by rw [integral_const, smul_eq_mul]⟩

theorem add {f' : α → E} (hf : Mass μ f r) (hg : Mass μ f' s) :
    Mass μ (fun x => f x + f' x) (r+s) := by
  refine ⟨hf.int.add hg.int, ?_⟩
  apply (integral_mono (hf.int.add hg.int).norm (hf.int.norm.add hg.int.norm)
    (fun x => norm_add_le (f x) (f' x))).trans
  exact (integral_add hf.int.norm hg.int.norm).trans_le (add_le_add hf.bound hg.bound)

theorem scale_ae (h : Mass μ f r) {c : ℝ} (hc : 0 ≤ c)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ᵐ x ∂μ, ‖g x‖ ≤ c * ‖f x‖) :
    Mass μ g (c*r) := by
  have h' : Mass μ (fun x => c * ‖f x‖) (c*r) := by
    apply of_nonneg (fun _ => mul_nonneg hc (norm_nonneg _)) (h.int.norm.const_mul c)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.bound hc
  exact h'.mono_ae hg (hfg.mono fun _ hx => hx.trans (le_abs_self _))

theorem scale (h : Mass μ f r) {c : ℝ} (hc : 0 ≤ c)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ x, ‖g x‖ ≤ c * ‖f x‖) :
    Mass μ g (c*r) :=
  h.scale_ae hc hg (Filter.Eventually.of_forall hfg)

theorem restrict (h : Mass μ f r) (s : Set α) : Mass (μ.restrict s) f r :=
  ⟨h.int.restrict, (setIntegral_le_integral h.int.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans h.bound⟩

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν] [SFinite μ]
  {F' : α × β → E}

theorem bind (h : Mass μ g r) (hm : AEStronglyMeasurable F' (μ.prod ν))
    (h' : ∀ᵐ x ∂μ, Mass ν (fun y => F' (x, y)) ‖g x‖) :
    Mass (μ.prod ν) F' r := by
  have hb : Mass μ (fun x => ∫ y, ‖F' (x, y)‖ ∂ν) r :=
    h.mono_ae hm.norm.integral_prod_right' (h'.mono fun x hx => hx.norm.le)
  have hi := (integrable_prod_iff hm).mpr ⟨h'.mono (fun _ hx => hx.int), hb.int⟩
  exact ⟨hi, (integral_prod _ hi.norm).trans_le ((le_abs_self _).trans hb.le)⟩

theorem integral [NormedSpace ℝ E] (h : Mass (μ.prod ν) F' r) :
    Mass μ (fun x => ∫ y, F' (x, y) ∂ν) r := by
  refine ⟨h.int.integral_prod_left, ?_⟩
  apply (integral_mono h.int.integral_prod_left.norm h.int.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans
  exact (integral_prod _ h.int.norm).symm.trans_le h.bound

end Mass

/-! ### Mixed estimates -/

/-- Joint absolute bound for interchanging a series with an integral. -/
structure MassSeries {ι : Type*} (μ : Measure α) (f : ι → α → E) (r : ℝ) : Prop where
  int : ∀ i, Integrable (f i) μ
  bound : SumBd (fun i => ∫ x, ‖f i x‖ ∂μ) r

variable {ι : Type*} {F' : ι → α → E}

theorem SumBd.massSeries {a : ι → F} (h : SumBd a r) (h' : ∀ i, Mass μ (F' i) ‖a i‖) :
    MassSeries μ F' r :=
  ⟨fun i => (h' i).int, h.mono (fun i => (h' i).norm.le)⟩

/-- A bound by summing pointwise before integrating also works. -/
theorem Mass.massSeries (h : Mass μ g r)
    (hm : ∀ i, AEStronglyMeasurable (F' i) μ)
    (h' : ∀ᵐ x ∂μ, SumBd (fun i => F' i x) ‖g x‖) :
    MassSeries μ F' r := by
  have hi i := (h.mono_ae (hm i) (h'.mono fun _ hx => hx.each i)).int
  refine ⟨hi, SumBd.of_nonneg (fun _ => integral_nonneg fun x => norm_nonneg _) ?_⟩
  intro t
  rw [← integral_finsetSum _ fun i _ => (hi i).norm]
  exact (integral_mono_ae (integrable_finsetSum _ fun i _ => (hi i).norm)
    h.int.norm (h'.mono fun _ hx => hx t)).trans h.bound

namespace MassSeries

theorem integral [NormedSpace ℝ E] (h : MassSeries μ F' r) :
    SumBd (fun i => ∫ x, F' i x ∂μ) r :=
  h.bound.mono (fun _ => (norm_integral_le_integral_norm _).trans (le_abs_self _))

variable [Countable ι]

theorem interchange [NormedSpace ℝ E] (h : MassSeries μ F' r) :
    (∫ x, ∑' i, F' i x ∂μ) = ∑' i, ∫ x, F' i x ∂μ :=
  (hasSum_integral_of_summable_integral_norm h.int h.bound.summable).tsum_eq.symm

theorem lintegral_bound (h : MassSeries μ F' r) :
    (∫⁻ x, ∑' i, ‖F' i x‖ₑ ∂μ) ≤ ENNReal.ofReal r := by
  rw [lintegral_tsum (fun i => (h.int i).aestronglyMeasurable.enorm)]
  apply (tsum_congr (fun i => (ofReal_integral_norm_eq_lintegral_enorm (h.int i)).symm)).trans_le
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (fun _ => norm_nonneg _))
    h.bound.summable]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h.bound.le)

theorem ae (h : MassSeries μ F' r) : ∀ᵐ x ∂μ, Summable fun i => ‖F' i x‖ :=
  (ae_lt_top' (.tsum fun i => (h.int i).aestronglyMeasurable.enorm)
    (h.lintegral_bound.trans_lt ENNReal.ofReal_lt_top).ne).mono
      fun _ hx => tsum_enorm_ne_top_iff_summable_norm.mp hx.ne

theorem tsum [CompleteSpace E] (h : MassSeries μ F' r) :
    Mass μ (fun x => ∑' i, F' i x) r :=
  .of_lintegral (.tsum fun i => (h.int i).aestronglyMeasurable)
    h.bound.nonneg ((lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans h.lintegral_bound)

end MassSeries

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
