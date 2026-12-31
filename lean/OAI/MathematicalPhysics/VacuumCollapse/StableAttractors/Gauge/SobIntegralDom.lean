module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassGauge
public import Mathlib.MeasureTheory.Integral.Prod -- retained for import compatibility
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

/-!
# Absolute sum and integral estimates in a gauge

Main tool: pointwise estimates (at **every sequence** of points) yield
absolute sum/integral estimates upon comparison with a majorant
(`SumDom.scale`, `MassDom.scale_on`); using the gauge on both levels
works thanks to a uniformization lemma.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open MeasureTheory Filter

variable {G : Gauge} {r s : ℋ ℝ}

private lemma uniform {ι F : Type*} [SeminormedAddCommGroup F] (g : ℋ (ι → F))
    (a : ℋ (ι → ℝ)) (s : ℋ ℝ) (p : ℋ (ι → Prop))
    (h : ∀ i : ℋ ι, Ev (p i) → G.Dom (g i) (a i * s)) :
    ∃ c : ℋ ℝ, G.Dom c s ∧ Ev (0 ≤ c ∧ ∀ i, p i → ‖g i‖ ≤ c * |a i|) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, Dom.zero, by evt []; exact ⟨le_rfl, fun i => isEmptyElim i⟩⟩
  obtain ⟨b, hb, hu⟩ := Dom.uniform (x := g) (a := fun i => a i * s) (p := p) h
  refine ⟨b*|s|, ?_, ?_⟩
  · simpa only [one_mul] using hb.mul_real (Dom.refl (a := s)).abs_left
  · evt [hu]
    exact ⟨mul_nonneg (le_trans zero_le_one hu.1) (abs_nonneg _), fun i hp =>
      (hu.2 i hp).trans_eq (by rw [abs_mul]; ac_rfl)⟩

namespace SumDom
variable {ι E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f : ℋ (ι → E)} {g : ℋ (ι → F)}

theorem root (h : G.SumDom f r) : Ev (SumBd f (∑' i, ‖f i‖)) := by
  evt [h.abs] with hi; exact SumBd.of_abs hi

theorem of_sumBd (h : Ev (SumBd f r)) : G.SumDom f r := by
  refine ⟨?_, Dom.of_le ?_⟩
  · evt [h]; exact h.summable_norm
  · evt [h]
    rw [Real.norm_of_nonneg (by positivity)]
    exact h.bound.trans (le_abs_self _)

theorem trans (h : G.SumDom f r) (hrs : G.Dom r s) : G.SumDom f s := by
  exact ⟨h.abs, h.bound.trans hrs⟩

theorem summable [CompleteSpace E] (h : G.SumDom f r) : Ev (Summable f) := by
  evt [h.root] with h'; exact h'.summable

theorem dom (h : G.SumDom f r) : G.Dom (∑' i, f i) r := by
  apply h.bound.mono_left
  evt [h.root] with h'
  exact h'.le.trans (le_abs_self _)

theorem sum (h : G.SumDom f r) (t : ℋ (Finset ι)) : G.Dom (∑ i ∈ t, f i) r := by
  apply h.bound.mono_left
  evt [h.root] with h'
  exact (norm_sum_le ..).trans ((h' _).trans (le_abs_self _))

theorem scale (h : G.SumDom f r) (s : ℋ ℝ) (hfg : ∀ i : ℋ ι, G.Dom (g i) (‖f i‖ * s)) :
    G.SumDom g (r*s) := by
  obtain ⟨c, hc, hu⟩ := uniform g (fun i => ‖f i‖) s (fun _ => True)
    (fun i _ => hfg i)
  refine (of_sumBd ?_).trans (h.bound.mul_real hc)
  evt [h.root, hu] with h' hu
  rw [mul_comm _ c]
  exact h'.scale hu.1 (fun i => by simpa using hu.2 i trivial)

theorem norm (h : G.SumDom f r) : G.SumDom (fun i => ‖f i‖) r := by
  refine (of_sumBd ?_).trans h.bound
  evt [h.root] with h'; exact h'.norm

theorem of_support {t : ℋ (Finset ι)} (hs : Ev (Function.support f ⊆ (t : Set ι)))
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → G.Dom (f i) r) :
    G.SumDom f ((t.card : ℝ)*r) := by
  obtain ⟨c, hc, hu⟩ := uniform f (fun _ => 1) r (fun i => i ∈ t) (by simpa only [one_mul] using h)
  refine (of_sumBd ?_).trans (hc.mul_left _)
  evt [hs, hu]
  have e : HasSum (fun i => ‖f i‖) (∑ i ∈ t, ‖f i‖) := hasSum_sum_of_ne_finset_zero fun i hi => by
    rw [Function.notMem_support.mp (Set.notMem_subset hs hi), norm_zero]
  apply SumBd.of_tsum e.summable (e.tsum_eq.trans_le _)
  simpa using Finset.sum_le_sum hu.2

end SumDom

namespace MassDom
variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : ℋ (Measure α)} {f : ℋ (α → E)} {g : ℋ (α → F)}

theorem root (h : G.MassDom μ f r) : Ev (Mass μ f (∫ i, ‖f i‖ ∂μ)) := by
  evt [h.int] with hi; exact Mass.of_integrable hi

theorem of_mass (h : Ev (Mass μ f r)) : G.MassDom μ f r := by
  refine ⟨?_, Dom.of_le ?_⟩
  · evt [h]; exact h.int
  · evt [h]
    rw [Real.norm_of_nonneg (by positivity)]
    exact h.bound.trans (le_abs_self _)

theorem trans (h : G.MassDom μ f r) (hrs : G.Dom r s) : G.MassDom μ f s := by
  exact ⟨h.int, h.bound.trans hrs⟩

theorem congr {g : ℋ (α → E)} (h : G.MassDom μ f r) (he : Ev (f =ᵐ[μ] g)) :
    G.MassDom μ g r := by
  refine (of_mass ?_).trans h.bound
  evt [he, h.root] with he h'
  exact h'.congr he

theorem dom [NormedSpace ℝ E] (h : G.MassDom μ f r) : G.Dom (∫ x, f x ∂μ) r := by
  apply h.bound.mono_left
  evt [h.root] with h'
  exact h'.le.trans (le_abs_self _)

theorem scale_on (h : G.MassDom μ f r) (s : ℋ ℝ) (hm : Ev (AEStronglyMeasurable g μ))
    {p : ℋ (α → Prop)} (hp : Ev (∀ᵐ x ∂μ, p x))
    (hfg : ∀ x : ℋ α, Ev (p x) → G.Dom (g x) (‖f x‖ * s)) :
    G.MassDom μ g (r*s) := by
  obtain ⟨c, hc, hu⟩ := uniform g (fun i => ‖f i‖) s p hfg
  refine (of_mass ?_).trans (h.bound.mul_real hc)
  evt [h.root, hu, hm, hp] with h' hu hm hp
  rw [mul_comm _ c]
  apply h'.scale_ae hu.1 hm
  filter_upwards [hp] with x hx
  simpa using hu.2 x hx

theorem scale (h : G.MassDom μ f r) (s : ℋ ℝ) (hm : Ev (AEStronglyMeasurable g μ))
    (hfg : ∀ x : ℋ α, G.Dom (g x) (‖f x‖ * s)) :
    G.MassDom μ g (r*s) := by
  exact h.scale_on s hm (p := fun _ => True) (by evt []; simp) (fun x _ => hfg x)

theorem mono (h : G.MassDom μ f r) (hm : Ev (AEStronglyMeasurable g μ))
    (hfg : ∀ x : ℋ α, G.Dom (g x) ‖f x‖) : G.MassDom μ g r := by
  simpa only [mul_one] using h.scale 1 hm (by simpa only [mul_one] using hfg)

theorem add {g : ℋ (α → E)} (h : G.MassDom μ f r) (hg : G.MassDom μ g r) :
    G.MassDom μ (fun x => f x + g x) r := by
  refine (of_mass ?_).trans (h.bound.add hg.bound)
  evt [h.root, hg.root] with h' hg'
  exact h'.add hg'

theorem restrict (h : G.MassDom μ f r) (t : ℋ (Set α)) :
    G.MassDom (μ.restrict t) f r := by
  refine (of_mass ?_).trans h.bound
  evt [h.root] with h'; exact h'.restrict _

theorem finite_on (hμ : Ev (IsFiniteMeasure μ)) (hm : Ev (AEStronglyMeasurable f μ))
    {p : ℋ (α → Prop)} (hp : Ev (∀ᵐ x ∂μ, p x))
    (h : ∀ x : ℋ α, Ev (p x) → G.Dom (f x) r) :
    G.MassDom μ f (μ.real Set.univ * r) := by
  have H : G.MassDom μ (fun _ => (1:ℝ)) (μ.real Set.univ) := by
    apply of_mass
    evt [hμ]
    simpa using Mass.const (μ := μ) (1:ℝ)
  exact H.scale_on r hm hp (by simpa only [norm_one, one_mul] using h)

theorem finite (hμ : Ev (IsFiniteMeasure μ)) (hm : Ev (AEStronglyMeasurable f μ))
    (h : ∀ x : ℋ α, G.Dom (f x) r) :
    G.MassDom μ f (μ.real Set.univ * r) := by
  exact finite_on hμ hm (p := fun _ => True) (by evt []; simp) (fun x _ => h x)

theorem of_support {t : ℋ (Set α)} (ht : Ev (MeasurableSet t)) (hμ : Ev (μ t ≠ ⊤))
    (hm : Ev (AEStronglyMeasurable f μ)) (hs : Ev (Function.support f ⊆ t))
    (h : ∀ x : ℋ α, Ev (x ∈ t) → G.Dom (f x) r) :
    G.MassDom μ f (μ.real t * r) := by
  obtain ⟨c, hc, hu⟩ := uniform f (fun _ => 1) r (fun i => i ∈ t) (by simpa only [one_mul] using h)
  refine (of_mass ?_).trans (hc.mul_left _)
  evt [ht, hμ, hm, hs, hu]
  have hc' := hu.1
  have H : Mass μ (t.indicator fun _ => c) (μ.real t * c) := by
    apply Mass.of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => hc') _)
    · exact (integrableOn_const hμ).integrable_indicator ht
    · rw [integral_indicator ht, setIntegral_const, smul_eq_mul]
  apply H.mono hm
  intro x
  by_cases hx : x ∈ t
  · simpa [hx, Real.norm_of_nonneg hc'] using hu.2 x hx
  · rw [Function.notMem_support.mp (Set.notMem_subset hs hx), norm_zero]
    exact norm_nonneg _

end MassDom

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
