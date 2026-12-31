module

public import OAI.NumberTheory.Langlands.Profile.WeightedLimits
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Sharp convolution via iid increments: walk lemma

As in stabilization:restriction-convolution, with square roots / optimization deferred
(the energy barrier induction uses linear perspective bounds throughout).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Law

open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

open ProbabilityTheory
open Profile (WTendsto WLowerSemicontinuous)

def Young (z x y : ℝ≥0∞) : Prop :=
  ∀ a : ℝ≥0, 0 < a → z ≤ (↑a + 1) * (↑(a⁻¹) * x + y : ℝ≥0∞)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A distribution of profiles with a prescribed mean. -/
structure Samples (μ : Measure X) (W : X → Profile G) (v : Profile G) : Prop where
  continuous : ∀ z, WTendsto W (𝓝 z) (W z)
  measurable : Measurable (fun p : X × TimeGroup G ↦ W p.1 p.2)
  bdd : ∃ b : Profile G, ∀ᵐ z ∂μ, W z ≤ b
  mean (x) : (∫ z, W z x ∂μ) = v x

/-- Restriction-type expected cost bound for a single random step. -/
def StepBound (μ : Measure X) (W : X → Profile G) (E : Profile G → ℝ≥0∞)
    (P : Profile G → Prop) (B C : ℝ≥0∞) : Prop :=
  ∀ f, P f → ∀ a d : ℝ≥0, 0 < a → 0 < d →
    (∫⁻ z, E (f + d • W z) ∂μ) ≤
    (a + d) * (↑(a⁻¹) * E f + d * B) + d^2 * C

namespace Samples

variable [IsProbabilityMeasure μ]

abbrev trials (μ : Measure X) [IsProbabilityMeasure μ] :=
  Measure.infinitePi fun _ : ℕ ↦ μ

omit [TopologicalSpace X] in
private theorem resample (n : ℕ) :
    MeasurePreserving (fun p ↦ update p.1 n p.2) ((trials μ).prod μ) (trials μ) := by
  have hm : Measurable fun p : (ℕ → X) × X ↦ update p.1 n p.2 := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  have hp : (fun p : (ℕ → X) × X ↦ update p.1 n p.2) ⁻¹' (s : Set ℕ).pi t =
      (s.erase n : Set ℕ).pi t ×ˢ {x | n ∈ s → x ∈ t n} := by
    ext ⟨f, x⟩
    constructor
    · intro (h : update f n x ∈ (s : Set ℕ).pi t)
      refine ⟨fun i hi ↦ ?_, fun hn ↦ by simpa using h n hn⟩
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      simpa [hne] using h i hi
    · rintro ⟨h, hx : n ∈ s → x ∈ t n⟩ i hi
      change update f n x i ∈ t i
      by_cases he : i = n
      · subst i; simpa using hx hi
      · rw [update_of_ne he]; exact h i (Finset.mem_erase.mpr ⟨he, hi⟩)
  rw [Measure.map_apply hm (.pi s.countable_toSet (fun i _ ↦ ht i)), hp,
    Measure.prod_prod, trials, Measure.infinitePi_pi _ (fun i _ ↦ ht i)]
  by_cases hn : n ∈ s
  · simpa [hn] using s.prod_erase_mul (fun i ↦ μ (t i)) hn
  · simp [hn]

variable {W : X → Profile G} {v : Profile G}

omit [TopologicalSpace X] [IsProbabilityMeasure μ] in
private theorem iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ → Ω → X}
    (he : ∀ i, MeasurePreserving (r i) P μ)
    {F : X → ℝ} (hw : Measurable F) (hi : Integrable F μ)
    (hind : iIndepFun (fun i z ↦ F (r i z)) P) :
    ∀ᵐ z ∂P,
      Tendsto (fun n ↦ (∑ i ∈ Finset.range n, F (r i z)) / (n : ℝ))
        atTop (𝓝 (∫ t, F t ∂μ)) := by
  have hm i : Measurable (fun z ↦ F (r i z)) :=
    hw.comp (he i).measurable
  have hl i : IdentDistrib (fun z ↦ F (r i z)) F P μ :=
    ⟨(hm i).aemeasurable, hw.aemeasurable,
      (Measure.map_map hw (he i).measurable).symm.trans (by rw [(he i).map_eq])⟩
  rw [← (hl 0).integral_eq]
  exact strong_law_ae_real (fun i z ↦ F (r i z))
    ((he 0).integrable_comp_of_integrable hi)
    (fun _ _ hij ↦ hind.indepFun hij)
    (fun i ↦ (hl i).trans (hl 0).symm)

private theorem strong_law_one (hs : Samples μ W v) (x : TimeGroup G) :
    ∀ᵐ z ∂trials μ,
      Tendsto (fun n ↦ (∑ i ∈ Finset.range n, W (z i) x) / (n : ℝ)) atTop (𝓝 (v x)) := by
  have hw : Measurable (fun z ↦ W z x) := hs.measurable.comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun z ↦ W z x) μ := by
    obtain ⟨b, hb⟩ := hs.bdd
    exact .of_bound hw.aestronglyMeasurable (b x) (hb.mono fun z hz ↦
      (Profile.norm_apply _ _).le.trans (hz x))
  rw [← hs.mean]
  exact iid (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ)) hw hi
    (iIndepFun_infinitePi (fun _ ↦ hw))

def walk (W : X → Profile G) (n : ℕ) (z : ℕ → X) : Profile G :=
  ∑ i ∈ Finset.range n, W (z i)

def δ (n : ℕ) : ℝ≥0 := (n : ℝ≥0)⁻¹

theorem strong_law (hs : Samples μ W v) :
    ∀ᵐ z ∂trials μ, WTendsto (fun n ↦ δ n • walk W n z) atTop v := by
  have hl : ∀ᵐ z ∂trials μ, ∀ᵐ x ∂kappa G,
      Tendsto (fun n ↦ (∑ i ∈ Finset.range n, W (z i) x) / (n : ℝ) - v x) atTop (𝓝 0) := by
    rw [Measure.ae_ae_comm]
    · exact .of_forall fun x ↦ (hs.strong_law_one x).mono fun _ h ↦ tendsto_sub_nhds_zero_iff.mpr h
    · apply measurableSet_tendsto
      intro n
      exact ((Finset.measurable_fun_sum _ fun i _ ↦ hs.measurable.comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).div_const _).sub
        (v.measurable.comp measurable_snd)
  obtain ⟨b, hb⟩ := hs.bdd
  have hb' : ∀ᵐ z ∂trials μ, ∀ i, W (z i) ≤ b := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval_infinitePi (fun _ ↦ μ) i).quasiMeasurePreserving.ae hb
  filter_upwards [hl, hb'] with z hz hzb
  apply Profile.WTendsto.of_dominated b
  · exact hz.mono fun _ h ↦ by
      simpa [δ, walk, div_eq_inv_mul] using tendsto_sub_nhds_zero_iff.mp h
  · filter_upwards [eventually_gt_atTop 0] with n hn x
    simp only [δ, Profile.smul_apply, walk, Profile.sum_apply, NNReal.coe_inv,
      NNReal.coe_natCast]
    rw [inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ))]
    exact (Finset.sum_le_sum fun i _ ↦ hzb i x).trans (by simp)

variable [SecondCountableTopology X] [OpensMeasurableSpace X]
  {E : Profile G → ℝ≥0∞} {P : Profile G → Prop} {B C : ℝ≥0∞} {f : Profile G}

section
variable (hs : Samples μ W v) (hl : WLowerSemicontinuous E)

include hs hl

omit [IsProbabilityMeasure μ] in
private theorem measurable_walk (f : Profile G) (d : ℝ≥0) (n : ℕ) :
    Measurable (fun z ↦ E (f + d • walk W n z)) := by
  refine (hl.comp fun z ↦ .add .const (.const_smul (.sum ?_) d)).measurable
  intro i _ s
  exact (hs.continuous (z i) s).comp ((continuous_apply i).tendsto z)

variable (hp : StepBound μ W E P B C)
  (hc : ∀ g z (d : ℝ≥0), P g → P (g + d • W z)) (hf : P f)

include hp hc hf

def expected (μ : Measure X) [IsProbabilityMeasure μ] (W : X → Profile G)
    (E : Profile G → ℝ≥0∞) (f : Profile G) (d : ℝ≥0) (n : ℕ) :=
  ∫⁻ z, E (f + d • walk W n z) ∂trials μ

private theorem walk_succ (n : ℕ) {a d : ℝ≥0} (ha : 0 < a) (hd : 0 < d) :
    expected μ W E f d (n+1) ≤
      (a + d) * (↑(a⁻¹) * expected μ W E f d n + d * B) + d^2 * C := by
  have hs' k z :
      f + d • walk W (k+1) z = (f + d • walk W k z) + d • W (z k) := by
    simp [walk, Finset.sum_range_succ, smul_add, add_assoc]
  have hh k z : P (f + d • walk W k z) := by
    induction k with
    | zero => simpa [walk]
    | succ k ih => rw [hs']; exact hc _ _ _ ih
  have hupd z x : walk W n (update z n x) = walk W n z :=
    Finset.sum_congr rfl fun i hi ↦ by rw [update_of_ne (Finset.mem_range.mp hi).ne]
  have hm := hs.measurable_walk hl f d
  unfold expected
  rw [← (resample n).lintegral_comp (hm _), lintegral_prod]
  case hf => exact ((hm _).comp (resample (μ := μ) n).measurable).aemeasurable
  simp only [hs', hupd, update_self]
  apply (lintegral_mono fun z ↦ hp _ (hh n z) a d ha hd).trans
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by
      exact (measurable_const.mul (hm n)).add_const _),
    lintegral_add_right _ measurable_const, lintegral_const_mul _ (hm _)]
  simp

private theorem walk_bound {a d : ℝ≥0} (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    expected μ W E f d n ≤
      (a + n*d) * (↑(a⁻¹) * E f + n*d * (B + d * ↑(a⁻¹) * C)) := by
  let B' := B + d * ↑(a⁻¹) * C
  change _ ≤ _ * (_ + _ * B')
  induction n with
  | zero =>
    simp only [expected, walk, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero,
      lintegral_const, measure_univ, mul_one, Nat.cast_zero, zero_mul]
    rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ ha.ne', ENNReal.coe_one, one_mul]
  | succ n ih =>
    let t : ℝ≥0 := a + n*d
    have ht : 0 < t := by unfold t; positivity
    have ht' : (t : ℝ≥0∞) = a + n*d := by simp [t]
    have he : (d : ℝ≥0∞)^2 * C ≤ (t + d) * (d^2 * ↑(a⁻¹) * C) := calc
      _ = (a : ℝ≥0∞) * (d^2 * ↑(a⁻¹) * C) := by
        rw [mul_comm ((d : ℝ≥0∞)^2) ↑(a⁻¹), ← mul_assoc, ← mul_assoc,
          ← ENNReal.coe_mul, mul_inv_cancel₀ ha.ne', ENNReal.coe_one, one_mul]
      _ ≤ _ := by rw [ht']; gcongr; exact le_self_add.trans le_self_add
    apply (hs.walk_succ hl hp hc hf n ht hd).trans
    apply (add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_right ih _) le_rfl) _) he).trans
    rw [← ht', ← mul_assoc (↑(t⁻¹) : ℝ≥0∞), ← ENNReal.coe_mul, inv_mul_cancel₀ ht.ne',
      ENNReal.coe_one, one_mul, ht', Nat.cast_succ]
    unfold B'
    exact le_of_eq (by ring)

theorem young (hC : C ≠ ∞) : Young (E (f + v)) (E f) B := by
  have hlower : E (f + v) ≤ liminf (fun n ↦ expected μ W E f (δ n) n) atTop := calc
    _ = ∫⁻ _z, E (f + v) ∂trials μ := by simp
    _ ≤ ∫⁻ z, liminf (fun n ↦ E (f + δ n • walk W n z)) atTop ∂trials μ :=
      lintegral_mono_ae (hs.strong_law.mono fun _ hz ↦ hl.le_liminf (.add .const hz))
    _ ≤ _ := lintegral_liminf_le (fun n ↦ hs.measurable_walk hl f (δ n) n)
  intro a ha
  let F (x : ℝ≥0∞) := (a + 1) * (↑(a⁻¹) * E f + (B + x * ↑(a⁻¹) * C))
  have hδ : Tendsto (fun n ↦ (δ n : ℝ≥0∞)) atTop (𝓝 0) :=
    ENNReal.tendsto_coe.mpr (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hF : Continuous F :=
    (ENNReal.continuous_const_mul (by finiteness)).comp (continuous_const.add (continuous_const.add
      ((ENNReal.continuous_mul_const hC).comp (ENNReal.continuous_mul_const (by finiteness)))))
  rw [show (a + 1) * (↑(a⁻¹) * E f + B) = F 0 from by simp [F], ← ((hF.tendsto _).comp hδ).liminf_eq]
  refine hlower.trans (liminf_le_liminf ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (n : ℝ≥0∞) * δ n = 1 := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, δ,
      mul_inv_cancel₀ (by positivity : (n : ℝ≥0) ≠ 0), ENNReal.coe_one]
  simpa only [he, one_mul] using! hs.walk_bound hl hp hc hf ha
    (show 0 < δ n by unfold δ; positivity) n

end
end Samples
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Law
