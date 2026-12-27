module
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.Support

/-!
# Simultaneous versions on continuous tests
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Test
open MeasureTheory Topology TopologicalSpace Set Filter
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
public lemma cutoff {s : Set X} (hs : IsCompact s) :
    ∃ f : C_c(X,ℝ), 0 ≤ f ∧ ∀ x ∈ s, f x = 1 := by
  obtain ⟨f,h,_,hc,r⟩ := exists_continuous_one_zero_of_isCompact hs isClosed_empty (by simp)
  exact ⟨⟨f,hc⟩, fun x => (r x).1, fun _ hx => h hx⟩

/-- A uniform order bound for the error. -/
def Gap {V : Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]
    (f g b : V) (δ : ℝ) : Prop :=
  f - g ≤ δ • b ∧ g - f ≤ δ • b

def Rich (tests : ℕ → C_c(X,ℝ)) : Prop :=
  ∀ f, ∃ i, ∀ δ > (0:ℝ), ∃ j, Gap f (tests j) (tests i) δ

lemma rich : ∃ tests : ℕ → C_c(X,ℝ), Rich tests := by
  let K := CompactExhaustion.choice X
  choose b nn one using fun n => cutoff (K.isCompact n)
  let dense := denseSeq C(X,ℝ)
  let bank : ℕ ⊕ (ℕ × ℕ) → C_c(X,ℝ)
    | .inl n => b n
    | .inr (n,m) =>
      ⟨(b n).toContinuousMap * dense m, (b n).hasCompactSupport.mul_right⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ ⊕ (ℕ × ℕ))
  use bank ∘ e
  intro f
  obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  obtain ⟨i,hi⟩ := he (.inl n)
  refine ⟨i, fun δ hδ => ?_⟩
  have ht : Tendsto (fun g => g) (𝓝 f.toContinuousMap) (𝓝 f.toContinuousMap) := tendsto_id
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at ht
  have evt := Metric.tendstoUniformlyOn_iff.mp (ht _ (b n).hasCompactSupport) δ hδ
  obtain ⟨_,close,m,rfl⟩ := mem_closure_iff_nhds.mp (denseRange_denseSeq C(X,ℝ) _) _ evt
  obtain ⟨j,hj⟩ := he (.inr (n,m))
  use j
  rw [Function.comp_apply, Function.comp_apply, hi, hj]
  have bound (x) : |f x - b n x * dense m x| ≤ δ * b n x := by
    have e : b n x * f x = f x := by
      by_cases hz : f x = 0
      · rw [hz,mul_zero]
      · rw [one n x (hn (subset_closure hz)), one_mul]
    have hx : 0 ≤ b n x := nn n x
    rw [← e, ← mul_sub, abs_mul, abs_of_nonneg hx, mul_comm δ]
    rcases hx.eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (close x (subset_closure h.ne')).le hx
  exact ⟨fun x => (le_abs_self _).trans (bound x), fun x => (le_abs_self _).trans
    ((abs_sub_comm _ _).trans_le (bound x))⟩

variable {V W : Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]
  [AddCommGroup W] [PartialOrder W] [Module ℝ W]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma Gap.map {x y b : V} {δ} (h : Gap x y b δ) (A : V →ₚ[ℝ] W) :
    Gap (A x) (A y) (A b) δ := by
  simpa only [Gap, ← map_sub, ← map_smul] using!
    And.intro (A.monotone h.1) (A.monotone h.2)

lemma Gap.ae {x y b : Lp ℝ 1 μ} {δ} (h : Gap x y b δ) :
    ∀ᵐ ω ∂μ, Gap (x ω) (y ω) (b ω) δ := by
  filter_upwards [(Lp.coeFn_le _ _).mpr h.1, (Lp.coeFn_le _ _).mpr h.2,
    Lp.coeFn_sub x y, Lp.coeFn_sub y x, Lp.coeFn_smul δ b] with ω h₁ h₂ e₁ e₂ e
  rw [e₁, e] at h₁
  rw [e₂, e] at h₂
  exact ⟨h₁,h₂⟩

lemma close_limit {a b : ℝ} {g : ℕ → ℝ} (h : ∀ n, Gap a (g n) b (1 / (n+1))) :
    Tendsto g atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => 1 / ((n:ℝ)+1) * b)
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [Real.dist_eq, abs_le, neg_le, neg_sub]
    exact h n
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const b

lemma approach {Y : Ω → ℕ → ℝ} (hY : Measurable Y) {y}
    (hy : y ∈ (μ.map Y).support) :
    ∃ l : Ultrafilter Ω, (l : Filter Ω) ≤ ae μ ∧ Tendsto Y l (𝓝 y) := by
  let f := ae μ ⊓ comap Y (𝓝 y)
  have : f.NeBot := by
    refine inf_neBot_iff.mpr ?_
    rintro s hs t ⟨u,hu,hut⟩
    obtain ⟨v,hv,o,yv⟩ := mem_nhds_iff.mp hu
    have pos := (Measure.mem_support_iff_forall _).mp hy v (o.mem_nhds yv)
    rw [Measure.map_apply hY o.measurableSet] at pos
    by_contra hn
    exact pos.ne' (measure_mono_null (fun ω hω h => hn ⟨ω,h,hut (hv hω)⟩) hs)
  exact ⟨Ultrafilter.of f, (Ultrafilter.of_le f).trans inf_le_left,
    tendsto_iff_comap.mpr ((Ultrafilter.of_le f).trans inf_le_right)⟩

lemma extend {t : ℕ → V}
    (rich : ∀ f, ∃ i, ∀ δ > (0:ℝ), ∃ j, Gap f (t j) (t i) δ)
    (A : V →ₚ[ℝ] Lp ℝ 1 μ) (l : Ultrafilter Ω) (hl : (l : Filter Ω) ≤ ae μ)
    (z : ℕ → ℝ) (hz : ∀ i, Tendsto (A (t i)) l (𝓝 (z i))) :
    ∃ B : V →ₚ[ℝ] ℝ, ∀ i, B (t i) = z i := by
  have conv (f : V) : ∃ x, Tendsto (A f) l (𝓝 x) := by
    obtain ⟨i,h⟩ := rich f
    obtain ⟨j,hj⟩ := h 1 one_pos
    obtain ⟨a,ha⟩ := exists_lt (z j - z i)
    obtain ⟨b,hb⟩ := exists_gt (z j + z i)
    have ev : ∀ᶠ ω in (l : Filter Ω), A f ω ∈ Icc a b := by
      filter_upwards [(hj.map A).ae.filter_mono hl,
        ((hz j).sub (hz i)).eventually (le_mem_nhds ha),
        ((hz j).add (hz i)).eventually (ge_mem_nhds hb)] with ω hω hl' hu'
      simp only [Gap, one_smul] at hω
      exact ⟨hl'.trans (sub_le_comm.mp hω.2), (sub_le_iff_le_add'.mp hω.1).trans hu'⟩
    obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
      (l.map (A f)) (le_principal_iff.mpr ev)
    exact ⟨x,hx⟩
  choose B hB using conv
  refine ⟨{ toFun := B, map_add' := ?_, map_smul' := ?_, monotone' := ?_ },
    fun i => tendsto_nhds_unique (hB _) (hz i)⟩
  · intro f g
    refine tendsto_nhds_unique_of_eventuallyEq (hB _) ((hB _).add (hB _)) ?_
    rw [map_add]
    exact (Lp.coeFn_add _ _).filter_mono hl
  · intro r f
    refine tendsto_nhds_unique_of_eventuallyEq (hB _) ((hB _).const_smul r) ?_
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).filter_mono hl
  · intro f g h
    exact le_of_tendsto_of_tendsto (hB f) (hB g)
      (((Lp.coeFn_le _ _).mpr (A.monotone h)).filter_mono hl)

public theorem versions (A : C_c(X,ℝ) →ₚ[ℝ] Lp ℝ 1 μ) :
    ∃ B : Ω → (C_c(X,ℝ) →ₚ[ℝ] ℝ),
      ∀ f, Measurable (fun ω => B ω f) ∧ (A f : Ω → ℝ) =ᵐ[μ] (fun ω => B ω f) := by
  classical
  obtain ⟨t,ht⟩ := rich (X := X)
  let Y ω i := A (t i) ω
  have hY : Measurable Y := _root_.Measurable.of_eval fun _ => (Lp.stronglyMeasurable _).measurable
  let s := Y ⁻¹' (μ.map Y).support
  have meas : MeasurableSet s := Measure.isClosed_support.measurableSet.preimage hY
  have conull : ∀ᵐ ω ∂μ, ω ∈ s := ae_of_ae_map hY.aemeasurable Measure.support_mem_ae
  have ex (ω) : ∃ P : C_c(X,ℝ) →ₚ[ℝ] ℝ, ∀ i, P (t i) = if ω ∈ s then Y ω i else 0 := by
    by_cases h : ω ∈ s
    · obtain ⟨l,hl,hy⟩ := approach hY h
      simpa [h] using extend ht A l hl (Y ω) (tendsto_pi_nhds.mp hy)
    · exact ⟨0, fun _ => (_root_.ite_eq_right h).symm⟩
  choose B hB using ex
  refine ⟨B, fun f => ?_⟩
  obtain ⟨i,hi⟩ := ht f
  choose j hj using fun n : ℕ => hi (1 / (n+1)) (by positivity)
  have lim (ω) : Tendsto (fun n => B ω (t (j n))) atTop (𝓝 (B ω f)) :=
    close_limit fun n => (hj n).map (B ω)
  constructor
  · apply measurable_of_tendsto_metrizable (f := fun n ω => B ω (t (j n))) _ (tendsto_pi_nhds.mpr lim)
    intro n
    simp_rw [hB]
    exact Measurable.ite meas ((measurable_pi_apply _).comp hY) measurable_const
  · filter_upwards [conull, ae_all_iff.mpr (fun n => ((hj n).map A).ae)] with ω hω h
    exact tendsto_nhds_unique_of_eventuallyEq (close_limit h) (lim ω)
      (Eventually.of_forall fun n => ((hB ω _).trans (_root_.ite_eq_left hω)).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Test
