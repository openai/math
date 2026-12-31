module

public import OAI.NumberTheory.Langlands.FiniteRS.Continuation
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Recovering simultaneous coefficients from a very general evaluation -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Set Filter



open FormalMultilinearSeries Topology

private lemma generic_power {a : ℕ → ℂ} (ha : Summable a) :
    ∀ᶠ z : ℂ in cocountable, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) 0 → a = 0 := by
  by_cases h : a = 0
  · exact Eventually.of_forall fun _ _ _ => h
  let f := ofScalars ℂ a
  have hr : 1 ≤ f.radius := by
    rw [← ENNReal.coe_one]
    exact f.le_radius_of_summable (by simpa [f,ofScalars_norm] using ha.norm)
  have hp := f.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)
  have an : AnalyticOnNhd ℂ f.sum (Metric.ball 0 1) :=
    hp.analyticOnNhd.mono fun z hz =>
      lt_of_lt_of_le (show edist z 0 < 1 by rw [edist_dist, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hz) hr
  refine mem_cocountable.mpr (IsLindelof.countable_of_isDiscrete
    (isLindelof_iff_lindelofSpace.mpr inferInstance) ?_)
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  rw [inf_principal_eq_bot, compl_compl]
  simp only [mem_compl_iff,mem_ofPred_eq,Classical.not_imp] at hz
  change ∀ᶠ w in 𝓝[≠] z, ‖w‖ < 1 → HasSum (fun n => a n * w ^ n) 0 → a = 0
  by_contra! bad
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz.1
  have freq : ∃ᶠ w in 𝓝[≠] z, f.sum w = 0 := by
    refine bad.mono ?_
    intro w hw
    rw [FormalMultilinearSeries.sum]
    simpa [f,ofScalars_apply_eq,mul_comm] using hw.2.1.tsum_eq
  have eq := an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball ..).isPreconnected hz' freq

  exact h ((ofScalars_series_eq_zero ℂ).mp
    (hp.hasFPowerSeriesAt.eq_zero_of_eventually
      (mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) (fun _ hw => eq hw))))

lemma generic_shell {a : ℤ → ℂ} (ha : Summable a)
    (hb : ∀ᶠ n in atBot, a n = 0) :
    ∀ᶠ z : ℂ in cocountable, z ≠ 0 → ‖z‖ < 1 →
      HasSum (fun n => a n * z ^ n) 0 → a = 0 := by
  obtain ⟨b,hb⟩ := eventually_atBot.mp hb
  let g (n : ℕ) := b + n
  have out : ∀ i ∉ range g, a i = 0 := by
    intro i hi
    refine hb i (le_of_not_ge fun h => hi ⟨(i-b).toNat,by dsimp [g]; omega⟩)
  have inj : Function.Injective g := fun x y h => by dsimp [g] at h; omega
  filter_upwards [generic_power (ha.comp_injective inj)] with z hz ne lt h
  have restr := (inj.hasSum_iff ?_).mpr h
  have e : a ∘ g = 0 := by
    apply hz lt
    rw [← zero_mul (z ^ (-b))]
    refine (restr.mul_right _).congr_fun (fun n => ?_)
    simp only [Function.comp_apply,mul_assoc,← zpow_add₀ ne,
      show g n + -b = n by dsimp [g]; omega,zpow_natCast]
  ext i
  by_cases hi : i ∈ range g
  · obtain ⟨n,rfl⟩ := hi
    exact congrFun e n
  · exact out i hi
  · exact fun i hi => by simp [out i hi]

@[expose] def shell {X : Type*} [MeasurableSpace X] (μ : Measure X) (d : X → ℤ)
    (f : X → ℂ) (j : ℤ) : ℂ :=
  ∫ x in {x | d x = j}, f x ∂μ


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → ℤ} {f : X → ℂ}

lemma shell_sum (hd : Measurable d) (hi : Integrable f μ) :
    HasSum (shell μ d f) (∫ x, f x ∂μ) := by
  have e : ⋃ j, {x | d x = j} = (univ : Set X) := by ext; simp
  rw [← setIntegral_univ, ← e]
  exact hasSum_integral_iUnion (fun j => hd (measurableSet_singleton j))
    (fun _ _ h => disjoint_left.mpr fun _ (ha : d _ = _) hb => h (ha.symm.trans hb)) hi.integrableOn

lemma shell_eq (hd : Measurable d) (μ : Measure X) {z : ℂ} {g : X → ℂ}
    (e : ∀ x, g x = f x * z ^ d x) (j : ℤ) :
    shell μ d g j = shell μ d f j * z ^ j := by
  rw [shell,shell, ← integral_mul_const]
  exact setIntegral_congr_fun (hd (measurableSet_singleton j))
    fun x (h : d x = j) => by rw [e,h]



private lemma cocount_all {ι : Type*} [Countable ι] {p : ℂ → ι → Prop}
    (h : ∀ i, ∀ᶠ z in cocountable, p z i) : ∀ᶠ z in cocountable, ∀ i, p z i :=
  mem_cocountable.mpr ((countable_iUnion fun i => mem_cocountable.mp (h i)).mono
    fun _ hz => mem_iUnion.mpr (not_forall.mp hz))

lemma simultaneous_shell {ι : Type*} [Countable ι]
    (hd : Measurable d) (F : ℂ → ι → X → ℂ) (s₀ : ℂ) (Z : ℂ → ℂ)
    (ht : Tendsto Z goodLeft cocountable) (hb : ∀ᶠ s in goodLeft, Z s ≠ 0 ∧ ‖Z s‖ < 1)
    (e : ∀ s i x, F s i x = F s₀ i x * Z s ^ d x)
    (hint : ∀ i, Integrable (F s₀ i) μ)
    (bound : ∀ i, ∀ᶠ j in atBot, shell μ d (F s₀ i) j = 0) :
    ∀ᶠ s in goodLeft, ∀ i k,
      Integrable (F s i) μ → Integrable (F s k) μ →
      ∫ x, F s i x ∂μ = ∫ x, F s k x ∂μ →
      shell μ d (F s i) = shell μ d (F s k) := by
  have all : ∀ᶠ z : ℂ in cocountable, ∀ i k, z ≠ 0 → ‖z‖ < 1 →
      let a := shell μ d (F s₀ i) - shell μ d (F s₀ k)
      HasSum (fun j => a j * z ^ j) 0 → a = 0 := by
    refine cocount_all fun i => cocount_all fun k =>
      generic_shell ((shell_sum hd (hint i)).summable.sub (shell_sum hd (hint k)).summable) ?_
    filter_upwards [bound i,bound k] with j hi hk using by rw [Pi.sub_apply,hi,hk,sub_self]

  filter_upwards [hb,ht.eventually all] with s hs hz i k hi hk eq
  have hsum := (shell_sum hd hi).sub (shell_sum hd hk)
  rw [eq,sub_self] at hsum
  simp only [shell_eq hd μ (e s i),shell_eq hd μ (e s k), ← sub_mul] at hsum
  ext j
  rw [shell_eq hd μ (e s i),shell_eq hd μ (e s k),
    sub_eq_zero.mp (hz i k hs.1 hs.2 hsum)]

open TopologicalSpace

lemma countable_cuts (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y] :
    Set.Countable {C : Set Y | IsCompact C ∧ IsOpen C} := by
  obtain ⟨b,hb,_,h⟩ := exists_countable_basis Y
  let := hb.to_subtype
  classical
  refine (countable_range (fun S : Finset b => ⋃ B ∈ S, (B : Set Y))).mono ?_
  rintro C ⟨hc,ho⟩
  let U := {B : b // (B : Set Y) ⊆ C}
  obtain ⟨S,hs⟩ := hc.elim_finite_subcover (fun B : U => B.val.val)
    (fun B => h.isOpen B.val.property)
    (fun x hx => by
      obtain ⟨B,hB,hx,hc⟩ := h.exists_subset_of_mem_open hx ho
      exact mem_iUnion.mpr ⟨⟨⟨B,hB⟩,hc⟩,hx⟩)
  refine ⟨S.image Subtype.val,?_⟩
  refine Subset.antisymm (iUnion₂_subset fun B hB => ?_) (hs.trans (iUnion₂_subset fun B hB => ?_))
  · obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hB; exact D.property
  · exact subset_iUnion₂ (s:=fun E (_ : E ∈ S.image Subtype.val) => E.val) B.val (Finset.mem_image_of_mem _ hB)
end OAI.NumberTheory.Langlands.FiniteRS
