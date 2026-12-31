module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Event
import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Payout
import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Auction
import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Stack
import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Transfer

/-!
# Ratio principle by quadratic pressure variation

`ratio`: given test criterion in mean, a motion law, and that all events
read in both orientations are motion measurable, costs are controlled
even at individual support points. `scene`: trivial-motion consequence.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open NumberTheory.Langlands

open _root_.MeasureTheory
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
  {Ω : Type} [TopologicalSpace Ω]
variable [H.Complete] [L.Complete]
variable [MeasurableSpace Ω]

variable [TierKit] [B.Attained] [B.HasTransverse]
variable [CompactSpace Ω] [OpensMeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
variable [H.Independent] [L.Independent]
variable {J : Joint H L Ω} {j : B.Emb L} {i : B.Emb H}

lemma ratio {G : Type} [MeasurableSpace G]
    (ha : J.Agree i j) (si : Sums i) (sj : Sums j) (hm : J.Test i m)
    {g : Ω → G} (hg : Measurable g)
    (law : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ m → J.Test i ν → ν.map g = m.map g)
    (motion : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ m → J.Test i ν →
      ∀ E : Set Ω, MeasurableSet E → 0 < ν.real E → ν.real E < 1 →
        Readings J i ν E → Readings J.swap j ν E →
        ∃ s : Set G, MeasurableSet s ∧ E =ᵐ[ν] g ⁻¹' s)
    {X : Ω → ℝ} (cont : Continuous X)
    (cost : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ m → J.Test i ν →
      ∀ s : Set G, MeasurableSet s → (∫ ω in g ⁻¹' s, X ω ∂ν) ≤ 0)
    {ω} (hω : ω ∈ m.support) :
    X ω ≤ 0 := by
  refine at_point cont ?_ hω
  intro σ _ le ac
  have flip (μ : Measure Ω) [IsProbabilityMeasure μ] :
      Fair (pool J j) μ → Fair (pool J.swap i) μ := by
    rw [fair_pool_iff, fair_pool_iff]
    exact fun h => TierKit.test_swap h ha.swap
  obtain ⟨U, e⟩ := B.exists_mass 1 zero_le_one
  have a : Book (pool J.swap i) := pool_book si ((j.mass_eq U).symm.trans e)
  have b : Book (pool J j) := pool_book sj ((i.mass_eq U).symm.trans e)
  obtain ⟨f, ν, r, test, k, fair, t, high, low⟩ :=
    a.vary b flip (fair_pool_iff.mpr hm) le
  have := k.prob
  have n : J.Test i ν := fair_pool_iff.mp fair
  have n' := TierKit.test_swap n ha
  have v := k.ac.trans ac
  refine transfer le ac k test t hg (law ν v n) ?_
    (cont.memLp_of_hasCompactSupport (.of_compactSpace _)) (cost ν v n)
  intro τ
  by_cases z : ν (gain τ f) = 0
  · exact ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr z⟩
  by_cases w : ν (gain τ f)ᶜ = 0
  · exact ⟨Set.univ, MeasurableSet.univ, ae_eq_univ.mpr w⟩
  have l : 0 < ν.real (gain τ f) := ENNReal.toReal_pos z (measure_ne_top _ _)
  have u : 0 < ν.real (gain τ f)ᶜ := ENNReal.toReal_pos w (measure_ne_top _ _)
  rw [measureReal_compl (t.event τ), probReal_univ] at u
  exact motion ν v n _ (t.event τ) l (sub_pos.mp u)
    (TierKit.flatten n ha (t.event τ) l (pay τ t sj low ha n))
    (TierKit.flatten n' ha.swap (t.event τ) l (pay τ t si high ha.swap n'))

theorem scene (ha : J.Agree i j) (si : Sums i) (sj : Sums j)
    (hm : J.Test i m) {ω} (hω : ω ∈ m.support)
    (hf : ¬ J.Test i (Measure.dirac ω)) :
    ReadingEvent J i j := by
  obtain ⟨p, hp, hpω⟩ := high_bid (J := J.swap) hf
  by_contra none
  obtain ⟨o, rfl⟩ := hp
  refine hpω.not_ge (ratio ha si sj hm (g := fun _ => (0 : ℝ)) measurable_const
    ?_ ?_ o.cont ?_ hω)
  · intro ν _ _ _
    simp
  · intro ν _ _ n E h l u x y
    exact (none ⟨ν, inferInstance, n, E, h, l, u, x, y⟩).elim
  · intro ν _ _ n s _
    have k : Fair (pool J.swap i) ν := fair_pool_iff.mpr n
    by_cases h : (0 : ℝ) ∈ s
    · simpa [h] using k o.bid ⟨o, rfl⟩
    · simp [h]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
