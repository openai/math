module

public import OAI.NumberTheory.Langlands.DiscreteHaarUnfolding

/-!
# Unfold through a commutative square
-/

public section

namespace OAI.MeasureTheory.Langlands

open GroupTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

/-- Integrability by a summable envelope on the unfolded side. -/
lemma SumIntegralEquiv.integrable
    {X Y I E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {g : Y → I → E}
    (h : SumIntegralEquiv μ f ν g)
    (hs : ∀ y, Summable fun i => ‖g y i‖)
    (hi : Integrable (fun y => ∑' i, ‖g y i‖) ν) :
    Integrable f μ := by
  refine h.integrable_iff.mpr ?_
  have hfin := hi.2
  rw [hasFiniteIntegral_iff_enorm] at hfin
  refine (lintegral_congr (g := fun y => ‖∑' i, ‖g y i‖‖ₑ) fun y => ?_).trans_lt hfin
  rw [Real.enorm_of_nonneg (tsum_nonneg fun i => norm_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) (hs y)]
  simp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

variable {H Γ Δ : Type*} [Group H] [MeasurableSpace H] [Group Γ] [Group Δ]
  {i : Γ →* G} {j : Δ →* Γ} {k : H →* G} {r : Δ →* H}
  {dg ν ρ : Measure G} {dh σ : Measure H}
  [SFinite ν] [SFinite ρ] [SFinite σ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Unfold a Poincaré series for Δ ⊆ Γ ⊆ G to iterated integration
for Δ ⊆ H ⊆ G, given absolute integrability on the first side. -/
lemma unfold_square
    (hi : DiscreteEmbedding i) (hj : Function.Injective j) (hk : Measurable k)
    (sq : k.comp r = i.comp j)
    (hν : IsDQHaar i dg ν) (hρ : IsQHaar k dh dg ρ) (hσ : IsDQHaar r dh σ)
    {S : Subgroup Γ} (range : j.range = S)
    {f : G → E} (hf : StronglyMeasurable f) (he : ∀ d g, f (i (j d) * g) = f g)
    (hs : ∀ g, Summable fun a : Γ ⧸ S => ‖f (i (leftOut a) * g)‖)
    (hfν : Integrable (fun g => ∑' a : Γ ⧸ S, ‖f (i (leftOut a) * g)‖) ν) :
    Integrable (fun g => ∫ h, f (k h * g) ∂σ) ρ ∧
    (∫ g, ∑' a : Γ ⧸ S, f (i (leftOut a) * g) ∂ν) = ∫ g, ∫ h, f (k h * g) ∂σ ∂ρ := by
  subst S
  have := hi.countable
  have := hj.countable
  have hd := hρ.dtower hσ hk
  rw [sq] at hd
  have un := hd.unfold_cosets hν hi hj hf he
  have fi := un.integrable hs hfν
  have m := (hk.comp measurable_snd).mul measurable_fst (α := G × H)
  have fp := fi.comp_measurable m
  refine ⟨fp.integral_prod_left, (un.integral_eq fi).symm.trans ?_⟩
  exact (integral_map m.aemeasurable fi.1).trans (integral_prod _ fp)

end OAI.MeasureTheory.Langlands
