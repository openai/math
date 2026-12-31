module

public import OAI.NumberTheory.Langlands.HaarDiscrete
public import OAI.MeasureTheory.Langlands.SumIntegralEquiv.Sum
public import OAI.MeasureTheory.Langlands.LeftMk

/-!
# Unfolding for discrete Haar quotients
-/

public section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

section Cosets

variable {G H : Type*} [Group G] [Group H]

theorem bijective_leftOut {i : H →* G} (hi : Function.Injective i) :
    Function.Bijective (fun p : (G ⧸ i.range) × H ↦ i p.2 * leftOut p.1) := by
  have eq (x : G ⧸ i.range) (h : H) : leftMk i.range (i h * leftOut x) = x :=
    (leftMk_mul (H := i.range) ⟨i h, h, rfl⟩ (leftOut x)).trans (leftMk_leftOut x)
  constructor
  · rintro ⟨x, h⟩ ⟨y, k⟩ (he : i h * leftOut x = i k * leftOut y)
    have : x = y := by rw [← eq x h, he, eq]
    subst y
    simp [hi (mul_right_cancel he)]
  · intro g
    obtain ⟨⟨_, h, rfl⟩, hh⟩ := leftMk_eq_iff.mp (leftMk_leftOut (leftMk i.range g)).symm
    exact ⟨(leftMk i.range g, h), hh⟩

theorem bijective_leftOut_subgroup (S : Subgroup G) :
    Function.Bijective (fun p : (G ⧸ S) × S ↦ (p.2 : G) * leftOut p.1) := by
  have h := bijective_leftOut S.subtype_injective
  rw [Subgroup.range_subtype] at h
  exact h

/-- Translation reindexes a coset sum. -/
theorem tsum_leftOut_mul {A : Type*} [TopologicalSpace A] [AddCommMonoid A]
    (S : Subgroup G) {f : G → A} (hf : ∀ (h : S) x, f ((h : G) * x) = f x) (a : G) :
    ∑' x : G ⧸ S, f (leftOut x * a) = ∑' x : G ⧸ S, f (leftOut x) := by
  have e (x : G ⧸ S) : f (leftOut x * a) = f (leftOut (a⁻¹ • x)) := by
    simpa [leftMk_mul_right] using (leftOut_leftMk f hf (leftOut x * a)).symm
  simp_rw [e]
  exact (MulAction.toPerm a⁻¹).tsum_eq (fun x ↦ f (leftOut x))

end Cosets

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G]
  {i : H →* G} {dg ν : Measure G}

section Basic

lemma IsDQHaar.smul (h : IsDQHaar i dg ν) (c : ℝ≥0) :
    IsDQHaar i (c • dg) (c • ν) := by
  haar_discretize H
  exact (h.isQHaar.smul c).isDQHaar

lemma IsDQHaar.map_preserving
    {G' H' : Type*} [Group G'] [Group H'] [MeasurableSpace G'] [MeasurableMul₂ G']
    [Countable H]
    (h : IsDQHaar i dg ν) {i' : H' →* G'}
    {p : G → G'} {r : H → H'} {dg' : Measure G'}
    (hp : MeasurePreserving p dg dg') (hr : Function.Bijective r)
    (hc : ∀ x g, p (i x * g) = i' (r x) * p g) :
    IsDQHaar i' dg' (ν.map p) := by
  haar_discretize H
  have := hr.2.countable
  haar_discretize H'
  have mr : MeasurePreserving r count count := by
    refine ⟨Measurable.of_discrete, Measure.ext_of_lintegral count ?_⟩
    intro f hf
    rw [lintegral_map hf Measurable.of_discrete, lintegral_count, lintegral_count]
    exact (Equiv.ofBijective r hr).tsum_eq _
  exact (h.isQHaar.map_preserving Measurable.of_discrete hp mr hc).isDQHaar

variable [MeasurableMul₂ G]

lemma IsQHaar.dtower [MeasurableSpace H] {dh : Measure H}
    (h : IsQHaar i dh dg ν)
    {K : Type*} [Group K] [Countable K] {j : K →* H}
    {σ : Measure H} [SFinite σ] (h' : IsDQHaar j dh σ) (hi : Measurable i) :
    IsDQHaar (i.comp j) dg ((ν.prod σ).map fun p ↦ i p.2 * p.1) := by
  haar_discretize K
  exact (h.tower h'.isQHaar hi Measurable.of_discrete).isDQHaar

theorem IsDQHaar.unfold [Countable H] (h : IsDQHaar i dg ν)
    {E : Type*} [TopologicalSpace E] [SMul ℝ≥0 E] {f : G → E}
    (hf : AEStronglyMeasurable f dg) :
    SumIntegralEquiv dg f ν (fun g x ↦ f (i x * g)) := by
  refine ⟨inferInstance, ?_⟩
  intro _ _
  exact IntegralEquiv.measurePreserving (h.isQHaar.preserving Measurable.of_discrete) hf

theorem IsDQHaar.integral [Countable H] [SFinite ν] (h : IsDQHaar i dg ν)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : G → E} (hf : Integrable f dg) :
    ∫ g, f g ∂dg = ∫ g, ∑' x, f (i x * g) ∂ν :=
  (h.unfold hf.1).integral_eq hf

theorem IsDQHaar.split (h : IsDQHaar i dg ν)
    {K I : Type*} [Group K] [Countable K] [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] {j : K →* G} (r : I → G) (t : I × K → H)
    (ht : Function.Bijective t) (hc : ∀ a k, i (t (a, k)) = j k * r a) :
    IsDQHaar j dg ((ν.prod count).map fun p ↦ r p.2 * p.1) := by
  constructor
  intro f hf
  have m : Measurable fun g ↦ ∑' k, f (j k * g) :=
    Measurable.tsum (fun k ↦ hf.comp (measurable_const.mul measurable_id'))
  have p : Measurable fun x : G × I ↦ r x.2 * x.1 :=
    ((show Measurable r from Measurable.of_discrete).comp measurable_snd).mul measurable_fst
  rw [h.lintegral hf, lintegral_map m p, lintegral_prod]
  · apply lintegral_congr
    intro g
    rw [lintegral_count]
    calc
      _ = ∑' x, f (i (t x) * g) :=
        ((Equiv.ofBijective t ht).tsum_eq (fun y ↦ f (i y * g))).symm
      _ = _ := by rw [ENNReal.tsum_prod']; simp [hc, mul_assoc]
  · exact (m.comp p).aemeasurable

end Basic

namespace IsDQHaar

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [BorelSpace G]
    {K : Type*} [Group K] {ρ : Measure G}
    {E : Type*} [TopologicalSpace E] [MulAction ℝ≥0 E] {f : G → E}

/-- Discrete unfolding, with any parametrization of cosets. -/
theorem unfold_split {j : K →* G} (h : IsDQHaar j dg ρ)
    (h' : IsDQHaar i dg ν) (hj : DiscreteEmbedding j) [Countable H]
    {I : Type*} (r : I → G) (t : I × K → H)
    (ht : Function.Bijective t) (hc : ∀ a k, i (t (a, k)) = j k * r a)
    (hf : StronglyMeasurable f) (he : ∀ k g, f (j k * g) = f g) :
    SumIntegralEquiv ρ f ν (fun g a ↦ f (r a * g)) := by
  have hk := hj.countable
  have hp := ht.1.countable
  have : Countable I := (Prod.mk_left_injective (1 : K)).countable
  refine ⟨this, ?_⟩
  intro _ _
  have p : Measurable fun x : G × I ↦ r x.2 * x.1 :=
    ((show Measurable r from .of_discrete).comp measurable_snd).mul measurable_fst
  exact h.subst (h'.split r t ht hc) hj p hf he

/-- Discrete unfolding along `K → H → G`. -/
theorem unfold_cosets {j : K →* H} (h : IsDQHaar (i.comp j) dg ρ)
    (h' : IsDQHaar i dg ν) (hi : DiscreteEmbedding i) (hj : Function.Injective j)
    (hf : StronglyMeasurable f) (he : ∀ k g, f (i (j k) * g) = f g) :
    SumIntegralEquiv ρ f ν (fun g (a : H ⧸ j.range) ↦ f (i (leftOut a) * g)) := by
  have := hi.countable
  exact h.unfold_split h' (hi.comp hj) (fun a ↦ i (leftOut a)) _ (bijective_leftOut hj)
    (fun _ _ ↦ map_mul i _ _) hf he

/-- Discrete unfolding for a subgroup. -/
theorem unfold_subgroup {S : Subgroup H} (h : IsDQHaar (i.comp S.subtype) dg ρ)
    (h' : IsDQHaar i dg ν) (hi : DiscreteEmbedding i)
    (hf : StronglyMeasurable f) (he : ∀ (k : S) g, f (i k * g) = f g) :
    SumIntegralEquiv ρ f ν (fun g (a : H ⧸ S) ↦ f (i (leftOut a) * g)) := by
  have e := h.unfold_cosets h' hi S.subtype_injective hf he
  rw [Subgroup.range_subtype] at e
  exact e

end IsDQHaar

end OAI.NumberTheory.Langlands
