module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CommonMax
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FieldValues
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Orbit
public import OAI.RingTheory.LogValuation.Subalgebra
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Uniform attainment and tropical formulas for orbit valuations

For a log valuation `v` of `K`, the orbit-value on `f ∈ A` means the maximum of
all word terms
`v (w.taylor σ f) + w.cost c`.
Here the letters `σ` are fixed, while the costs and starting valuations may
vary over `s`. In `OrbitOn` we require uniform attainment over this family.

* `OrbitOn.le`: upper bound
* `OrbitOn.attains`: uniform attainment
* `OrbitOn.value_le`, `OrbitOn.attains_value`: same in finite-log-value notation
* `OrbitOn.leOn`: domination on `A`
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

section

variable {k K Γ X ι : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K}

/-- Family of orbits on `A`, with attaining terms of uniformly bounded degree
(bound may depend on `f`). For finite `ι`, this gives finite maximum formulas. -/
structure OrbitOn (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ)
    (c : X → ι → Γ) (μ : X → LogValuation K Γ) : Prop where
  le : ∀ ⦃x⦄, x ∈ s → ∀ ⦃f⦄, f ∈ A → ∀ w : Word ι,
    w.weightedValue σ (m x) (c x) f ≤ μ x f
  attains : ∀ ⦃f⦄, f ∈ A → ∃ N : ℕ, ∀ x ∈ s, ∃ w : Word ι,
    w.degree ≤ N ∧ w.weightedValue σ (m x) (c x) f = μ x f

namespace OrbitOn

variable {s : Set X} {σ : ι → FormalMotion A} {m μ : X → LogValuation K Γ} {c : X → ι → Γ}
variable {x : X} {f : K}

lemma pullback (h : OrbitOn s σ m c μ)
    {Y : Type*} {t : Set Y} {g : Y → X} (hg : Set.MapsTo g t s) :
    OrbitOn t σ (fun y => m (g y)) (fun y => c (g y)) (fun y => μ (g y)) where
  le _ hy _ hf := h.le (hg hy) hf
  attains _ hf := by
    obtain ⟨N, hN⟩ := h.attains hf
    exact ⟨N, fun y hy => hN _ (hg hy)⟩

lemma mono (h : OrbitOn s σ m c μ) {t : Set X} (ht : t ⊆ s) : OrbitOn t σ m c μ :=
  h.pullback (g := id) ht

lemma leOn (h : OrbitOn s σ m c μ) (hx : x ∈ s) : (m x).LeOn A (μ x) := by
  intro f hf
  simpa only [Word.weightedValue_nil] using h.le hx hf .nil

lemma value_le (h : OrbitOn s σ m c μ) (hx : x ∈ s) (hf : f ∈ A)
    {w : Word ι} (hw : w.taylor σ f ≠ 0) :
    (m x).value (w.taylor σ f) + w.cost (c x) ≤ (μ x).value f := by
  apply WithBot.coe_le_coe.mp
  rw [← w.weightedValue_eq_value σ _ _ hw]
  exact (h.le hx hf w).trans ((μ x).le_value f)

lemma attains_value (h : OrbitOn s σ m c μ) (hf : f ∈ A) (hf0 : f ≠ 0) :
    ∃ N : ℕ, ∀ x ∈ s, ∃ w : Word ι, w.degree ≤ N ∧ w.taylor σ f ≠ 0 ∧
      (m x).value (w.taylor σ f) + w.cost (c x) = (μ x).value f := by
  obtain ⟨N, hN⟩ := h.attains hf
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨w, hwn, hw⟩ := hN x hx
  have hw0 : w.taylor σ f ≠ 0 := fun he =>
    (μ x).ne_bot hf0 (hw.symm.trans ((w.weightedValue_eq_bot_iff ..).mpr he))
  refine ⟨w, hwn, hw0, ?_⟩
  rwa [w.weightedValue_eq_value σ _ _ hw0, (μ x).eq_value hf0, WithBot.coe_eq_coe] at hw

end OrbitOn
end

/-!
## Fiberwise and uniform orbits

* `OrbitOn.isOrbit`: omit uniformity
* `orbitOn_of_cutoff`: to produce a uniform orbit, show low-degree terms
  dominate the others; then attain the maximum over a finite set.
-/

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable {Γ X ι : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : Set X} {σ : ι → FormalMotion A} {m μ : X → LogValuation K Γ} {c : X → ι → Γ}

lemma OrbitOn.isOrbit (h : OrbitOn s σ m c μ) {x : X} (hx : x ∈ s) :
    IsOrbit σ (m x) (c x) (μ x) := by
  intro f hf
  obtain ⟨_, hN⟩ := h.attains hf
  obtain ⟨w, -, hw⟩ := hN x hx
  exact ⟨h.le hx hf, w, hw⟩

lemma orbitOn_of_cutoff [Finite ι] [IsFractionRing A K]
    (h : ∀ f ∈ A, ∃ N : ℕ, ∀ x ∈ s, ∀ w : Word ι, ∃ w' : Word ι,
      w'.degree ≤ N ∧ w.weightedValue σ (m x) (c x) f ≤ w'.weightedValue σ (m x) (c x) f) :
    OrbitOn s σ m c (fun x => orbit σ (m x) (c x)) := by
  -- First forget uniformity.
  have ho (x) (hx : x ∈ s) : IsOrbit σ (m x) (c x) (orbit σ (m x) (c x)) := by
    apply isOrbit_orbit
    intro f hf
    obtain ⟨N, hN⟩ := h f hf
    obtain ⟨w₀, -, hmax⟩ := Set.exists_max_image _
      (fun w : Word ι => w.weightedValue σ (m x) (c x) f)
      (Word.finite_degree_le N) ⟨.nil, Nat.zero_le N⟩
    refine ⟨w₀.weightedValue σ (m x) (c x) f, ?_, w₀, rfl⟩
    intro w
    obtain ⟨w', hw', hw⟩ := hN x hx w
    exact hw.trans (hmax w' hw')
  -- Then use the cutoff to recover uniformity over x.
  refine ⟨fun x hx _ hf => (ho x hx hf).le, ?_⟩
  intro f hf
  obtain ⟨N, hN⟩ := h f hf
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨hl, w, hw⟩ := ho x hx hf
  obtain ⟨w', hw', hle⟩ := hN x hx w
  exact ⟨w', hw', (hl w').antisymm (hw.ge.trans hle)⟩

end

/-!
## Tropical formulas for uniform orbits

For a finite collection of motions, uniform attainment of an orbit valuation
gives a finite maximum formula on each element. In particular, piecewise
linear dependence on the parameters passes to the orbit.

If a second valuation contracts all the motions, replacing the starting
valuation by the second one in this formula bounds each term by the value
of the element. `OrbitOn.tropicalBounds` uses this observation to transport
common maxima along an orbit.
-/

section

variable {ι X : Type*} {s : Set X} {D P : Set (X → ValueField)} {c : X → ι → ValueField}

lemma Word.piecewiseLinear_cost (w : Word ι)
    (hc : ∀ i, PiecewiseLinear s D (fun x => c x i)) :
    PiecewiseLinear s D (fun x => w.cost (c x)) := by
  induction w using Word.recPre with
  | nil => exact .zero
  | pre i j w _ ih =>
    simp only [Word.cost_pre]
    exact ((hc i).nsmul j).add ih

lemma Word.commonMax_cost (w : Word ι) {κ : Type*} {M G : κ → X → ValueField}
    (hc : ∀ i, CommonMax s P M G (fun x => c x i)) :
    CommonMax s P M G (fun x => w.cost (c x)) := by
  induction w using Word.recPre with
  | nil => exact TropicalBounds.zero
  | pre i j w _ ih =>
    simp only [Word.cost_pre]
    exact ((hc i).nsmul j).add ih

namespace OrbitOn

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable [Finite ι] {σ : ι → FormalMotion A} {m μ g : X → LogValuation K ValueField}

private lemma cover (h : OrbitOn s σ m c μ) {f} (hf : f ∈ A) (hf0 : f ≠ 0) :
    ∃ S : Set (Word ι), S.Finite ∧ (∀ w ∈ S, w.taylor σ f ≠ 0) ∧
      ∀ x ∈ s, ∃ w ∈ S, (μ x).value f ≤ (m x).value (w.taylor σ f) + w.cost (c x) := by
  obtain ⟨N, hN⟩ := h.attains_value hf hf0
  refine ⟨_, (Word.finite_degree_le N).sep (fun w => w.taylor σ f ≠ 0), fun _ hw => hw.2,
    fun x hx => ?_⟩
  obtain ⟨w, hw, hw0, he⟩ := hN x hx
  exact ⟨w, ⟨hw, hw0⟩, he.ge⟩

lemma piecewiseLinear [IsFractionRing A K] (h : OrbitOn s σ m c μ)
    (hm : ∀ f, PiecewiseLinear s D (fun x => (m x).value f)) (hc : ∀ i, PiecewiseLinear s D (fun x => c x i))
    (f : K) : PiecewiseLinear s D (fun x => (μ x).value f) := by
  refine piecewiseLinear_of_valueOn A ?_ f
  intro a ha
  by_cases ha0 : a = 0
  · simp only [ha0, LogValuation.value_zero]
    exact .zero
  obtain ⟨S, hS, hne, hatt⟩ := h.cover ha ha0
  exact PiecewiseLinear.of_maximum_mem (F := fun w x => (m x).value (w.taylor σ a) + w.cost (c x)) hS
    (fun w _ => (hm _).add (w.piecewiseLinear_cost hc))
    (fun w hw _ hx => h.value_le hx ha (hne w hw)) hatt

lemma tropicalBounds (h : OrbitOn s σ m c μ)
    (hc : ∀ i, CommonMax s P (entries A m) (entries A g) (fun x => c x i))
    (hg : ∀ ⦃x⦄, x ∈ s → ∀ i, (σ i).Contracts (g x) (c x i)) (f : A) :
    TropicalBounds s P (entries A m) (entries A g) (entries A μ f) (entries A g f) := by
  by_cases hf0 : (f : K) = 0
  · have he : entries A μ f = entries A m f := by ext x; simp [entries, hf0]
    rw [he]
    exact .entry f
  obtain ⟨S, hS, hne, hatt⟩ := h.cover f.2 hf0
  refine TropicalBounds.of_cover_mem (F := fun w x => (m x).value (w.taylor σ f) + w.cost (c x)) hS ?_ hatt
  intro w hw
  let j : A := ⟨w.taylor σ f, w.taylor_mem σ f.2⟩
  refine ((TropicalBounds.entry j).add (w.commonMax_cost hc)).weaken_right ?_
  intro x hx
  change (g x).value (w.taylor σ f) + _ ≤ (g x).value f
  apply WithBot.coe_le_coe.mp
  rw [← w.weightedValue_eq_value σ _ _ (hne w hw)]
  exact (w.weightedValue_le_of_contracts (hg hx) f).trans ((g x).le_value f)

end OrbitOn
end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
