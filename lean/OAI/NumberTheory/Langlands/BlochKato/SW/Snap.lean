module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Calm
public import OAI.NumberTheory.Langlands.UFrame.SpotRates

/-!
# Pasting

An admissible class of revenues closed under taking larger. To lower
bound its optimal mean by the mean of a quote, it suffices to exhibit
one offer per spot paying that quote at the spot.
Also, derivative representatives combine along measurable sets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Filter MeasureTheory UFrame
open scoped Topology

variable {I : Type} {X : I → Type} [∀ i, MeasurableSpace (X i)] {U : UFrame I}
  {μ : ∀ i, Measure (X i)}

section

variable [∀ i, IsFiniteMeasure (μ i)]

lemma snap {C : ℝ} (hC : ∀ i, (μ i).real Set.univ = C) {q : ∀ i, X i → ℝ} (hq : Calm q)
    {D : (∀ i, X i → ℝ) → Prop}
    (ok : ∀ f, D f → Calm f)
    (zero : D 0)
    (pair : ∀ f g, D f → D g → D (fun i x => max (f i x) (g i x)))
    (localPay : ∀ w : U.Spot μ, ∃ f, D f ∧ w.eval q ≤ w.eval f)
    {a : ℝ} (ha : a < U.mean μ q) :
    ∃ f, D f ∧ a < U.mean μ f := by
  obtain ⟨ε,he,hε⟩ : ∃ ε > 0, a < U.mean μ q - C * ε := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), a < U.mean μ q - C * ε :=
      (continuous_const.sub (continuous_const.mul continuous_id')).continuousWithinAt.eventually
        (lt_mem_nhds (by simpa))
    exact ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and this).exists
  have ht : U.Thick μ :=
    ⟨C.toNNReal, Eventually.of_forall fun i => by
      rw [← hC i]; simp [measureReal_def]⟩
  let q' := fun i x => q i x - ε
  have ok' : Calm q' := hq.sub (Calm.const _)
  have ha' : a < U.mean μ q' := by
    have eq : U.mean μ (fun _ _ => ε) = C * ε := by
      apply UFrame.mean_eq
      simp [hC]
    rwa [hq.tame.mean_sub (Tame.const ε) ht, eq]
  suffices ∃ f, D f ∧ ∀ w ∈ (Set.univ : Set (U.Spot μ)), w.eval q' < w.eval f by
    obtain ⟨f,h,k⟩ := this
    exact ⟨f,h,ha'.trans_le (ok'.tame.mean_mono (ok f h).tame ht
      (fun w => (k w trivial).le))⟩
  let P := fun s : Set (U.Spot μ) => ∃ f, D f ∧ ∀ w ∈ s, w.eval q' < w.eval f
  apply isCompact_univ.induction_on (p := P)
  · exact ⟨_,zero,fun _ hw => hw.elim⟩
  · rintro _ _ h ⟨f,hf,k⟩
    exact ⟨_,hf,fun _ hw => k _ (h hw)⟩
  · rintro _ _ ⟨f,hf,k⟩ ⟨g,hg,l⟩
    refine ⟨_,pair _ _ hf hg, fun w hw => ?_⟩
    rw [w.eval_eq (g := fun i x => max (f i x) (g i x)) (((ok _ hf).tendsto w).max ((ok _ hg).tendsto w))]
    rcases hw with h|h
    · exact lt_max_of_lt_left (k _ h)
    · exact lt_max_of_lt_right (l _ h)
  · intro w _
    obtain ⟨f,h,k⟩ := localPay w
    refine ⟨{v | v.eval q' < v.eval f}, ?_, f,h,fun _ hw => hw⟩
    rw [nhdsWithin_univ]
    apply (isOpen_lt ok'.tame.continuous (ok _ h).tame.continuous).mem_nhds
    change w.eval q' < _
    rw [w.eval_eq ((hq.tendsto w).sub_const ε)]
    exact (sub_lt_self _ he).trans_le k

end

lemma tame_ite {E : Type} [NormedAddCommGroup E]
    {f g : ∀ i, X i → E} (hf : U.Tame μ f) (hg : U.Tame μ g)
    {p : ∀ i, X i → Prop} [∀ i x, Decidable (p i x)]
    (hp : ∀ i, MeasurableSet {x | p i x}) :
    U.Tame μ (fun i x => if p i x then f i x else g i x) := by
  refine (((hf.sub hg).indicator (.of_forall hp)).add hg).congr ?_
  refine .of_forall fun i => .of_forall fun x => ?_
  by_cases h : p i x <;> simp [h]

lemma eval_ite {E : Type} [TopologicalSpace E] [Nonempty E]
    (w : U.Spot μ) (f g : ∀ i, X i → E) (p : ∀ i, X i → Prop) [∀ i x, Decidable (p i x)]
    [Decidable (∀ᶠ z in w.f, p z.1 z.2)] :
    w.eval (fun i x => if p i x then f i x else g i x) =
      if (∀ᶠ z in w.f, p z.1 z.2) then w.eval f else w.eval g := by
  unfold Spot.eval
  split
  · rename_i h
    exact congrArg lim (map_congr (h.mono fun _ hz => ite_eq_left hz))
  · rename_i h
    have : ∀ᶠ z in w.f, ¬ p z.1 z.2 := Ultrafilter.eventually_not.mpr h
    exact congrArg lim (map_congr (this.mono fun _ hz => ite_eq_right hz))

lemma rates_ite {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ∀ i, X i → ℝ} {R S : ∀ i, X i → E}
    (hf : U.Rates μ f R) (hg : U.Rates μ g S)
    {p : ∀ i, X i → Prop} [∀ i x, Decidable (p i x)]
    (hp : ∀ i, MeasurableSet {x | p i x}) :
    U.Rates μ
      (fun t i x => if p i x then f t i x else g t i x)
      (fun i x => if p i x then R i x else S i x) := by
  classical
  refine ⟨fun t => tame_ite (hf.tame t) (hg.tame t) hp, tame_ite hf.rates hg.rates hp,
    fun w t => ?_, fun w t => ?_⟩
  · by_cases h : ∀ᶠ z in w.f, p z.1 z.2 <;> simp only [eval_ite, h, ↓reduceIte]
    · exact hf.concave ..
    · exact hg.concave ..
  · by_cases h : ∀ᶠ z in w.f, p z.1 z.2 <;> simp only [eval_ite, h, ↓reduceIte]
    · exact hf.deriv ..
    · exact hg.deriv ..

end OAI.NumberTheory.Langlands.BlochKato.SW
