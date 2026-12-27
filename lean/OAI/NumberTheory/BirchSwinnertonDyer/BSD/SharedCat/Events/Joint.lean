module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Marginal
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Joint events

Assume `HasCube R` for a Hausdorff ring with topology. Given a countable family of standard
Borel spaces with individually countably additive events, commuting across factors, there is
a countably additive system of events on the product with these marginals. Uniqueness in
`Marginal`.

We prove this by representing each factor as a measurable retract of Cantor space; there the
problem reduces to the universal Boolean cube realization property `HasCube`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Function MeasurableSpace

namespace BSD.SharedCat.Events

variable {R S : Type*} [Ring R] [Ring S]
variable {ι : Type*} {X : ι → Type*} [m : ∀ i, MeasurableSpace (X i)]
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]


variable [TopologicalSpace R] [HasCube R] [Countable ι]

/-- Events on any countable cube. -/
theorem HasCube.exists_indexed (a : ι → R) (hid : ∀ i, IsIdempotentElem (a i))
    (hc : ∀ i j, Commute (a i) (a j)) :
    ∃ F : Events (ι → Bool) R, F.IsCountablyAdditive ∧ ∀ i, F {x | x i = true} = a i := by

  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨dirac R (fun _ => true), dirac_isCountablyAdditive _ _, isEmptyElim⟩
  | inr _ =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    choose g hg using hf
    obtain ⟨F, hF, hFa⟩ := HasCube.exists_events (fun n => a (f n))
      (fun n => hid _) (fun n m => hc _ _)
    have hp : Measurable (fun x : ℕ → Bool => fun i => x (g i)) :=
      _root_.Measurable.of_eval (fun i => measurable_pi_apply (g i))
    refine ⟨_, hF.push _ hp, fun i => ?_⟩
    rw [push_apply _ _ _ (measurableSet_bit _)]
    exact (hFa (g i)).trans (congrArg a (hg i))

variable [T2Space R]

private theorem exists_joint_cantor (E : ι → Events (ℕ → Bool) R)
    (hE : ∀ i, (E i).IsCountablyAdditive) (hc : ∀ i j, (E i).Commutes (E j)) :
    ∃ J : Events (ι → ℕ → Bool) R,
      J.IsCountablyAdditive ∧ ∀ i, J.marginal i = E i := by
  obtain ⟨F, hF, hFa⟩ := HasCube.exists_indexed
    (fun p : ι × ℕ => E p.1 {x | x p.2 = true})
    (fun p => (E _).idempotent _) (fun p q => hc _ _ _ _)
  have hp : Measurable (fun x : ι × ℕ → Bool => fun i n => x (i, n)) :=
    _root_.Measurable.of_eval (fun i => _root_.Measurable.of_eval fun n => measurable_pi_apply (i, n))

  refine ⟨_, hF.push _ hp, fun i => ?_⟩
  apply ((hF.push _ hp).marginal i).ext (hE i) cube_generate
  rintro _ ⟨n, rfl⟩
  rw [marginal_push, push_apply _ _ _ (measurableSet_bit _)]
  exact hFa (i, n)

private theorem cantor_retract (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] :
    ∃ (f : A → ℕ → Bool) (g : (ℕ → Bool) → A),
      Measurable f ∧ Measurable g ∧ g ∘ f = id := by
  obtain ⟨f, hf, hi⟩ := measurable_injection_nat_bool_of_countablySeparated A
  have he := hf.measurableEmbedding hi
  exact ⟨_, _, hf, he.measurable_invFun, funext he.leftInverse_invFun⟩

section Pi

variable [∀ i, StandardBorelSpace (X i)]

theorem exists_joint {E : ∀ i, Events (X i) R}
    (hE : ∀ i, (E i).IsCountablyAdditive) (hc : ∀ i j, (E i).Commutes (E j)) :
    ∃ J : Events (∀ i, X i) R, J.IsCountablyAdditive ∧ ∀ i, J.marginal i = E i := by
  cases subsingleton_or_nontrivial R
  · exact ⟨default, isCountablyAdditive_of_subsingleton _, fun _ => Subsingleton.elim _ _⟩
  have : ∀ i, Nonempty (X i) := fun i => (E i).nonempty
  choose f g hf hg he using fun i => cantor_retract (X i)
  obtain ⟨J, hJ, hJE⟩ := exists_joint_cantor _ (fun i => (hE i).push _ (hf i))
    (fun i j => ((hc i j).push_left _ _).push_right _ _)
  have hp : Measurable (fun x : ι → ℕ → Bool => fun i => g i (x i)) :=
    _root_.Measurable.of_eval (fun i => (hg i).comp (measurable_pi_apply i))

  refine ⟨_, hJ.push _ hp, fun i => ?_⟩
  rw [marginal_push]
  refine Eq.trans (b := (J.marginal i).push _ (hg i)) ?_ ?_
  · exact (J.push_push _ (measurable_pi_apply i) _ (hg i)).symm
  · rw [hJE, push_push]
    simp only [he, push_id]

/-- Joint system with prescribed marginals. -/
noncomputable def joint {E : ∀ i, Events (X i) R}
    (hE : ∀ i, (E i).IsCountablyAdditive) (hc : ∀ i j, (E i).Commutes (E j)) :
    Events (∀ i, X i) R :=
  (exists_joint hE hc).choose

variable {E : ∀ i, Events (X i) R} (hE : ∀ i, (E i).IsCountablyAdditive)
  (hc : ∀ i j, (E i).Commutes (E j))

theorem joint_isCountablyAdditive : (joint hE hc).IsCountablyAdditive :=
  (exists_joint hE hc).choose_spec.1

@[simp] theorem marginal_joint (i : ι) : (joint hE hc).marginal i = E i :=
  (exists_joint hE hc).choose_spec.2 i

theorem eq_joint {J : Events (∀ i, X i) R} (hJ : J.IsCountablyAdditive)
    (h : ∀ i, J.marginal i = E i) : J = joint hE hc :=
  hJ.ext_pi (joint_isCountablyAdditive _ _) (fun i => by rw [h, marginal_joint])

theorem joint_preimage (i : ι) {s} (hs : MeasurableSet s) :
    joint hE hc (eval i ⁻¹' s) = E i s := by rw [← marginal_apply _ i hs, marginal_joint]

end Pi

section Prod

variable [StandardBorelSpace A] [StandardBorelSpace B]

theorem exists_joint₂ {E : Events A R} {F : Events B R}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive) (hc : E.Commutes F) :
    ∃ J : Events (A × B) R, J.IsCountablyAdditive ∧ J.fst = E ∧ J.snd = F := by
  cases subsingleton_or_nontrivial R
  · exact ⟨default, isCountablyAdditive_of_subsingleton _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  have := E.nonempty
  have := F.nonempty
  obtain ⟨f, p, hf, hp, he⟩ := cantor_retract A
  obtain ⟨g, q, hg, hq, he'⟩ := cantor_retract B
  let G : Bool → Events (ℕ → Bool) R
    | false => E.push _ hf
    | true => F.push _ hg
  have hG : ∀ i, (G i).IsCountablyAdditive := by
    rintro (_|_)
    · exact hE.push _ hf
    · exact hF.push _ hg
  have hcf : (G false).Commutes (G true) := (hc.push_left _ hf).push_right _ hg
  obtain ⟨J, hJ, hJG⟩ := exists_joint_cantor _ hG (by
    rintro (_|_) (_|_)
    · exact commutes_self _
    · exact hcf
    · exact hcf.symm
    · exact commutes_self _)
  refine ⟨_, hJ.push _ ((hp.comp (measurable_pi_apply false)).prodMk
    (hq.comp (measurable_pi_apply true))), ?_, ?_⟩

  · rw [fst_push]
    refine Eq.trans (b := (J.marginal false).push _ hp) ?_ ?_
    · exact (J.push_push _ (measurable_pi_apply _) _ hp).symm
    · simp only [hJG, G, push_push, he, push_id]
  · rw [snd_push]
    refine Eq.trans (b := (J.marginal true).push _ hq) ?_ ?_
    · exact (J.push_push _ (measurable_pi_apply _) _ hq).symm
    · simp only [hJG, G, push_push, he', push_id]

/-- Binary joint system. -/
noncomputable def joint₂ {E : Events A R} {F : Events B R}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive) (hc : E.Commutes F) :
    Events (A × B) R :=
  (exists_joint₂ hE hF hc).choose

variable {E : Events A R} {F : Events B R}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive) (hc : E.Commutes F)

theorem joint₂_isCountablyAdditive : (joint₂ hE hF hc).IsCountablyAdditive :=
  (exists_joint₂ hE hF hc).choose_spec.1

@[simp] theorem fst_joint₂ : (joint₂ hE hF hc).fst = E :=
  (exists_joint₂ hE hF hc).choose_spec.2.1

@[simp] theorem snd_joint₂ : (joint₂ hE hF hc).snd = F :=
  (exists_joint₂ hE hF hc).choose_spec.2.2

theorem joint₂_fst_preimage {s} (hs : MeasurableSet s) :
    joint₂ hE hF hc (Prod.fst ⁻¹' s) = E s := by rw [← fst_apply _ hs, fst_joint₂]

theorem joint₂_snd_preimage {s} (hs : MeasurableSet s) :
    joint₂ hE hF hc (Prod.snd ⁻¹' s) = F s := by rw [← snd_apply _ hs, snd_joint₂]

theorem joint₂_apply_prod {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    joint₂ hE hF hc (s ×ˢ t) = E s * F t := by
  rw [apply_prod _ hs ht, fst_joint₂, snd_joint₂]

theorem eq_joint₂ {J : Events (A × B) R} (hJ : J.IsCountablyAdditive)
    (h₁ : J.fst = E) (h₂ : J.snd = F) : J = joint₂ hE hF hc :=
  hJ.ext_prod (joint₂_isCountablyAdditive _ _ _)
    (by rw [h₁, fst_joint₂]) (by rw [h₂, snd_joint₂])

end Prod

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
