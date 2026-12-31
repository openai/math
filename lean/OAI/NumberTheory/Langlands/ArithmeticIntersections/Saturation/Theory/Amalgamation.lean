module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory.Compatibility

/-!
# Amalgamation of compatible pairs

Compatibility permits amalgamation by ultralimit. It does *not* require
an amalgamation axiom of the class.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

namespace Theory

variable {T : Theory} {A B C : T.Model}

/-- Use a countably incomplete ultrafilter over a product with ℕ. -/
theorem Ultracones.cone (ultra : Ultracones T) {ι : Type}
    (l : Filter ι) [l.NeBot] (M : ι → T.Model) : Nonempty (Cone l M) := by
  let l' : Filter (ι × ℕ) := l ×ˢ (atTop : Filter ℕ)
  let u := Ultrafilter.of l'
  have h : Tendsto Prod.fst (u : Filter (ι × ℕ)) l :=
    tendsto_fst.mono_left (Ultrafilter.of_le l')
  obtain ⟨c⟩ := ultra u ⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le l')⟩ (M ∘ Prod.fst)
  exact ⟨{
    apex := c.apex
    eval x := c.eval fun j => x j.1
    congr e := c.congr (h.eventually e)
    hom f e := c.hom (fun j => f j.1) (h.eventually e)
  }⟩

namespace Compatible

variable {P : Set (T.Tok A × T.Tok B)}

/-- Partial solutions over a small set of tokens and finitely many pairs. -/
theorem approx (ls : LS T 𝔠) (h : Compatible P)
    (X : Set (T.Tok A)) (hX : #X ≤ 𝔠) (F : Finset P) :
    ∃ p : T.Tok A → T.Tok B,
      (∀ (D : T.Model) (f : T.Tok D → T.Tok A), Hom f → range f ⊆ X → Hom (p ∘ f)) ∧
      ∀ z ∈ F, p z.1.1 = z.1.2 := by
  let a : F → T.Tok A := fun z => z.val.val.1
  have ha : #(range a) ≤ 𝔠 := mk_range_le.trans <|
    (mk_lt_aleph0_iff.mpr (inferInstance : Finite F)).le.trans aleph0_lt_continuum.le
  obtain ⟨D, e, he, hD, hs⟩ := ls A (X ∪ range a) <| (mk_union_le ..).trans
    (add_le_of_le aleph0_lt_continuum.le hX ha)
  have hinv (x) (hx : x ∈ X ∪ range a) : e (invFun e x) = x := invFun_eq (hs hx)
  obtain ⟨g, hg, hg'⟩ := h hD he.hom (fun z => invFun e (a z)) (fun z => z.val.val.2)
    (fun z => by rw [hinv _ (.inr (mem_range_self z))]; exact z.val.property)
  refine ⟨g ∘ invFun e, ?_, fun z hz => hg' ⟨z, hz⟩⟩
  intro D' f hf hsub
  have hc : e ∘ invFun e ∘ f = f :=
    funext fun d => hinv _ (.inl (hsub (mem_range_self d)))
  exact hg.comp (he.cancel (f := invFun e ∘ f) (hc.symm ▸ hf))

/-- Amalgamate all pairs simultaneously by taking a limit of partial solutions. -/
theorem amalgamate (ls : LS T 𝔠) (ultra : Ultracones T) (h : Compatible P) :
    ∃ (C : T.Model) (f : T.Tok A → T.Tok C) (g : T.Tok B → T.Tok C),
      Hom f ∧ Hom g ∧ ∀ a b, (a, b) ∈ P → f a = g b := by
  classical
  let S := {X : Set (T.Tok A) // #X ≤ 𝔠}
  let bot : S := ⟨∅, by simp⟩
  have : Nonempty S := ⟨bot⟩
  have : IsDirectedOrder S :=
    ⟨fun x y =>
      ⟨⟨_, (mk_union_le ..).trans (add_le_of_le aleph0_lt_continuum.le x.2 y.2)⟩,
        subset_union_left, subset_union_right⟩⟩
  let l : Filter (S × Finset P) := atTop ×ˢ atTop
  choose p hp he using fun i : S × Finset P => h.approx ls i.1.1 i.1.2 i.2
  have h₁ : Tendsto Prod.fst l atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd l atTop := tendsto_snd
  obtain ⟨c⟩ := ultra.cone l (fun _ => B)
  refine ⟨_, fun a => c.eval (fun i => p i a), fun b => c.eval (fun _ => b), ?_,
    c.hom (fun _ => id) (Eventually.of_forall fun _ => hom_id), ?_⟩
  · apply hom_of_local ls
    intro D f hD hf _ _
    let s : S := ⟨range f, mk_range_le.trans hD⟩
    refine ⟨_, c.hom (fun i => p i ∘ f) ?_, fun _ => rfl⟩
    exact (h₁.eventually (eventually_ge_atTop s)).mono (fun i hi => hp i D f hf hi)
  · intro a b hab
    apply c.congr
    let z : P := ⟨_, hab⟩
    exact (h₂.eventually (eventually_ge_atTop {z})).mono
      (fun i hi => he i z (Finset.singleton_subset_iff.mp hi))

end Compatible
end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
