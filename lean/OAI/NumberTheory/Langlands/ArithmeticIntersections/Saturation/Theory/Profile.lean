module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory.Compatibility

/-!
# Coding requests

On a set of variables we compare assignments by `Shares` (the pairs
are compatible). This multi-model condition to *share* an enriched
positive diagram is stable under ultralimit on the target side.

In order to request this for every assignment in every model, despite the
large number of models, we use a small profile. We need only that equal
profiles imply sharing.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

namespace Theory

variable {T : Theory} {A B C : T.Model}

variable {V : Type}

/-- Compatibility along two assignments. -/
def Shares (x : V → T.Tok A) (y : V → T.Tok B) : Prop :=
  ∀ ⦃D : T.Model⦄ ⦃f : T.Tok D → T.Tok A⦄, #(T.Tok D) ≤ 𝔠 → Hom f →
    ∀ ⦃I : Type⦄ [Finite I] (d : I → T.Tok D) (v : I → V),
      (∀ i, f (d i) = x (v i)) →
        ∃ g, Hom g ∧ ∀ i, g (d i) = y (v i)

theorem Shares.compatible {x : V → T.Tok A} {y : V → T.Tok B}
    (h : Shares x y) : Compatible (range (fun v => (x v, y v))) := by
  intro D f hD hf I _ d b p
  choose v hv using p
  obtain ⟨g, hg, e⟩ := h hD hf d v (fun i => congrArg Prod.fst (hv i).symm)
  exact ⟨g, hg, fun i => (e i).trans (congrArg Prod.snd (hv i))⟩

theorem Shares.trans {x : V → T.Tok A} {y : V → T.Tok B} {z : V → T.Tok C}
    (h : Shares x y) (k : Shares y z) : Shares x z := by
  intro D f hD hf I _ d v p
  obtain ⟨g, hg, e⟩ := h hD hf d v p
  exact k hD hg d v e

theorem Shares.reindex {W : Type} {x : V → T.Tok A} {y : V → T.Tok B}
    (h : Shares x y) (σ : W → V) : Shares (x ∘ σ) (y ∘ σ) :=
  fun _ _ hD hf _ _ d v => h hD hf d (σ ∘ v)

theorem Hom.shares {f : T.Tok A → T.Tok B} (hf : Hom f) (x : V → T.Tok A) :
    Shares x (f ∘ x) :=
  fun _ _ _ hg _ _ _ _ p => ⟨_, hf.comp hg, fun i => congrArg f (p i)⟩

theorem Cone.shares {ι : Type} {l : Filter ι} {M : ι → T.Model} (c : Cone l M)
    {x : V → T.Tok A} (y : ∀ i, V → T.Tok (M i))
    (h : ∀ᶠ i in l, Shares x (y i)) :
    Shares x (fun v => c.eval (fun i => y i v)) := by
  intro D f hD hf I _ d v p
  classical
  choose g hg using fun i =>
    show ∃ g, Shares x (y i) → Hom g ∧ ∀ j, g (d j) = y i (v j) from
      (by
        by_cases hi : Shares x (y i)
        · obtain ⟨g, e⟩ := hi hD hf d v p
          exact ⟨g, fun _ => e⟩
        · exact ⟨Classical.ofNonempty, fun hi' => (hi hi').elim⟩)
  exact ⟨_, c.hom g (h.mono fun i hi => (hg i hi).1), fun j =>
    c.congr (h.mono fun i hi => (hg i hi).2 j)⟩

def AuxVar : Type := (𝔠).out

abbrev Fact (T : Theory) := Σ n : ℕ, T.Sym n × (Fin n → AuxVar)

/-- Profile codes: which patterns with continuum-many auxiliary variables
are realizable, with some variables linked to the assignment. -/
abbrev Code (T : Theory) (V : Type) := Set (Set T.Fact × Set (AuxVar × V))

def facts (w : AuxVar → T.Tok A) : Set T.Fact :=
  {p | T.rel p.2.1 (w ∘ p.2.2)}

def profile (x : V → T.Tok A) : Code T V :=
  {p | ∃ w, p.1 ⊆ facts w ∧ ∀ i v, (i, v) ∈ p.2 → w i = x v}

theorem shares_of_profile {x : V → T.Tok A} {y : V → T.Tok B}
    (h : profile x ⊆ profile y) : Shares x y := by
  intro D f hD hf I _ d v p
  obtain ⟨j⟩ : #(T.Tok D) ≤ #AuxVar := hD.trans_eq (mk_out _).symm
  let w := f ∘ invFun j
  have hw t : w (j t) = f t := congrArg f (leftInverse_invFun j.injective t)
  have pat : (facts w, {p | w p.1 = x p.2}) ∈ profile x :=
    ⟨w, Subset.rfl, fun _ _ h => h⟩
  obtain ⟨z, hz, he⟩ := h pat
  refine ⟨z ∘ j, ?_, fun i => he _ _ ((hw _).trans (p i))⟩
  intro n s t ht
  apply @hz ⟨n, s, j ∘ t⟩
  change T.rel s (w ∘ j ∘ t)
  rw [show w ∘ j ∘ t = f ∘ t from funext fun _ => hw _]
  exact hf ht

end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
