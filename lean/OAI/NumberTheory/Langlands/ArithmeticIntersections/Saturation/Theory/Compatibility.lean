module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory
import Mathlib.Data.Fintype.Order

/-!
# Compatibility, an enriched positive diagram

We use a back-and-forth invariant called compatibility of pairs of tokens:
small-model atoms on finite tuples in the first model hold also in the
second. The "atoms" say that a tuple can be realized as the image of a
specified tuple in a specified small model. They are strong enough to
recover homs (by LS).
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

namespace Theory

variable {T : Theory} {A B C : T.Model}

/-- A one-way back-and-forth invariant for pairs. Includes the condition for
the empty tuple, that if a small model maps to `A` then it maps to `B`. -/
def Compatible (P : Set (T.Tok A × T.Tok B)) : Prop :=
  ∀ ⦃C : T.Model⦄ ⦃f : T.Tok C → T.Tok A⦄, #(T.Tok C) ≤ 𝔠 → Hom f →
    ∀ ⦃I : Type⦄ [Finite I] (c : I → T.Tok C) (b : I → T.Tok B),
      (∀ i, (f (c i), b i) ∈ P) →
        ∃ g, Hom g ∧ ∀ i, g (c i) = b i

namespace Compatible

variable {P : Set (T.Tok A × T.Tok B)}

theorem mono (h : Compatible P) {Q} (hQ : Q ⊆ P) : Compatible Q :=
  fun _ _ hC hf _ _ c b p => h hC hf c b (fun i => hQ (p i))

theorem of_hom {f : T.Tok A → T.Tok B} (hf : Hom f)
    (hp : ∀ a b, (a, b) ∈ P → f a = b) : Compatible P :=
  fun _ _ _ hg _ _ _ _ p => ⟨_, hf.comp hg, fun i => hp _ _ (p i)⟩

theorem precomp (h : Compatible P) {f : T.Tok C → T.Tok A} (hf : Hom f) :
    Compatible {p | (f p.1, p.2) ∈ P} :=
  fun _ _ hD hg _ _ c b p => h hD (hf.comp hg) c b p

theorem iUnion {ι : Type*} [Nonempty ι] {Ps : ι → Set (T.Tok A × T.Tok B)}
    (hd : Directed (· ⊆ ·) Ps) (h : ∀ j, Compatible (Ps j)) :
    Compatible (⋃ j, Ps j) := by
  intro D f hD hf I _ c b p
  choose s hs using fun i => mem_iUnion.mp (p i)
  obtain ⟨j, hj⟩ := hd.finite_le s
  exact h j hD hf c b (fun i => hj i (hs i))

theorem right_unique (ls : LS T 𝔠) (h : Compatible P) {a b b'}
    (p : (a, b) ∈ P) (p' : (a, b') ∈ P) : b = b' := by
  obtain ⟨D, e, he, hD, hsub⟩ := ls A {a} (le_trans (by simp) aleph0_lt_continuum.le)
  obtain ⟨d, rfl⟩ := hsub (mem_singleton a)
  obtain ⟨g, -, hg⟩ := h hD he.hom (fun _ => d) (cond · b b')
    (by rintro (_|_); exact p'; exact p)
  exact (hg true).symm.trans (hg false)

end Compatible

/-- Test the hom property by checking after precomposition,
only requiring agreement on a tuple. -/
theorem hom_of_local (ls : LS T 𝔠) {f : T.Tok A → T.Tok B}
    (h : ∀ (D : T.Model) (e : T.Tok D → T.Tok A), #(T.Tok D) ≤ 𝔠 → Hom e →
      ∀ (n : ℕ) (d : Fin n → T.Tok D), ∃ g, Hom g ∧ ∀ i, g (d i) = f (e (d i))) :
    Hom f := by
  intro n s a ha
  have sz : #(range a) ≤ 𝔠 := mk_range_le.trans (by
    rw [mk_fin]
    exact natCast_lt_aleph0.le.trans aleph0_lt_continuum.le)
  obtain ⟨D, e, he, hD, hsub⟩ := ls A _ sz
  choose d hd using fun i => hsub (mem_range_self i)
  have hd' : e ∘ d = a := funext hd
  subst a
  obtain ⟨g, hg, hag⟩ := h D e hD he.hom n d
  rw [← show g ∘ d = f ∘ e ∘ d from funext hag]
  exact hg (he.refl ha)

theorem Compatible.hom {P : Set (T.Tok A × T.Tok B)}
    (ls : LS T 𝔠) (h : Compatible P) {f} (hf : ∀ a, (a, f a) ∈ P) : Hom f :=
  hom_of_local ls (fun _ _ hD he _ d => h hD he d _ (fun _ => hf _))

end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
