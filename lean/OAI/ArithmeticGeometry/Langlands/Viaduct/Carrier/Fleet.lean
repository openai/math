module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Batch of well-spaced samples
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open Filter

/-- A batch indexed by a countable free ultrafilter; samples have common margin. -/
structure Fleet (u : UFrame ℕ) (n : ℕ) where
  ι : Type
  [ct : Countable ι]
  [inf : Infinite ι]
  base : UFrame ι
  [ci : base.CI]
  pull : Fin n → base.Reindex u

attribute [instance] Fleet.ct Fleet.inf Fleet.ci

def Fleet.Spaced {u : UFrame ℕ} {n : ℕ} (f : Fleet u n) : Prop :=
  ∀ D : ℕ → ℕ → Prop, (∀ a b, D a b → D b a) → (∀ a, ∀ᶠ b in u.f, D a b) →
    ∀ᶠ j in f.base.f, Pairwise (fun i k => D (f.pull i j) (f.pull k j))

lemma fleet (u : UFrame ℕ) [u.CI] (n : ℕ) : ∃ f : Fleet u n, f.Spaced := by
  induction n with
  | zero =>
    refine ⟨⟨ℕ, u, Fin.elim0⟩, fun _ _ _ => .of_forall fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    let p : Fin (n+1) → (u.prod f.base).Reindex u :=
      Fin.cases (u.prodFst f.base) fun i => (f.pull i).comp (u.prodSnd f.base)
    refine ⟨⟨ℕ × f.ι, u.prod f.base, p⟩, ?_⟩
    intro D sym far
    change ∀ᶠ j in (u.prod f.base).f, Pairwise (fun i k => D (p i j) (p k j))
    rw [UFrame.eventually_prod]
    refine .of_forall fun a => ?_
    have ha : ∀ᶠ b in f.base.f, ∀ i, D a (f.pull i b) :=
      eventually_all.mpr fun i => (f.pull i).tendsto.eventually (far a)
    filter_upwards [hf D sym far, ha] with b hb hab
    intro i k
    cases i using Fin.cases <;> cases k using Fin.cases
    · exact fun h => (h rfl).elim
    · exact fun _ => hab _
    · exact fun _ => sym _ _ (hab _)
    · exact fun h => hb (ne_of_apply_ne _ h)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
