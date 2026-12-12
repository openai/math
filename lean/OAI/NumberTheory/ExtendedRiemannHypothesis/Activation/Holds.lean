module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic

/-!
# From holdings to taps

We allow "free" holdings in the virtual tests, not just literally local
information. Every such holding is also an available tap, with intercept 0.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Function

variable {R L X : Type} [CommRing R] [Finite L] {T : Bose R L X} {s : Plane}

/-- A held label signal (at a site) tapped at intercept zero. -/
theorem Taps.holds {z : L → R} (h : T.label.center.Holds s z) :
    T.Taps (Signal.C z) ⟨s, 0⟩ := by
  suffices ∀ {u : Plane} {A : Type} {x : L → A}, T.label.center.Holds u x →
      ∀ f : A → R, T.Taps (Signal.C (f ∘ x)) ⟨u, 0⟩ from this h id
  intro u A x hx
  induction hx with
  | actual h =>
      intro f
      exact .has (fun _ _ e => congrArg f (h e))
  | @segment u v _ _ _ _ a b ha hb hab ih₁ ih₂ =>
      intro f
      have : a • (⟨u, 0⟩ : Pair) + b • (⟨v, 0⟩ : Pair) = ⟨a • u + b • v, 0⟩ :=
        Pair.ext rfl (by simp)
      rw [← this]
      exact .convex (ih₁ f) (ih₂ f) ha hb hab
  | @combine _ A B _ x y z' _ _ h ihx ihy =>
      intro f
      classical
      have hfac : FactorsThrough (f ∘ z') (fun l => (x l, y l)) :=
        fun _ _ e => congrArg f (h _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      obtain ⟨g, eq⟩ := (factorsThrough_iff _).mp hfac
      -- Expand a function of both signals as a sum over the first signal's range.
      let δ (a b : A) : R := if a = b then 1 else 0
      let I := (Set.finite_range x).toFinset
      have : f ∘ z' = ∑ a ∈ I, (δ a ∘ x) * ((g ∘ Prod.mk a) ∘ y) := by
        rw [eq]
        funext l
        have : x l ∈ I := by simp [I]
        simp [Finset.sum_apply, δ, this]
      rw [this, map_sum]
      apply Taps.sum
      intro a _
      rw [map_mul]
      simpa only [zero_add] using (ihx (δ a)).mul (ihy (g ∘ Prod.mk a))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
