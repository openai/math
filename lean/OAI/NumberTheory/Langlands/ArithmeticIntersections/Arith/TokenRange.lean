module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Lifting diagrams along token embeddings
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Token
variable {R S : Arith}

/-- A bundle is encoded by just one token. -/
def Bundle.token (A : R.Bundle) : R.Token := .fiber A.iso

theorem Bundle.token_injective : Injective (Bundle.token (R := R)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  cases h
  rfl

namespace Map

variable (m : Map R S)

theorem token_bundle (A : R.Bundle) : m.token A.token = (m.bundle A).token := rfl

theorem isBundle_of_c (X : R.C) [h : IsBundle (m.c X)] : IsBundle X := by
  constructor
  intro T f hf
  apply m.faithfulC
  rw [m.c.map_zero]
  apply h.detectInto
  apply (m.fiber.app X).hom_isIso.cancel_right.mp
  simpa [hf] using m.fiber.natural f

theorem bundle_mem_range_iff (A : S.Bundle) :
    A ∈ range m.bundle ↔ A.token ∈ range m.token := by
  constructor
  · rintro ⟨B, rfl⟩; exact ⟨B.token, rfl⟩
  · obtain ⟨Y, Q, i, hy⟩ := A
    rintro ⟨t, e⟩
    cases t <;> cases e
    rename_i X P j
    exact ⟨⟨X, P, j, m.isBundle_of_c X⟩, rfl⟩

theorem obj_mem_range_iff (s : Side) (X : s.cat S) :
    Token.obj s X ∈ range m.token ↔ X ∈ range (s.functor m) := by
  constructor
  · rintro ⟨t, e⟩
    cases t <;> cases e
    exact ⟨_, rfl⟩

  · rintro ⟨Y, rfl⟩; exact ⟨.obj s Y, rfl⟩

variable (hm : Injective m.token)
include hm

theorem bundle_inj : Injective m.bundle := fun _ _ e =>
  Bundle.token_injective (hm (by rw [token_bundle, token_bundle, e]))

theorem obj_inj (s : Side) : Injective (s.functor m) := by
  intro X Y e
  have h : m.token (.obj s X) = m.token (.obj s Y) := by simp only [token, e]
  cases hm h
  rfl

theorem arr_mem_range_iff (s : Side) {X Y : s.cat R}
    (f : Mor (s.functor m X) (s.functor m Y)) :
    Token.arr s f ∈ range m.token ↔ ∃ g : Mor X Y, (s.functor m).map g = f := by
  constructor
  · rintro ⟨t, e⟩
    cases t <;> try contradiction
    rename_i s' X' Y' g
    rw [token] at e
    cases (Token.arr.inj e).1
    obtain ⟨-, hx, hy, -⟩ := Token.arr.inj e
    cases m.obj_inj hm _ (eq_of_heq hx)
    cases m.obj_inj hm _ (eq_of_heq hy)
    cases e
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨.arr s g, rfl⟩

theorem mul_mem_range_iff (s : Side) {X Y Z : s.cat R}
    (i : IsoA (s.functor m X ⊗ₒ s.functor m Y) (s.functor m Z)) :
    Token.mul s i ∈ range m.token ↔
    ∃ j : IsoA (X ⊗ₒ Y) Z,
      ((s.functor m).mul X Y).trans ((s.functor m).iso j) = i := by
  constructor
  · rintro ⟨t, e⟩
    cases t <;> try contradiction
    rename_i s' X' Y' Z' j
    rw [token] at e
    cases (Token.mul.inj e).1
    obtain ⟨-, hx, hy, hz, -⟩ := Token.mul.inj e
    cases m.obj_inj hm _ (eq_of_heq hx)
    cases m.obj_inj hm _ (eq_of_heq hy)
    cases m.obj_inj hm _ (eq_of_heq hz)
    cases e
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨.mul s j, rfl⟩

theorem unit_mem_range_iff (s : Side) {X : s.cat R}
    (i : IsoA (tUnit (s.cat S)) (s.functor m X)) :
    Token.unit s i ∈ range m.token ↔
    ∃ j : IsoA (tUnit (s.cat R)) X, (s.functor m).unit.trans ((s.functor m).iso j) = i := by
  constructor
  · rintro ⟨t, e⟩
    cases t <;> try contradiction
    rename_i s' X' j
    rw [token] at e
    cases (Token.unit.inj e).1
    obtain ⟨-, hx, -⟩ := Token.unit.inj e
    cases m.obj_inj hm _ (eq_of_heq hx)
    cases e
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨.unit s j, rfl⟩

theorem fiber_mem_range_iff {X : R.C} {P : R.G}
    (i : IsoA (S.η (m.c X)) (m.g P)) :
    Token.fiber i ∈ range m.token ↔
    ∃ j : IsoA (R.η X) P, (m.fiber.app X).trans (m.g.iso j) = i := by
  constructor
  · rintro ⟨t, e⟩
    cases t <;> try contradiction
    rename_i X' P' j
    rw [token] at e
    obtain ⟨hx, hp, -⟩ := Token.fiber.inj e
    cases m.obj_inj hm .c hx
    cases m.obj_inj hm .g hp
    cases e
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨.fiber j, rfl⟩

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
