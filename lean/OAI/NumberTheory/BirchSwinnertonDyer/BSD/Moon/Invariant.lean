module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Sections as path invariants
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

variable {X Y : Land}

/-- Separation principle for path-invariant predicates. -/
theorem jet_local (P : X.Pt → Prop)
    (h : ∀ ⦃x y⦄, Jet x y → (P x ↔ P y))
    (Q : X.Pt → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → (∀ y, P (f y)) → ∀ y, Q (f y))
    (x) (hx : P x) : Q x := by
  obtain ⟨U, a⟩ := jet_open P h
  have m z : P z ↔ z ∈ Set.range (X.ι U) := by rw [a, Land.range_ι]; rfl
  obtain ⟨y, rfl⟩ := (m x).mp hx
  exact k _ (X.op_ι U).et (fun y => (m _).mpr ⟨y, rfl⟩) y

namespace Box

variable {A B : Box X} {f : Y ⟶ X}

theorem Lives.gl (a : A.Lives) {s : ∀ x, A.stalk (f x)}
    (h : ∀ ⦃x y⦄ (t : Jet x y), A.fly (t.map f) (s x) = s y) :
    A.Gl f s := by
  refine A.descent _ ⟨?_⟩
  intro Z g R k z
  refine A.realize (g ≫ f) (fun z v => v = s (g z) → R z) ?_ z _ rfl
  intro W i hi e he
  refine jet_local (fun w => e w = s (g (i w))) ?_ (fun w => R (i w)) ?_
  · intro x y t
    rw [← (a (t.map (i ≫ g ≫ f))).1.eq_iff, he.fly, t.map_comp, (t.map i).map_comp]
    exact iff_of_eq (congrArg (e y = ·) (h ((t.map i).map g)))
  · intro T j hj hjr
    exact k (j ≫ i) (hj.comp hi) ((he.res j).congr hjr)

theorem Lives.gl_id (a : A.Lives) {s : ∀ x, A.stalk x}
    (h : ∀ ⦃x y⦄ (t : Jet x y), A.fly t (s x) = s y) :
    A.Gl (𝟙 X) s :=
  a.gl (fun _ _ t => by
    rw [t.map_id]
    exact h t)

theorem Lives.glMap (b : B.Lives) {z : ∀ x, homAt A B x}
    (h : ∀ ⦃x y⦄ (t : Jet x y) α,
      B.fly t (z x α) = z y (A.fly t α)) :
    GlMap A B z :=
  fun _ _ _ hs => b.gl fun _ _ t => by rw [h, hs.fly]

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
