module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Site


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
open CategoryTheory Limits Filter Topology

structure QuietSource where
  C : Type
  [category : SmallCategory C]
  hom (X Y : C) : Nonempty (X ⟶ Y)

  term : C
  terminal : IsTerminal term
  pair (X Y : C) : BinaryFan X Y
  product (X Y) : IsLimit (pair X Y)

  q : C → C
  inc (X : C) : q X ⟶ X
  mono (X) : Mono (inc X)
  quiet_q (X) : IsIso (inc (q X))
  quiet_term : IsIso (inc term)
  quiet_pair (X Y) : IsIso (inc X) → IsIso (inc Y) → IsIso (inc (pair X Y).pt)
  factors {X Y : C} (f : X ⟶ Y) : IsIso (inc X) → ∃ g, g ≫ inc Y = f

  fiber {X Y : C} (f : X ⟶ Y) : PullbackCone f (inc Y)
  pullback {X Y : C} (f : X ⟶ Y) : IsLimit (fiber f)

  δ : C → ℝ
  nonneg (X) : 0 ≤ δ X
  iso {X Y} (e : X ≅ Y) : δ X = δ Y
  quiet (X) : IsIso (inc X) → δ X = 0
  prod (X Y) : δ (pair X Y).pt = δ X + δ Y
  le_add {X Y : C} (f : X ⟶ Y) : δ X ≤ δ Y + δ (fiber f).pt

attribute [instance] QuietSource.category

/-- Identify tests with the ultrapower (objects are sequences).
Silent = through a quiet probe; loss = ultralimit.
No assertion that spaces or labels themselves come by transfer. -/
structure QuietSource.Builds (Q : QuietSource) (u : Ultrafilter ℕ) (S : TestSite) where
  seq : S.T ≃ (ℕ → Q.C)
  join {X Y} : (∀ n, seq X n ⟶ seq Y n) → (X ⟶ Y)
  onto (X Y) : Function.Surjective (join (X := X) (Y := Y))
  join_eq {X Y} (a b : ∀ n, seq X n ⟶ seq Y n) :
    join a = join b ↔ ∀ᶠ n in u, a n = b n
  id (X) : join (fun _ => 𝟙 _) = 𝟙 X
  comp {X Y Z} (a : ∀ n, seq X n ⟶ seq Y n) (b : ∀ n, seq Y n ⟶ seq Z n) :
    join (fun n => a n ≫ b n) = join a ≫ join b
  silent {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    S.silent (join a) ↔ ∀ᶠ n in u, ∃ g, g ≫ Q.inc (seq Y n) = a n
  loss {X Y} (a : ∀ n, seq X n ⟶ seq Y n) :
    Tendsto (fun n =>
      ENNReal.ofReal (Q.δ (seq Y n) - Q.δ (seq X n) + Q.δ (Q.fiber (a n)).pt))
      u (𝓝 (S.loss (join a)))

/-- Test category and losses from ultrapower with real dimensions. -/
def TestSite.Dimensioned (S : TestSite) : Prop :=
  ∃ (Q : QuietSource) (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop ∧
    Nonempty (Q.Builds u S)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
