module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Reindex

/-!
# Repatriating complete profiles: finite stage interfaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Remote

open scoped Classical
open Counter

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
variable {p : Finset I}

structure Basin
    (φ : Profile k I) (t : Test k I) (w : ℝ)
    (C : Room k (p : Set I)) (D : Pre (o k) k (p : Set I))
    (ext : C.toPre.Hom D) (z : ℕ → D.V) (green : D.Doc Unit → ℝ → Prop)
    : Prop where
  width : 0 ≤ w
  nn {x a} : green x a → 0 ≤ a
  zero : green 0 0
  drop {x y a} : x ≤ y → green y a → green x a
  plus {x y a b} : green x a → green y b → green (x + y) (soft w a b)
  trade {u : Test k I} : u.On p → φ u ≤ 1 →
    ∀ (v : ℕ → D.V) x a, green (D.bill (D.eval u.Q v) * x) a →
      green (D.bill (D.eval u.P v) * x) a
  generators (n : ℕ) (x) : green (D.bill (D.eval t.Q z) ^ n * push ext x) (C.charge.ofBill x)
  target (n : ℕ) (x a) :
    green (D.bill (D.eval t.P z) ^ n * push ext x) a → φ t ^ n * C.charge.ofBill x ≤ a

def Solve : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} [Finite s] {p : Finset I}, Active s p →
  ∀ (R : Room k s) {t : Test k I}, t.On p →
  ∀ {w : ℝ} {C : Room k (p : Set I)} {D : Pre (o k) k (p : Set I)} {ext z green},
    C.width p = R.width p → Basin R.profile t w C D ext z green →
    ∃ E : Room k (p : Set I), Nonempty (C.Hom E) ∧ E.profile ≤ R.profile ∧
      ∃ x, R.profile t ≤ E.h (E.eval t.P x) ∧ E.h (E.eval t.Q x) ≤ 1

end Remote

end OAI.NumberTheory.Langlands.BlochKato.Price
