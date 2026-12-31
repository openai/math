module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Boosts.Boost

/-!
# Nominal specifications on orchestras
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Gait.Orchestra
open Studio Concerto TopologicalSpace
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def tactus {E : Point} (O : Orchestra K E) (d : Desk K) : Tactus O.standard where
  OK := fun {x y} (l : Label K) => x ≠ y ∧ l.Valid
  booster := fun {x y} l => x ≠ y ∧ d.Boosts y l
  tests := tests
  Chart := OpenNormalSubgroup K × (ℕ → ℝ)
  Cheap := fun c (l : Label K) k => l.Cheap c.1 c.2 (dy k)

variable {E : Point} (O : Orchestra K E) (d : Desk K)

theorem ok {x y} (ne : x ≠ y) {l : Label K} (v : l.Valid) :
    (O.tactus d).OK (x := x) (y := y) l := ⟨ne,v⟩

theorem ok_in {x y} {l : Label K} (v : (O.tactus d).OK (x := x) (y := y) l) :
    l ∈ tests 0.06 x y := ⟨v.1,v.2.allowed⟩

theorem genuine_tests (η) : (O.tactus d).Genuine (tests η) :=
  fun _ _ _ h => ⟨h.1,h.2.1⟩

end Gait.Orchestra

namespace Concerto
open scoped NNReal
variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

theorem hall_tame_stage (S : Finset ℕ) (t : C.Test) :
    (C.hall S t).tame ≤ C.stage.tame := by
  by_cases h : C.Ready S t
  · exact fun _ hx ↦ (h.tame.mp hx).1
  rw [hall, dite_eq_right h]

def hallTag (S : Finset ℕ) (t : C.Test) (x) :
    (C.hall S t).tame →ₗ[E.R] (C.tune x).tame where
  toFun z := ⟨z.val x, C.stage_eval (C.hall_tame_stage _ _ z.property) x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hallNote (S : Finset ℕ) (t : C.Test) (x k) :
    (C.hall S t).tame →ₗ[E.R] (C.voice x k).tame where
  toFun z := ⟨_, C.tune_eval (C.hallTag S t x z).property k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Concerto
