module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paints

/-!
# From stars to spans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply

variable {A : Face} {x y : Ramp g.clock I}

def SpotLit (U : UFrame I) (A : Face) (x : Ramp g.clock I) : Prop :=
  A.slots.card = 1 ∧ ∃ y : Ramp g.clock I, Ramp.LE U.f y x ∧ y.shape = A ∧ ∃ n, y.Stars U n

namespace SpotLit

lemma sub (h : SpotLit U A x) : A ⊆ x.shape := by
  obtain ⟨_, _, le, rfl, _⟩ := h
  exact le.sub

lemma nonempty (h : SpotLit U A x) : A.Nonempty :=
  Finset.image_nonempty.mp (show A.slots.Nonempty from Finset.card_pos.mp (h.1.symm ▸ Nat.zero_lt_one))

lemma mono (h : SpotLit U A x) (le : Ramp.LE U.f x y) : SpotLit U A y := by
  obtain ⟨slots, _, le', rfl, star⟩ := h
  exact ⟨slots, _, le'.trans le, rfl, star⟩

lemma full {n} (stars : x.Stars U n) (slots : x.shape.slots = {n}) :
    SpotLit U x.shape x :=
  ⟨by simp [slots], x, Ramp.LE.refl, rfl, n, stars⟩

lemma lights (h : SpotLit U A x) {r X} (paints : Paints U r x X) (P : Nat.Primes)
    (range : ∀ a ∈ x.shape, g.d.Range g.clock (Real.log P) (X a)) :
    Service.Lights (g := g) P A x.shape X where
  sub := h.sub
  slots := h.1
  range := range
  spans z := by
    obtain ⟨_, y, le, rfl, _, star⟩ := h
    obtain ⟨w, e⟩ := (paints.mono le).spans (G := y.shape) star (by rfl) z
    rw [LinearMap.comp_apply] at e
    exact ⟨_, e⟩

end SpotLit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
