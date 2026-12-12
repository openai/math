module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic

/-!
# Virtual tags

A `VTag` is a certificate obtainable after some sequence of cheap mask steps.
It should remain obtainable even when starting at an arbitrary extended system;
this way we'll be able to concatenate the paths required for several certificates.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y : Type} [CommRing R]

/-- A tag for the signal on labels `z`, obtainable virtually with a profile satisfying
`req` (typically a lower bound on a specified region). -/
def VTag (T : Bose R L X) (p n : ℕ) (z : L → R) (req : PL → Prop) : Prop :=
  ∀ {Y : Type} [Finite Y] {U : Bose R L Y} {e : X → Y}, T.Embeds U e →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ (Z : Type) (V : Bose R L Z) (d : Y → Z),
        U.Path V d ε ∧ ∃ g, V.Tag p n (Signal.C z) g ∧ req g

variable {T : Bose R L X} {U : Bose R L Y} {p n : ℕ} {z : L → R} {req : PL → Prop}

lemma Embeds.vtag {e : X → Y} (he : T.Embeds U e) (hz : T.VTag p n z req) :
    U.VTag p n z req :=
  fun he' _ hε => hz (he.trans he') hε

lemma VTag.mono (hz : T.VTag p n z req) {req' : PL → Prop} (h : ∀ g, req g → req' g) :
    T.VTag p n z req' := by
  intro _ _ _ _ he _ hε
  obtain ⟨Z, V, d, hp, g, ht, hr⟩ := hz he hε
  exact ⟨Z, V, d, hp, g, ht, h g hr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
