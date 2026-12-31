module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

/-!
# An encoding map to a scale window

Y = transferred Archimedean ambient, ice = its balls up to QP.
L = full lattice, with inclusion-like map lat and reduction red.
Round from Y to L mod ice 1 and take the image of the reduction.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit

variable {R V X Y L : Type} [Ring R]
  [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup L] [Module R L]
  {B : Ball R V}

def Aligns (W : Window B X) (ice : HR → Submodule R Y)
    (lat : L →ₗ[R] Y) (red : L →ₗ[R] V) (f : ice topCut →ₗ[R] X) : Prop :=
  ∀ (y : ice topCut) (p : L), lat p - (y : Y) ∈ ice 1 → W.Rep 1 (red p) (f y)

/-- Junk without validity hypotheses. -/
def encode (W : Window B X) (ice : HR → Submodule R Y)
    (lat : L →ₗ[R] Y) (red : L →ₗ[R] V) : ice topCut →ₗ[R] X :=
  Classical.epsilon (Aligns W ice lat red)

structure Valid (W : Window B X) (ice : HR → Submodule R Y)
    (lat : L →ₗ[R] Y) (red : L →ₗ[R] V) (hz : HZ →+* Module.End R Y) : Prop where
  round (y : Y) : ∃ p, lat p - y ∈ ice 1
  rep {d : HZ} (hd : Den d) {y : ice topCut} {p : L} :
    lat p - hz d y ∈ ice d.intReal → W.Rep d (red p) (encode W ice lat red y)
  surj : Function.Surjective (encode W ice lat red)
  ker {y : ice topCut} : encode W ice lat red y = 0 ↔ (y : Y) ∈ ice 1

lemma Valid.rep_one {W : Window B X} {ice : HR → Submodule R Y}
    {lat : L →ₗ[R] Y} {red : L →ₗ[R] V} {hz : HZ →+* Module.End R Y}
    (h : Valid W ice lat red hz)
    {y : ice topCut} {p : L} (hp : lat p - (y : Y) ∈ ice 1) :
    W.Rep 1 (red p) (encode W ice lat red y) := by
  apply h.rep Den.one
  rw [map_one, intReal_one]
  exact hp

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit
