module

public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Beal.PowerPrice

@[ext] structure Rig (A X : Type) [Field A] {S : Type} (ι : S → Type) where
  env : Env X
  tap : View Plane X
  top : S → ℝ
  coeff : ∀ s, ι s → X → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ (coeff s i x)

namespace Rig

variable {A X S : Type} [Field A] {ι : S → Type} (R : Rig A X ι)

lemma separates : R.tap.Separates :=
  fun _ _ h => R.tap_zero (h 0)

def Typed (I : S → Sector) : Prop :=
  ∀ s i, R.env.Typed (I s) (R.coeff s i)

def scale (g : ℝ) : Rig A X ι :=
  { R with
    tap := R.tap.map (g • ·)
    top := fun s => g * R.top s
    tap_zero := fun _ _ h => R.tap_zero (h 0 (smul_zero g)) }

variable [∀ s, Fintype (ι s)] {B C : Type} [CommRing B] [CommRing C]

/-- The input to the power leg of sensor `s`, evaluated in a field (or
polynomial ring) `B`. -/
def signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) : B :=
  ∑ i, z s i * e (R.coeff s i x)

lemma map_signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) (f : B →+* C) :
    f (R.signal e z s x) = R.signal (f.comp e) (fun t i => f (z t i)) s x := by
  simp [signal]

lemma signal_typed {I : S → Sector} (h : R.Typed I)
    (e : A →+* B) (z : ∀ s, ι s → B) (s : S) :
    R.env.Typed (I s) (R.signal e z s) := by
  intro x x' hr
  simp only [signal, h s _ hr]

end Rig
end OAI.NumberTheory.Beal.PowerPrice
