module

public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.FPi

/-!
# Thermal coordinate syntax

An auxiliary notation for thermal references/readings. `t : Tone A` is a (signed)
temperature assignment to some product coordinates on a finite register `A`.
It is encoded by the scalar function `t a b`, the maximum temperature where the
coordinates differ (totalized to zero on the diagonal), so it does not depend on
the particular coordinatization of a reading. It determines an entropy state
`Tone.state G t` in any entropy geometry. The realization witness `Tone.Good t`
is needed to get its properties. See manuscript P9, SR Hermitian charts,
SW/E2; `Tilt` directory.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

abbrev Tone (A : Lab finiteKit) := A → A → ℝ

namespace Tone

open scoped Classical

variable {A B : Lab finiteKit}

def shift (t : Tone A) (s : ℝ) : Tone A :=
  fun a b => if a = b then 0 else t a b + s

def full (A : Lab finiteKit) (s : ℝ) : Tone A :=
  fun a b => if a = b then 0 else s

def pull (f : A → B) (t : Tone B) : Tone A :=
  fun a b => t (f a) (f b)

/-- A single nonnegative-temperature reading. (Signed OK for bijective `f`.) -/
def single {X : Type*} (f : A → X) (s : ℝ) : Tone A :=
  fun a b => if f a = f b then 0 else s

def product (t : Tone A) (u : Tone B) : Tone (A.prod B) :=
  fun a b =>
    if a.1 = b.1 then u a.2 b.2 else
    if a.2 = b.2 then t a.1 b.1 else max (t a.1 b.1) (u a.2 b.2)

def ofParts {ι : Type} [Fintype ι] {L : ι → Lab finiteKit} (p : Parts A L)
    (s : ι → ℝ) : Tone A := fun a b =>
  let z := Finset.univ.filter fun i => p.get i a ≠ p.get i b
  if h : z.Nonempty then z.sup' h s else 0

def Good (t : Tone A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (L : ι → Lab finiteKit)
    (p : Parts A L) (s : ι → ℝ), ofParts p s = t

lemma good_ofParts {ι : Type} [Fintype ι] {L : ι → Lab finiteKit}
    (p : Parts A L) (s : ι → ℝ) : Good (ofParts p s) :=
  ⟨ι, inferInstance, L, p, s, rfl⟩

/-- The entropy state, or zero on bad tones. -/
def state (G : Geo finiteKit) (t : Tone A) : State G A :=
  if Good t then Classical.epsilon fun x =>
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Lab finiteKit)
      (p : Parts A L) (s : ι → ℝ),
      ofParts p s = t ∧ tensPi p (fun i => anchor G _ (s i)) = x
  else 0

end Tone

end OAI.NumberTheory.Langlands.BlochKato
