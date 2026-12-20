module
public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Diagonal

/-- Upper bound coefficient, with the age integral in closed form.
`a` vertical span, `C` horizontal width, `t` threshold; integrate from age `u`. -/
def bound (B : Box) (a C t u : ℝ) : ℝ :=
  (a * B.band.upper + C) / (B.h * a * C) *
    ((t - u)⁺ ^ 2 - (t - B.h)⁺ ^ 2) / 2

/-- Index of a rectangular generator.
Label, age prefix, vertical packet depth, horizontal packet depth. -/
@[ext] structure Tile (G : Type*) where
  g : G
  u : ℝ
  d : ℝ
  e : ℝ

variable {G : Type*}

def Tile.Ok (q : Tile G) (B : Box) (t : ℝ) : Prop :=
  q.u ∈ Set.Icc 0 B.h ∧ 0 ≤ q.d ∧ 0 ≤ q.e ∧ q.u + q.d + q.e / B.band.lower < t

def Tile.map {G' : Type*} (q : Tile G) (f : G → G') : Tile G' :=
  ⟨f q.g, q.u, q.d, q.e⟩

variable {A : Stage} [A.Tensor] {X Y : A.Obj}

def Tile.cut (q : Tile G) (age : ℝ → X.DCut)
    (v : G → ℝ → X.DCut) (z : G → ℝ → Y.DCut) : (X ⊗ₒ Y).DCut :=
  (age q.u ⊓ v q.g q.d) ⊗ᵈ z q.g q.e

/-- Diagonal estimate on a box, with any finite test family. -/
def Bound (B : Box) (a C : ℝ) (age : ℝ → X.DCut)
    (v : G → ℝ → X.DCut) (z : G → ℝ → Y.DCut) : Prop :=
  ∀ (t : ℝ) {u : ℝ}, u ∈ Set.Icc 0 B.h →
    ∀ {ι : Type} (s : Finset ι) (q : ι → Tile G), (∀ i ∈ s, (q i).Ok B t) →
      gap (s.sup fun i => (q i).cut age v z) (age u ⊗ᵈ (⊤ : Y.DCut))
        ≤ X.vol * Y.vol * bound B a C t u

variable {B : Box} {a C : ℝ} {age : ℝ → X.DCut}
  {v : G → ℝ → X.DCut} {z : G → ℝ → Y.DCut}

theorem Bound.comp (h : Bound B a C age v z) {G' : Type*} (f : G' → G) :
    Bound B a C age (fun g => v (f g)) (fun g => z (f g)) :=
  fun t _ hu _ s q hq => h t hu s (fun i => (q i).map f) hq

end OAI.NumberTheory.BSD.Diagonal
