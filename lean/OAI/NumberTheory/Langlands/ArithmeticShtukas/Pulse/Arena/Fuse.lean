module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Recipe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube

/-!
# Arithmetic recoding budget
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections LatticeModifications Compression

variable {ι : Type} [Fintype ι] {E : GField}

namespace Arena
variable (D : Arena E)

abbrev Zone := (A : Lab finiteKit) → State D.gen A → Prop

/-- The stability properties we use from the horizontal region. -/
structure Stable (hor : D.Zone) : Prop where
  closed (A) : IsClosed {x | hor A x}
  clear {A x} : D.W.height x = 0 → hor A x
  dilate {A x} : hor A x → ∀ t : ℝ, 0 ≤ t → hor A (dilate t x)
  tens {A A' x y} : hor A x → hor A' y → hor _ (x ⊗ₑ y)
  push {A A' x} (e : Gate A A') : hor A x → hor _ (push e x)
  interp {A x y} : hor A x → hor A y → ∀ t ∈ Set.Icc (0 : ℝ) 1, hor _ (interp x y t)
  erase {A} {x : State D.gen A} :
    (∀ ε > (0 : ℝ), ∃ C, ∃ y, hor (A.prod C) y ∧ dist y (x ⊗ₑ 0) ≤ ε) → hor A x

def Thermal : Prop :=
  ∀ {ι : Type} [Fintype ι] {M : Lab finiteKit} (b : Box ι) (u : Option (Smooth ι M)),
    D.W.height (b.state D.gen u 1) = 0 ∧ ∀ j, ∀ {t : ℝ}, 0 ≤ t →
      D.send j t (b.state D.gen u 1) = b.state (D.loc j) u t

variable {A M : Lab finiteKit}

def Sparks (r : Recipe ι M A) (x : State D.gen A) (η : ℝ) (j : Post E) (t : ℝ) : Prop :=
  dist (D.send j t (r.output 1 x)) (r.output t (D.send j t x)) ≤ η * t

structure Fuse : Prop where
  contract {ι : Type} [Fintype ι] {M A : Lab finiteKit} (r : Recipe ι M A)
    {H : Geo finiteKit} [Split H] (t : ℝ) (x y : State H A) :
    dist (r.output t x) (r.output t y) ≤ dist x y
  preserves {hor : D.Zone} (h : D.Stable hor)
    {ι : Type} [Fintype ι] {M A : Lab finiteKit} (r : Recipe ι M A)
    {x : State D.gen A} (hx : hor _ x) : hor _ (r.output 1 x)
  budget {η : ℝ} (he : 0 < η) : ∃ K ≥ (0 : ℝ),
    ∀ {ι : Type} [Fintype ι] {M A : Lab finiteKit} (r : Recipe ι M A)
    {x : State D.gen A} {b : ℝ}, D.W.height x ≤ b →
      D.W.height (r.output 1 x) ≤ b ∧ Almost (K * b) (D.Sparks r x η)
  atSite {η : ℝ} (he : 0 < η)
    {ι : Type} [Fintype ι] {M A : Lab finiteKit} (r : Recipe ι M A)
    (x : State D.gen A) (j : Post E) : ∀ᶠ t in Filter.atTop, D.Sparks r x η j t

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
