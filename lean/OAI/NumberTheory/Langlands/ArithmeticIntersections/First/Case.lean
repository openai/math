module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script
public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.PlaceTower

/-!
# Ordinary box parameters

We use index x = −log(r), interval (x,y] (endpoints negligible).
The permeability coefficient is `Bin.ω`. In particular it uses **positive**
exponential. Color `g` uses branch embedding ι ∘ g⁻¹.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame

structure Bin (F : GField) where
  x : ℝ
  y : ℝ
  g : F.G
  h : ℝ
  xy : x < y
  narrow : y - x ≤ 0.54
  h_pos : 0 < h

namespace Bin
variable {F : GField} (b : Bin F)

def profile : Profile F.G := .colored b.x b.y {b.g} b.h
def ℓ : ℝ := b.y - b.x
def ν : ℝ := Real.exp b.y - Real.exp b.x
def μ : ℝ := b.h * b.ℓ
def ω : ℝ := b.h * b.ν
def q (n : ℕ) : ℕ := ⌈n.factorial * b.h⌉₊

theorem step : b.profile.Step := Profile.step_bar _ _ (.of_discrete) _

def active (p : Nat.Primes) : ℝ := b.h * Real.log (p : ℕ)
def precision (p : Nat.Primes) (H : ℝ) : ℝ := b.active p + H * Real.exp (-b.x)

/-- Weak cost factor per moment. -/
def fee (C w : ℝ) : ℝ := w + C * b.h / b.ℓ^2

end Bin

structure Case (o : OrdFrame) where
  F : GField
  b : Bin F
  m : Axes o
  W : Width o

namespace Case
variable {o : OrdFrame} (c : Case o)

/-- Wide requests for a measured segment. -/
def Wide (E : Set Nat.Primes) : Prop :=
  ∀ p ∈ E, c.b.active p < c.W.w ∧ ∀ n, p.val ^ c.b.q n ∣ (c.W.L n : ℕ)

/-- All widths initially desired (excluding the very narrow). -/
def Narrow : Prop := c.b.h * Real.log 2 < c.W.w

def cost (C : GField → ℝ) : ℝ :=
  c.m.ρ * c.b.ω * c.b.fee (C c.F) c.W.w

abbrev tape : ALab o.kit := vecLab c.F c.m c.W

end Case

open Meters

def boxShots {o : OrdFrame} (C : GField → ℝ) (P : Case o → Prop) :
    Shots o.kit where
  Name := { c // P c }
  lab i := i.1.tape.lab
  mass i := i.1.m.ρ * i.1.b.μ
  budget i := {i.1.cost C}
  nonempty _ := Set.singleton_nonempty _

def through (T : PlaceTower) {F : GField} {n : ℕ} (h : F ≤ T.K n)
    {p : Nat.Primes} (v : AbovePrime (T.K n) p) : F →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp
    ((T.emb p n v).toRingHom.comp (GField.incl h))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
