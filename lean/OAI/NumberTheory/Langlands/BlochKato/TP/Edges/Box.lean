module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.MTest

/-!
# Box data and input axioms

A fixed-display, fixed-band box with all three width variables, and its two-active-slot seam.
Generic contexts/bands moving belong to other TP blocks.

Coordinate order: 0,1 active and 2 passive. `rate` includes all spectator volumes and frequency
band volume factors.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

abbrev I := Fin 3

variable (E : Point) (R Γ : Type)
  [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ]

structure Box where
  wall : Wall R
  height : I → ℝ
  width : Γ →ₗ[ℝ] ℝ
  H : Γ
  rate : ℝ
  W : (I → Γ) → Submodule E.R R

structure Slot where
  Z : (I → Γ) → Submodule E.R R
  thresholdX : ℝ
  thresholdY : ℝ
  /-- Coefficients defining the affine slot length. -/
  vx : ℝ
  vy : ℝ
  base : ℝ
  /-- Active part of the target cost slopes, difference for `true`. -/
  q : Bool → ℝ

variable {E R Γ}

namespace Box

variable (b : Box E R Γ) (S : Slot E R Γ)

def x (C : I → Γ) := b.width (C 0)
def y (C : I → Γ) := b.width (C 1)
def z (C : I → Γ) := b.width (C 2)

def mark (i : I) := ![b.wall.x,b.wall.y,b.wall.z] i

def cost (i : I) (q : ℝ) : I → Γ := Pi.single i ((q * b.height i) • b.H)

def volume (C : I → Γ) : ℝ :=
  b.rate * max (b.x C) 0 * max (b.y C) 0 * max (b.z C) 0

def Wide (C : I → Γ) : Prop :=
  S.thresholdX < b.x C ∧ S.thresholdY < b.y C ∧ 0 < b.z C

def fee (C : I → Γ) := b.x C * S.vx + b.y C * S.vy + S.base

def slotVolume (C : I → Γ) : ℝ := b.rate * b.fee S C * b.z C

def Admits (C : I → Γ) (l : ℝ) : Prop :=
  b.Wide S C ∧
  l * (b.height 0 / (b.x C - S.thresholdX) +
       b.height 1 / (b.y C - S.thresholdY) +
       b.height 2 / b.z C) < 1

def wallVolume (C : I → Γ) (l : ℝ) : ℝ :=
  b.volume C *
    max (1 - l * (b.height 0 / b.x C + b.height 1 / b.y C + b.height 2 / b.z C)) 0

def loss (C : I → Γ) (l : ℝ) : ℝ :=
  b.rate * l * (b.fee S C * b.height 2 + S.q false * b.z C)

variable [Division] [TorsionData]

structure Supports (B : (I → Γ) → Submodule E.R R) : Prop where
  compact : ∀ C, E.Compact (B C : Set R)
  unary : ∀ i (d : ℚ) f, f ∈ unary d →
    ∀ C u, u ∈ B C → (b.mark i).eval d f * u ∈ B (C + b.cost i d)
  pair : ∀ i, ∃ e : Bool → I → Γ, e false ⊓ e true = 0 ∧
    ∀ j, ∃ s t : R,
      s * (b.mark i).eval 2 (col false) + t * (b.mark i).eval 2 (col true) = 1 ∧
      ∀ C u, u ∈ B C →
        s * u ∈ B (C - b.cost i 2 + e j) ∧ t * u ∈ B (C - b.cost i 2 + e j)

/-- Package PP range length positivity & upper bound as existence of a nonnegative
real value agreeing with cost. -/
def Has (v : ℝ) (x : ENNReal) : Prop := 0 ≤ v ∧ x = ENNReal.ofReal v

structure Valid : Prop where
  stone : E.Stone R
  commutes : SMulCommClass K0 E.R R
  height_nn (i) : 0 ≤ b.height i
  height_z : 0 < b.height 2
  width_mono : Monotone b.width
  H_nn : 0 ≤ b.H
  H_width : b.width b.H = 1
  disjoint (r : ℝ) (h : 0 ≤ r) :
    ∃ e e' : Γ, e ⊓ e' = 0 ∧ b.width e = r ∧ b.width e' = r
  rate_nn : 0 ≤ b.rate
  regular : ∀ i, (b.mark i).Regular
  equiv : ∀ i d f, f ∈ unary d → E.Equivar (fun u => (b.mark i).eval d f * u)
  supports : b.Supports b.W
  meet : ∀ C D, b.W (C ⊓ D) = b.W C ⊓ b.W D
  volume : ∀ C, E.h (b.W C : Set R) {0} = ENNReal.ofReal (b.volume C)

def mixed (neg : Bool) (u : R × R) : R × R :=
  let m := mmActor b.wall.x b.wall.y neg
  (m false false * u.1 + m false true * u.2,
   m true false * u.1 + m true true * u.2)

def mixedLength (neg : Bool) (C : I → Γ) : ENNReal :=
  let C' := C + b.cost 0 4 + b.cost 1 4
  E.h (b.mixed neg '' ((b.W C : Set R) ×ˢ (b.W C : Set R)))
    ((S.Z C' : Set R) ×ˢ (S.Z C' : Set R))

structure SlotValid : Prop where
  supports : b.Supports S.Z
  pull : ∀ C D, C ≤ D → S.Z C = b.W C ⊓ S.Z D
  thresholdX_nn : 0 ≤ S.thresholdX
  thresholdY_nn : 0 ≤ S.thresholdY
  volume : ∀ C, b.Wide S C →
    Has (b.slotVolume S C) (E.h (b.W C : Set R) (S.Z C : Set R))
  both : S.q false + S.q true = 2 * (S.vx * b.height 0 + S.vy * b.height 1)
  upper : ∀ neg C, b.Wide S C → ∀ t : ℝ,
    ∃ D, C ≤ D ∧ D 2 = C 2 ∧ t < b.x D ∧ t < b.y D ∧
    ∃ r, Has r (b.mixedLength S neg D) ∧
      r ≤ b.slotVolume S D + b.rate * 2 * S.q neg * b.z D
