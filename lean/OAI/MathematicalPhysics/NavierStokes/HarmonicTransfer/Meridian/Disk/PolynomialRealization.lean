module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Statement
public import OAI.Analysis.AsymptoticField.StandardScale.Definition


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set

namespace HarmonicTransfer.Meridian.Disk

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

/-- Normalized disk boundary equation. -/
def q (x : Plane) := rsq x - 1

structure Plate where
  /-- Moving embedding of the normalized disk, extended off it. -/
  place : 𝓡 → Plane → Plane
  unplace : 𝓡 → Plane → Plane
  /-- Error profile in moving coordinates from polynomial approximation. -/
  E : 𝓡 → Plane → 𝓡

variable {b : ℕ}

structure Plate.Good (f : Plate) (D : Plane → Plane) (marks : List Plane)
    (ε δ : 𝓡) : Prop where
  avr_place : AvReg (Function.uncurry f.place)
  avr_unplace : AvReg (Function.uncurry f.unplace)
  avr_E : AvReg (Function.uncurry f.E)
  left_inv : ∀ t, Limited t → ∀ x, Limited x → f.unplace t (f.place t x) = x
  right_inv : ∀ t, Limited t → ∀ x, Limited x → f.place t (f.unplace t x) = x
  area : ∀ t, Limited t → ∀ x, Limited x → jac (f.place t) x = δ ^ 2
  seam : ∀ x ∈ disk, f.place 1 x = f.place 0 (D x)
  base : ∀ x, q x ≤ -ε → f.place 0 x = (1, 1) + δ • x
  outer : ∀ x, Limited x → 4 ≤ rsq x → f.place 0 x = (1, 1) + δ • x
  position : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, cmag (f.place t x - (1, 1)) ≤ 1 / 2
  small : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, ∀ ds : List Plane,
    ds.length ≤ 2 → (∀ d ∈ ds, cmag d ≤ 1) → |cds univ ds (f.E t) x| ≤ ε
  vanish : ∀ t ∈ Icc 0 1, ∀ x ∈ disk, ∀ ds : List Plane,
    ds.length ≤ 2 → (∀ d ∈ ds, cmag d ≤ 1) → ∀ m ∈ marks,
      |cds univ ds (f.E t) x| ≤ ε * cmag (x - m) ^ (5 - ds.length)

/-- The target stream reproduces the desired disk dynamics up to small, vanishing errors,
measured in an exactly resetting moving frame. -/
def Enacts (D : Plane → Plane) (marks : List Plane) (ε δ : 𝓡)
    (M : 𝓡 → PolyB b 𝓡) : Prop :=
  ∃ f : Plate, f.Good D marks ε δ ∧
    ∀ t ∈ Icc 0 1, ∀ x ∈ disk,
      fderiv 𝓡 (Function.uncurry f.place) (t, x) (1, ham (fun y => q y ^ 3 * f.E t y) x) =
        ham (M t).stream (f.place t x)

structure Frame extends Plate where
  /-- Error profile in moving coordinates from averaging. -/
  J : 𝓡 → Plane → 𝓡

def Frame.stream (f : Frame) (N t : 𝓡) (x : Plane) :=
  q x ^ 3 * f.E t x + f.J t x / N ^ 2

structure Frame.Works (f : Frame) (p : Avg.Program b) (D : Plane → Plane) (marks : List Plane)
    (N ε δ : 𝓡) : Prop extends Plate.Good f.toPlate D marks ε δ where
  avr_J : AvReg (Function.uncurry f.J)
  intertwine : ∀ t ∈ Icc 0 1, ∀ x ∈ disk,
    fderiv 𝓡 (Function.uncurry f.place) (t, x) (1, ham (f.stream N t) x) =
      p.drift t (f.place t x)

/-- Positive and of order one on ordinary scales. -/
def Fat (r : 𝓡) := 0 < r ∧ r ≼ₐ 1 ∧ 1 ≼ₐ r

/-- Model map: around and outside the disk boundary a time-one map of an autonomous
stream divisible by the cube of the boundary equation. -/
structure Sample (D : Plane → Plane) (marks : List Plane) : Prop where
  avr : AvReg D
  area : ∀ x, Limited x → jac D x = 1
  collar : ∃ (r : 𝓡) (K : Plane → 𝓡) (C : 𝓡 → Plane → Plane),
    Fat r ∧ AvReg K ∧ AvReg (Function.uncurry C) ∧
    (∀ x, Limited x → C 0 x = x) ∧
    (∀ t, Limited t → ∀ x, Limited x →
      deriv (fun s => C s x) t = ham (fun y => q y ^ 3 * K y) (C t x)) ∧
    (∀ x, Limited x → -r ≤ q x → D x = C 1 x)
  interior : ∀ m ∈ marks, Fat (-q m)
  fixed : ∀ m ∈ marks, D m = m

/-! ## Flexibility to prepare for a top-degree guard

This is the polynomial approximation engine for the long program. In preparation
for setting a guard (Paper II A3), we allow a deforming background stream. In normalized
coordinates, its stream will have the form

`π q(x) + q(x)^3 * (m(x) + w(x) P(t, φ(x)))`.

Here `q` defines the unit circle, `φ` is a fixed area-preserving chart and `m, w` are
fixed profiles (`φ, m, w` initially id, 0, 1 in the deformation), all independent of time.
The π q term generates a background rotation of one turn.
`P` is a weighted polynomial with degree budget fixed **before** choosing the deformation,
hence before choosing the (possibly much higher) guard degree.

Given `φ, m, w`, for all small deformation parameters `u` we will produce a suitable `P`:
any physical target whose stream has that form in chart coordinates enacts the desired
disk dynamics. -/

def shift (δ : 𝓡) (x : Plane) := (1, 1) + δ • x

/-- Backdrop depending on two parameters. -/
structure Backdrop where
  φ : Plane → Plane → Plane
  ψ : Plane → Plane → Plane
  m : Plane → Plane → 𝓡
  w : Plane → Plane → 𝓡

namespace Backdrop

def Profile (L : Backdrop) (u : Plane) {d b : ℕ} (P : 𝓡 → PolyB d 𝓡)
    (δ : 𝓡) (M : 𝓡 → PolyB b 𝓡) : Prop :=
  ∀ t ∈ Icc 0 1, ∀ x, Limited x →
    (M t).stream (shift δ (L.φ u x)) / δ ^ 2 =
      cpi * q x + q x ^ 3 * (L.m u x + L.w u x * (P t).eval (L.φ u x))

structure Good (L : Backdrop) (ε : 𝓡) : Prop where
  avr_φ : AvReg (Function.uncurry L.φ)
  avr_ψ : AvReg (Function.uncurry L.ψ)
  avr_m : AvReg (Function.uncurry L.m)
  avr_w : AvReg (Function.uncurry L.w)
  start : ∀ x, Limited x →
    L.φ 0 x = x ∧ L.ψ 0 x = x ∧ L.m 0 x = 0 ∧ L.w 0 x = 1
  chart : ∀ᶠ u in aNhd 0, ∀ x, Limited x →
    L.φ u (L.ψ u x) = x ∧ L.ψ u (L.φ u x) = x ∧ jac (L.φ u) x = 1 ∧
    (q x ≤ -ε ∨ 4 ≤ rsq x → L.φ u x = x)

end Backdrop

def CanDeform (D : Plane → Plane) (marks : List Plane) (ε : 𝓡) (d : ℕ) : Prop :=
  ∀ L : Backdrop, L.Good ε →
    ∃ C : 𝓡, Fat C ∧ ∀ᶠ u in aNhd 0, ∃ P : 𝓡 → PolyB d 𝓡,
      AvReg P ∧ Regular P ∧ Function.Periodic P 1 ∧ (∀ t, cmag (P t) ≤ C) ∧
      ∀ (δ : 𝓡), Fat δ → δ ≤ 1 / 10 → ∀ {b : ℕ} (M : 𝓡 → PolyB b 𝓡),
        L.Profile u P δ M → Enacts D marks ε δ M

end HarmonicTransfer.Meridian.Disk

end

end OAI.MathematicalPhysics.NavierStokes
