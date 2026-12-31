module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Pays.Paid
public import OAI.NumberTheory.Langlands.RankPP.Ranked

/-!
# Raw certificates for a corner-completion calculation

Use active word `u`, containing a horizontal query `x` above base
`lo`. Raw densities are reported after multiplication by the active
size `n` (say the width of the active single-wire packet). A cap
(rank-`ρ` passive corner) on another word `v` gives a pad-extension.
Its values/ranks would be reported after multiplication by `n/ρ`.
To reduce divisions we normally write estimates with the factor `ρ`
over on the other side.

This file makes no reference to our method of calculating the values
(the full-wire stabilization on normalized words).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
open scoped ENNReal

namespace Duet
variable {K : WordKit} {u v : Word} {h : K.Height}

abbrev Row (K : WordKit) (w : Word) := (K.sys w).pred Mat.one

abbrev size (x : Row K u) : ℝ := (K.sys u).len x

def miss (x y : Row K u) : ℝ := size x - size (x ⊓ y)

structure Cap (h : K.Height) (v : Word) where
  cell : Row K v
  pos : 0 < size cell
  flat : h v cell = 0
  split : ∃ z, h v z = 0 ∧ Disjoint cell z ∧ cell ⊔ z = ⊤

namespace Cap

variable (C : Cap h v)

abbrev scale : ℝ := size C.cell

def pad (x : Row K u) : Row K (u.pair v) :=
  K.cyl (u.inl v) x ⊓ K.cyl (u.inr v) C.cell

def valid (lo : Row K u) (y : Row K (u.pair v)) : Prop :=
  C.pad lo ≤ y ∧ y ≤ C.pad ⊤

def across (i j : v.Ar (v.pair v)) (y : Row K (u.pair v)) :
    Row K (u.pair (v.pair v)) :=
  K.cyl ((Word.refl u).pair i) y ⊓
    K.cyl (j.seq (u.inr _)) C.cell

/-- Defect of invariance under moving the passive word off itself. -/
def defect (y : Row K (u.pair v)) : ℝ :=
  dist (C.across (v.inl v) (v.inr v) y) (C.across (v.inr v) (v.inl v) y)

/-- Recover `x` itself. Conditional on the predicted price being finite. -/
def Recovery (n : ℝ) (lo x : Row K u) (H : ℝ≥0∞) : Prop :=
  H ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ y c, C.valid lo y ∧ Pays (h _ y) c ∧
    n * c ≤ C.scale * H.toReal + ε ∧ dist (C.pad x) y ≤ ε

/-- Approximate objective, before undoing pad size. -/
def score (d : ℝ) (lo : Row K u) (y : Row K (u.pair v)) (c : ℝ) : ℝ :=
  c + d * (size y - size (C.pad lo))

/-- A Cauchy family, asymptotically invariant under moving the passive
word, asymptotically covering `x`, and attaining price at most `B` after
undoing the pad. (Take one choice for each ε.) -/
def Attains (n : ℝ) (lo x : Row K u) (d B : ℝ) : Prop :=
  ∃ ok : ℝ → Row K (u.pair v) → Prop,
    (∀ ε : ℝ, 0 < ε → ∃ y c, C.valid lo y ∧ Pays (h _ y) c ∧
      n * C.score d lo y c ≤ C.scale * B + ε ∧
      miss (C.pad x) y ≤ ε ∧ C.defect y ≤ ε ∧ ok ε y) ∧
    ∀ ε ε' y y', ok ε y → ok ε' y' → dist y y' ≤ ε + ε'

end Cap

/-- Uniform lower bound even across all choices of caps, thus also
across lists if using one fixed choice of cap per packet. -/
def FloorHeight (h : K.Height) (n : ℝ) (x : Row K u) (H : ℝ≥0∞) : Prop :=
  ∀ b : ℝ, ENNReal.ofReal b < H → ∃ a : ℝ, 0 ≤ a ∧
    ∀ (v : Word) (C : Cap h v) y c, Pays (h _ y) c →
      C.scale * b ≤ n * (c + a * dist (C.pad x) y)

/-- Similarly the bid price is not undercut by any family with covering
gap tending to 0 (relative to pad rank). -/
def FloorBid (h : K.Height) (n : ℝ) (lo x : Row K u) (d B : ℝ) : Prop :=
  ∀ b < B, ∃ a : ℝ, 0 ≤ a ∧
    ∀ (v : Word) (C : Cap h v) y c, Pays (h _ y) c →
      C.scale * b ≤ n * (C.score d lo y c + a * miss (C.pad x) y)

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
