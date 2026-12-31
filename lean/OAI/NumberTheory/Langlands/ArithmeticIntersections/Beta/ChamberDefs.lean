module

public import OAI.NumberTheory.Langlands.AG.Power
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.NumberTheory.Langlands.BLine.Box.TrunkDef

/-!
# Beta chamber

Geometry API for the chambers of `mixed:blade-theorem`, `mixed:boundary`, and their applications.

Depths `d` and contacts here in **p** units. The function `w` includes
log p (manuscript convention) and is used in the height formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open BLine Filter Topology

variable (p : ℕ) [Fact p.Prime]

abbrev C := Tilt p (Cp p)

/-- The beta of index `j`. -/
def beta (j : ℤ) : C p :=
  Tilt.scale p ((p : ℚ)^j)

/-- Equation in the beta disk. -/
def tag (z : unitBall (C p)) : AinfC p :=
  p - WittVector.teichmuller p z

/-- Contact with index k through depth d. -/
def Hit (k : ℤ) (d : ℚ) (z : C p) : Prop :=
  ∃ h : z ∈ unitBall (C p),
    ‖Ainf.thetaIterate p (Cp p) (-k) (tag p ⟨z,h⟩)‖ ≤ pRad p (d / (p : ℝ)^k)

/-- Depth, including log p. -/
def w (j : ℤ) : ℝ :=
  Real.log p * (p : ℝ)^j

/-- Frobenius shift in this disk. -/
abbrev F (k : ℤ) := AG.pfrobPow (C p) p k

lemma sharp_beta_zero : (beta p 0).sharp = (p : Cp p) := by simp [beta]

/-- Arbitrary compatible root system. -/
def Stone := {x : C p // x.sharp = (p : Cp p)}

def Stone.standard : Stone p := ⟨_, sharp_beta_zero _⟩

def Stone.fleck {p : ℕ} [Fact p.Prime] (s : Stone p) (k : ℤ) : C p := F p k s.1

/-- Parameters; positive `b` will be chosen by motion/taper fits. Outer depth
is in p units. We allow any strictly upward jumps. -/
structure Params where
  j : ℤ
  K : Finset ℤ
  d : ℚ
  b : ℝ
  ne : K.Nonempty
  jump (k) (hk : k ∈ K) : j < k
  d_pos : 0 < d
  d_lt : d < (p : ℚ)^j
  b_pos : 0 < b
  preload : (h : Fact p.Prime) → @Stone p h := fun h ↦ @Stone.standard p h

variable {p} (a : Params p)

namespace Params

abbrev m : ℕ := a.K.card

def stone : Stone p := a.preload inferInstance

def center : C p := a.stone.fleck a.j

def level (k : ℤ) : ℝ := a.b * a.m * w p k

def peak : ℝ := 30 * a.K.sup' a.ne a.level

def centerHeight : ℝ := a.b * a.m * (w p a.j - Real.log p * a.d)

def depth (k : ℤ) : ℚ := a.m * (p : ℚ)^k

end Params

/-- Data at the boundary of a chamber. Even simpler than the picture: all we
record are assignment to central index (outer only) or jump index, frozen height
constraints, and, for each inner vertex, a small ball containing a neighborhood of the
vertex with the required contact. -/
structure Chamber where
  box : Box (C p)
  H : C p → ℝ
  k : BLine (C p) → ℤ
  sample : BLine (C p) → C p
  r : BLine (C p) → ℝ
  outer_c : box.outer.c = 0
  outer_r : box.outer.r = pRad p a.d
  sep : box.Sep
  center_mem : pt a.center ∈ box.trunk
  harm : HarmOn box.set H
  pos : ∀ x ∈ box.trunk, 0 < extend H x
  center_H : H a.center = a.centerHeight
  outer_H : extend H box.outer.g = 0
  k_outer : k box.outer.g = a.j
  k_mem : ∀ v ∈ box.bd, v ≠ box.outer.g → k v ∈ a.K
  surj : ∀ i ∈ a.K, ∃ v ∈ box.bd, k v = i
  levels : ∀ v ∈ box.bd, v ≠ box.outer.g →
    extend H v ∈ Set.Icc (a.level (k v)) (30 * a.level (k v))
  small : ∀ v ∈ box.bd, v ≠ box.outer.g → v (sample v) < r v
  sample_outer : sample box.outer.g = a.center
  sample_disk : ∀ d ∈ box.holes, sample d.g = d.c
  norm_inner : ∀ v ∈ box.bd, v ≠ box.outer.g →
    ∀ z, dist z (sample v) < r v → ‖z‖ < pRad p a.d
  hit : ∀ v ∈ box.bd, v ≠ box.outer.g →
    ∀ z, dist z (sample v) < r v → Hit p (k v) (a.depth (k v)) z

/-- Chamber existence. Inner balls may be required arbitrarily small, as needed e.g.
for common constancy of physical endpoints. -/
def Chambers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : Params p) (ε : ℝ), 0 < ε →
  ∃ D : Chamber a, ∀ v, D.r v < ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
