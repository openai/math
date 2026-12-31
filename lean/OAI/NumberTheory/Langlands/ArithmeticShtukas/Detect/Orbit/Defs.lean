module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Defs
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Disagreement, colors and extraction

A `Screen` of queries (e.g. objects) with mass and a reading linear in a
weight; countably many permutable colors acting on queries up to
observation. The span in question consists of *readings*, including
their weight dependence. Given translation isometric on this span,
and a weight reservoir as in Extract exhibiting disagreement upon
moving color zero, we'll get cubes in the span. We average over
*sufficiently large finite* groups rather than requiring e.g. all pins
canonical/coherently permuted.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit

open Equiv

abbrev Reading (E O : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →ₗ[ℝ] (O → ℝ)

structure Screen (E O : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  m : O → ℝ
  perm : Perm ℕ → O → O
  base : Reading E O
  nonneg (X) : 0 ≤ m X
  m_perm (σ X) : m (perm σ X) = m X
  one (w X) : base w (perm 1 X) = base w X
  mul (w σ τ X) : base w (perm σ (perm τ X)) = base w (perm (σ*τ) X)
  bound : ∃ C : ℝ, 0 < C ∧ ∀ w X, |base w X| ≤ C * ‖w‖ * m X

namespace Screen

variable {E O G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (S : Screen E O)


def pin (σ : Perm ℕ) : Reading E O where
  toFun w X := S.base w (S.perm σ X)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

def span : Submodule ℝ (Reading E O) :=
  Submodule.span ℝ (Set.range S.pin)

/-- Norm gauge. Uses only when a finite bound exists. -/
def size (f : O → ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ X, |f X| ≤ c * S.m X}

def Isometric (T : G → E → E) : Prop :=
  ∀ r ∈ S.span, ∀ g w, S.size (r (T g w)) = S.size (r w)

def Split (W : Set E) : Prop :=
  ∃ (d D : ℝ) (X : O), 0 < d ∧ 0 < S.m X ∧ ∀ w ∈ W,
    ‖w‖ ≤ D ∧
    ∀ σ τ : Perm ℕ, σ 0 = 0 → τ 0 ≠ 0 →
      d ≤ S.pin σ w X - S.pin τ w X

structure Cube (T : G → E → E) (l : G → ℝ) (W : Set E) (D n : ℕ) where
  root : Reading E O
  w : E
  mem : root ∈ S.span
  weight : w ∈ W
  size_eq : S.size (root w) = 1
  modulus (g) : S.size (root (T g w - w)) ≤ (n:ℝ)^4 * l g
  J : Type
  [finite : Fintype J]
  axis : J → Reading E O
  mem_axis (j) : axis j ∈ S.span
  tiny (j) :
    (2:ℝ)^(D*n) * (1 + Real.log (Fintype.card J + 1 : ℝ)) * S.size (axis j w) ≤ 1
  permute (b : J → Bool) : ∃ σ, ∀ v X,
    ∑ j, Extract.sign (b j) * axis j v X = root v (S.perm σ X)

attribute [instance] Cube.finite

end Screen

def GetCube : Prop :=
  ∀ {E O G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Screen E O) {T : G → E → E} {l : G → ℝ} {W : Set E},
    S.Isometric T → S.Split W →
    Nonempty (Extract.Reservoir T l W) →
    ∀ D n₀ : ℕ, ∃ n ≥ n₀, Nonempty (S.Cube T l W D n)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit
