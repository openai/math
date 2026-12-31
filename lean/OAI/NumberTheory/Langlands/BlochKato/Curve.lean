module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Sets

/-!
# Discrete Dirichlet curve: curvature coordinates

Use a finite mesh of positive ray parameters. Each Dirichlet curve starts at 0, is
affine along intervals of the mesh, and is constant from the last vertex on. Its
coordinates are curvatures (incoming slope minus outgoing slope, i.e. coefficients
of the tents). Pair curves against each other for Dirichlet energy via testing
one's curvatures against the other's values.
See manuscript 09, SW X5-X6.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

structure Mesh where
  rays : Finset ℝ
  pos : ∀ r ∈ rays, 0 < r

abbrev Mesh.Index (M : Mesh) := { r : ℝ // r ∈ M.rays }

@[ext]
structure Curve (M : Mesh) where
  curv : M.Index → ℝ

namespace Curve
variable {M : Mesh}

def eval (x : Curve M) (s : ℝ) : ℝ := ∑ j, x.curv j * min j.val s
def pair (x y : Curve M) : ℝ := ∑ j, x.curv j * y.eval j.val

def equiv : Curve M ≃ (M.Index → ℝ) where
  toFun := curv
  invFun := mk

instance : AddCommGroup (Curve M) := equiv.addCommGroup
instance : Module ℝ (Curve M) := equiv.addEquiv.module ℝ

def linearEquiv : Curve M ≃ₗ[ℝ] (M.Index → ℝ) :=
  equiv.addEquiv.linearEquiv ℝ

def tent (j : M.Index) : Curve M :=
  ⟨fun k => if k = j then 1 else 0⟩

end Curve

end OAI.NumberTheory.Langlands.BlochKato
