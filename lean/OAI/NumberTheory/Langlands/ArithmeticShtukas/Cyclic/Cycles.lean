module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.WordRepresentation

/-!
# Interface: cycles with rotation, intertwiners and Hecke loops

Inputs for the cyc:main construction. `Cycles` packages the action by
correspondences on cycle spaces for words, with rotation. `Cycles.LoopEigen`
is a hypothesis on a vacuum vector and a Satake parameter, to be proved
geometrically (the cyc:hecke calculation and Satake normalization).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

universe u

/-- Cycle spaces with rotation. In the geometry, rotation is normalized
as in cyc:rotation. -/
structure Rotating (n : ℕ) (E : Type) (θ : Equiv.Perm E) where
  space : Word n E → Type u
  [spaceGroup : ∀ A, AddCommGroup (space A)]
  [spaceModule : ∀ A, Module ℂ (space A)]
  rotate (A B) : space (A ++ B) →ₗ[ℂ] space (relabel θ B ++ A)

attribute [instance] Rotating.spaceGroup Rotating.spaceModule

variable {n : ℕ} {E : Type} {θ : Equiv.Perm E}

namespace Rotating

variable (S : Rotating.{u} n E θ)

/-- Transport along a word equality. -/
def transfer {A B : Word n E} (h : A = B) : S.space A →ₗ[ℂ] S.space B :=
  h ▸ LinearMap.id

/-- Moving a suffix in pieces. -/
structure Law : Prop where
  rotate_nil (A) (x : S.space (A ++ [])) :
    S.rotate A [] x = S.transfer (List.append_nil A) x
  rotate_append (A B C) (x : S.space ((A ++ B) ++ C)) :
    S.rotate (relabel θ C ++ A) B (S.transfer (List.append_assoc _ _ _).symm
      (S.rotate (A ++ B) C x)) =
      S.transfer (by simp [relabel]) (S.rotate A (B ++ C)
        (S.transfer (List.append_assoc _ _ _) x))

end Rotating

/-- Action of all intertwiners on cycles (linearly extended to all matrices;
behavior off the intertwiners is immaterial). See cyc:tensor, cyc:naturality. -/
structure Cycles (n : ℕ) (E : Type) (θ : Equiv.Perm E) extends Rotating.{u} n E θ where
  law : toRotating.Law
  act : ∀ {A B}, Mat A B ℂ →ₗ[ℂ] space A →ₗ[ℂ] space B
  act_one (A) : act (1 : Mat A A ℂ) = LinearMap.id
  act_mul {A B C} {f : Mat B C ℂ} {g : Mat A B ℂ} :
    Intertwines f → Intertwines g → act (f * g) = (act f).comp (act g)
  rotate_tensor {A A' B B'} {f : Mat A A' ℂ} {g : Mat B B' ℂ} :
    Intertwines f → Intertwines g →
      ∀ x, rotate A' B' (act (tensor f g) x) =
        act (tensor (rename θ g) f) (rotate A B x)

/-- Exterior trace of a Frobenius orbit product (`h_{v,r}` in cyc:loops). -/
def exteriorTrace {R : Type} [CommRing R] (θ : Equiv.Perm E) (σ : E) (r : ℕ)
    (x : D n E R) : R :=
  (compound r (around θ x σ).val).trace

namespace Cycles

variable (S : Cycles.{u} n E θ)

/-- Hecke eigencondition. For each exterior trace exhibit an expression
as a contraction `f` of a single arrow tensor. On vacuum cycles the operator
for this loop acts on `Φ` by evaluation at the parameter `s`. -/
def LoopEigen (Φ : S.space []) (s : D n E ℂ) : Prop :=
  ∀ (σ : E) (r : ℕ), 0 < r → r ≤ n →
    ∃ (W : Word n E) (f : Mat (relabel θ W ++ dual W) [] ℂ),
      Intertwines f ∧
      (∀ x : D n E ℂ, f * coeff θ W x = exteriorTrace θ σ r x • 1) ∧
      S.act f (S.rotate (dual W) W (S.act (cup W) Φ)) =
        exteriorTrace θ σ r s • Φ

end Cycles

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
