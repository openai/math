module

public import OAI.NumberTheory.Langlands.Fock.Belt
public import OAI.NumberTheory.Langlands.Backstage
public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi

/-!
# Pairability

Seam for width obstruction. Output of Fock formalism: embedding of a
bilinear operation in a genuine tensor category and module (not necessarily
a faithful embedding). The rank may be unfaithful, but degrees and slope bounds
in the module are available even after passive battery. Rank can subsequently
be made faithful in a realization if necessary.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open CategoryTheory.Langlands

open scoped Ac

variable (E T : Ac.{0}) [Abel E] [Abel T] (σ : Type)

/-- Pairability input. -/
structure Duo where
  op : BiAF E T T
  rankE : Length E ℝ
  rankT : Length T ℝ
  belt : Belt T
  mark : T → σ
  /-- Which readings are good with which cost bound. -/
  Good : (σ → ℝ) → ℝ → Prop

variable {E T σ} (D : Duo E T σ)

variable (C M : Ac.{0}) [Abel C] [Abel M] [Tensor C]

structure Auditorium where
  w : Backstage C M
  good : w.Good
  /-- Passive rank. -/
  r : Length C ℝ
  /-- Active rank (agrees via realization). -/
  m : Length M ℝ
  r_unit : r (tUnit C) = 1
  r_mul : ∀ X Y : C, r (X ⊗ₒ Y) = r X * r Y
  r_see : ∀ X, r (w.see X) = m X
  b : Belt M
  valid : b.Valid m
  scales : ∀ X, b.Scales b (w.act.left X) (r X)

variable {C M} (A : Auditorium C M)

structure Duet where
  left : AF E C
  right : AF T M
  pair : AF T M
  iso : BiAI (A.w.act.pre left right) (D.op.post pair)
  left_exact : left.Exact
  right_exact : right.Exact
  pair_exact : pair.Exact
  left_rank : ∀ X, A.r (left X) = D.rankE X
  right_rank : ∀ X, A.m (right X) = D.rankT X
  pair_rank : ∀ X, A.m (pair X) = D.rankT X
  right_scales : D.belt.Scales A.b right 1
  pair_scales : D.belt.Scales A.b pair 1
  read : (σ → ℝ) →ₗ[ℝ] (M → ℝ)
  read_right {f k} : D.Good f k → ∀ X, read f (right X) = f (D.mark X)
  read_pair {f k} : D.Good f k → ∀ X, read f (pair X) = f (D.mark X)
  read_adds {f k} : D.Good f k → Adds (read f)
  read_bound {f k} : D.Good f k → ∀ X, |read f X| ≤ k * A.b.mass X
  read_act {f k} : D.Good f k → ∀ X Y, read f (A.w.act X Y) = A.r X * read f Y

/-- The Duo input pair embeds (with good numerical properties) in an auditorium. -/
def Duo.Pairable : Prop :=
  ∃ (C M : Ac.{0}) (_ : Abel C) (_ : Abel M)
    (_ : Tensor C) (_ : TensorExact C) (_ : QLinear C) (_ : QLinear M)
    (A : Auditorium C M), Nonempty (Duet D A)

end OAI.NumberTheory.Langlands.Fock
