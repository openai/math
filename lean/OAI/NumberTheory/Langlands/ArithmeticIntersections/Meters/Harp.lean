module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.BsRows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

/-!
# The string of stations chosen at a raw sample.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}

structure Harp (B : Base) (p : Nat.Primes) (N : Type)
    [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] where
  X : ℕ → PF.Roster B N
  S : ∀ s, PF.Station (X s)
  tuned (s) : ((X s).f.m : ℝ) = scale s
  i (s) : (X s).world p
  ap : Apt N

namespace Harp

variable (h : Harp B p N)

def sample (s : ℕ) : (B.prime p).Eval :=
  ((h.X s).world p).eval (h.i s)

@[instance_reducible] def path (s) : (h.X s).T.Path p :=
  (h.X s).path p (h.sample s)

@[instance_reducible] def r : Epoch p N :=
  ⟨fun s => ((h.S s).fixed p (h.i s)).toLocalScene, h.ap⟩

@[instance_reducible] def ear [Nontrivial N] : Ear p where
  N := N
  r := h.r
  e s := (h.path s).emb

/-- Literal restriction to bounded-slope bundles. -/
@[instance_reducible] def atBs {R : Arith} [R.BsClosed] [SlopeTensor R]
    (v : R.Place) [v.Central] : TFun R.Bs v.L where
  toAF := R.bs.inclT.toAF.seq v.atL
  mul X Y := v.atLT.mul X.1 Y.1
  mul_nat {X X' Y Y'} f g := v.atLT.mul_nat (X := X.1) (X' := X'.1) (Y := Y.1) (Y' := Y'.1) f g
  assoc X Y Z := v.atLT.assoc X.1 Y.1 Z.1
  braid X Y := v.atLT.braid X.1 Y.1
  unit := v.atLT.unit
  lunit X := v.atLT.lunit X.1
  runit X := v.atLT.runit X.1

@[instance_reducible] def stand [Full B.R] {D : Type} (L : LabelCat B.R.Bs (Shelf D)) :
    Stand L h.r where
  F _ := atBs (B.prime p)

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
