module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Crate
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Tension

/-!
# Scalar predicate, manifest and locker
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


structure Scalar (R : Arith) [R.Coherent] where
  Has : {V : R.Bundle} → V.Cut → Prop
  clear {V : R.Bundle} {x : V.Cut} : V.Neutral → V.Clear x → Has x
  inf {V : R.Bundle} {x y : V.Cut} : Has x → Has y → Has (x ⊓ y)
  sup {V : R.Bundle} {x y : V.Cut} : Has x → Has y → Has (x ⊔ y)
  cyl {T V : R.Bundle} {s : T.Cut} : V.Neutral → Has s → Has (north V s)
  opt {V : R.Bundle} {x y : V.Cut} : Paid x → x ≤ y → Has x → Has y →
    ∀ r, Has (demand x y r)

/-- Finite cut test and nonpositive intercept `-t`. -/
structure Manifest (V : R.Bundle) where
  ι : Type
  [finite : Fintype ι]
  x : ι → V.Cut
  win : V.Cut
  t : ℝ
  tn : 0 ≤ t

attribute [instance] Manifest.finite

def Manifest.lift (F : Manifest V) (T : R.Bundle) : Manifest (V.tensor T) :=
  { F with x := fun i => east T (F.x i), win := east T F.win }

def Manifest.profit (F : Manifest V) (z : V.Cut) :=
  ∑ i, rk (F.x i ⊓ z) - F.t * rk z

variable [R.Coherent] (S : Scalar R)

/-- Fixed profit maximizer after amplification. -/
def Manifest.Permit (F : Manifest V) : Prop :=
  ∀ {T : R.Bundle}, T.Neutral →
    S.Has (F.lift T).win ∧ ∀ z, S.Has z →
      (F.lift T).profit z ≤ (F.lift T).profit (F.lift T).win

structure Slot where
  T : R.Bundle
  neutral : T.Neutral
  s : T.Cut
  paid : Paid s
  pos : 0 < slack s
  has : S.Has s
  comp : ∃ s', S.Has s' ∧ s ⊔ s' = ⊤ ∧ s ⊓ s' = ⊥

/-- Locker, with transverse clear `c`; intended to be made from
window packing. -/
structure Locker (c : V.Cut) extends Slot S where
  main : V.Neutral
  transverse : V.Clear c
  L : ℝ
  Lpos : 0 < L
  roof (x : (V.tensor T).Cut) : Paid x → north V s ≤ x →
    L * slack x ≤ fee x
  box : (V.tensor T).Cut
  clear : (V.tensor T).Clear box
  space : box ⊔ tile c s = ⊤

/-- Crossed profile `p` against a pin of rank `slack c` can be packed. -/
structure Seal (c : V.Cut) (p : V.Cut → ℝ) : Prop where
  bot : p ⊥ = 0
  close (x y) : p x ≤ p y + dist x y
  pack {ι : Type} [Finite ι] (x : ι → V.Cut) : (∀ i, Paid (x i)) →
    ∀ ε : ℝ, 0 < ε → ∃ d : Locker S c, ∀ i,
      fee (d.box ⊓ crate (x i) d.s) ≤
        (d.L * slack d.s) * (slack c - p (x i) + ε)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
