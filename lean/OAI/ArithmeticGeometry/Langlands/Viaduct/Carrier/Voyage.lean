module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Locker
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Leak
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Cheap
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Fleet

/-!
# Voyage interface for packing
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


structure Trip where
  u : UFrame ℕ
  [ci : u.CI]
  w : ℕ → Window
  m : ℝ
  pos : 0 < m
  mass : Tendsto (fun i => (w i).mass) u.f (𝓝 m)
  same : ∃ d, ∀ i, (w i).d = d
  fresh (s : Finset Nat.Primes) : ∀ᶠ i in u.f, Disjoint s (w i).s

attribute [instance] Trip.ci

structure Cargo (tr : Trip) (V : R.Bundle) where
  neutral : V.Neutral
  y : ℕ → V.Cut
  cheap : Cheap tr.u.f y
  c : V.Cut
  clear : V.Clear c
  size : Tendsto (fun i => rk (y i)) tr.u.f (𝓝 (slack c))
  room : Tendsto (fun i => slack (c ⊔ y i)) tr.u.f (𝓝 0)

variable [Coherent R]

structure Voyage (S : Scalar R) (P : PrimePlaces R) (tr : Trip) extends Slot S where
  n : ℕ
  r : ℕ → T.Cut
  cheap : Cheap tr.u.f r
  leakage : Tendsto (fun i => leak P (tr.w i) (r i) s) tr.u.f (𝓝 0)
  space (f : Fleet tr.u n) : f.Spaced →
    ∀ᶠ j in f.base.f, Bays s (fun k => r (f.pull k j))

variable {S : Scalar R} {P : PrimePlaces R} {tr : Trip}

def Voyage.span (v : Voyage S P tr) : ℝ := v.n * tr.m

def Sailing (S : Scalar R) (P : PrimePlaces R) (tr : Trip) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, ∃ v : Voyage S P tr,
    D < v.span ∧ fee v.s ≤ slack v.s * (v.span * (1 + ε))

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
