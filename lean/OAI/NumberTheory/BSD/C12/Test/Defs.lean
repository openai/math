module
public import OAI.NumberTheory.BSD.C12.Test.Core
public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.C06.Poly.Euler

/-!
# Quaternionic probes

Record just the low-order cycle axioms on probes. They yield the full `QT`
structure by properties of Euler polynomials.

`P.H F W` is the quaternionic Hermitian form of a LexMod for volume, based
at width W. Rather than bundling hypotheses of k-linearity and goodness,
we impose them in lemmas (see `API.lean`). To define H without even needing
a choice of k, we use the fact that H is determined by contractions testing
against **single** fresh probes, thus only needs binary external products.

For the analogous degree form see `Degree.lean`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
open EP

/-- The two hypotheses we invariably need when testing: linear and good somewhere. -/
structure LexMod.Regular {E : Geo} {C : Stage} [C.Tensor]
    {s : Scope} (F : LexMod (widthChart E s) C) (k : C.KLin Kalg) : Prop where
  linear : F.IsLinear k.toScalars
  hasGood : F.HasGood

namespace Probes

variable {E : Geo} {C : Stage} [C.Tensor]

variable (P : Probes E C)

@[implicit_reducible]
def two (t u : Test) :=
  (P.one t).box (t.scope ∪ u.scope) (P.one u)

@[implicit_reducible]
def three (t u v : Test) :=
  (P.two t u).box (t.scope ∪ u.scope ∪ v.scope) (P.one v)

structure Good (k : C.KLin Kalg) : Prop where
  linear (t) : (P.one t).IsLinear k.toScalars
  good_diag (t) {a b : ℚ} (h : 0 < a + b) : (P.one t).Good (t.diag a b)
  single (t) : Single t (P.one t).volEuler
  cycle₂ (t u) (h : Disjoint t.scope u.scope) : Cycle₂ t u (P.two t u).volEuler
  cycle₃ (t u v) (h : Disjoint t.scope u.scope)
    (h' : Disjoint (t.scope ∪ u.scope) v.scope) : Cycle₃ t u v (P.three t u v).volEuler

variable (k : C.KLin Kalg)

@[implicit_reducible]
def many (T : Finset Test) : LexMod (widthChart E (axes T)) C :=
  LexMod.boxes k (axes T) (fun t : T => P.one t.1)

def tau : Family := fun T => (P.many k T).volEuler

variable {s : Scope} (F : LexMod (widthChart E s) C)

/-- Volume polynomial family extending F by arbitrary lists of probes. -/
def xp : Family :=
  fun T => (F.box (s ∪ axes T) (P.many k T)).volEuler

/-- Readout with single probes. -/
def read (t : Test) : Poly :=
  (F.box (s ∪ t.scope) (P.one t)).volEuler

def H (W : Width) : QPair :=
  readH s (P.read F) W

variable {P k}

theorem Good.regular (hp : P.Good k) (t) : (P.one t).Regular k :=
  ⟨hp.linear t, (hp.good_diag t (show 0 < (1:ℚ) + 0 by norm_num)).hasGood⟩

theorem Good.rotate (hp : P.Good k) (q) : (P.rotate q).Good k where
  linear t := hp.linear (t.rotate q⁻¹)
  good_diag t := hp.good_diag (t.rotate q⁻¹)
  single t := (hp.single (t.rotate q⁻¹)).of_rotate
  cycle₂ t u d := (hp.cycle₂ (t.rotate q⁻¹) (u.rotate q⁻¹) d).of_rotate
  cycle₃ t u v d d' := (hp.cycle₃ (t.rotate q⁻¹) (u.rotate q⁻¹) (v.rotate q⁻¹) d d').of_rotate

end Probes
end OAI.NumberTheory.BSD
