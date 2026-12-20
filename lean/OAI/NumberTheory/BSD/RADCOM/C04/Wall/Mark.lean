module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs

/-!
# Marker action on a wall system

A `MarkMap` encodes the action of sections from a division tower
on width-graded objects. It is intended to be used together with
a `WallRep`. The two actions on a given system are *not* intended
to have the same origin, but to commute.

Specify the domain of marker properties by the valid inputs
(of the wall domain) and valid marker grades (a second predicate).
E.g., over rational real widths on a finite set of axes,
marker grades may be rational real widths supported only on
a subset of those axes.

The marker properties are stated separately from wall properties.
E.g., `MarkLaws` does not require `Laws`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

/-- `m H A s`: the action of section `s` of grade `H`, on objects at width `A`. -/
abbrev MarkMap (T : Tower) (C : Sheet) :=
  HMat ℕ → HMat ℕ → T.A → C.Arr

variable {T : Tower} {C : Sheet} {J : Type}

namespace WallDom

/-- A standard closure hypothesis for marker grades. -/
structure MarkClosed (D : WallDom) (P : HMat ℕ → Prop) : Prop where
  zero : P 0
  add {H H'} : P H → P H' → P (H + H')
  valid {A H} : D.Valid A → P H → D.Valid (A + H)

/-- Marker steps have backing walls. -/
def MarkSteps (D : WallDom) (P : HMat ℕ → Prop) : Prop :=
  ∀ ⦃H⦄, P H → H.Step → H ≠ 0 →
    ∃ v t, D.Ray v ∧ D.Scalar t ∧ 0 < t ∧ H = t • v.sq

end WallDom

namespace WallRep

variable (W : WallRep C J)

/-- Laws of additive section action commuting with walls. -/
structure MarkLaws (D : WallDom) (P : HMat ℕ → Prop) (m : MarkMap T C) : Prop where
  on {A H s} : D.Valid A → P H → s ∈ T.H H →
    m H A s :ₒ W.X A ⟶ W.X (A + H)
  one {A} : D.Valid A → m 0 A 1 = (W.X A).id
  add {A H s t} : D.Valid A → P H → s ∈ T.H H → t ∈ T.H H →
    m H A (s + t) = m H A s + m H A t
  mul {A H K s t} : D.Valid A → P H → P K → s ∈ T.H H → t ∈ T.H K →
    m (H + K) A (t * s) = m K (A + H) t ⊚ m H A s
  comm {A H s} {p : Wall J} : D.Valid A → P H → s ∈ T.H H → D.Step p →
    m H (A + p.wt) s ⊚ W.d p A = W.d p (A + H) ⊚ m H A s

/-- Linearity (named for its usual consequence); compatibility with scalar action. -/
def MarkLinear [C.Linear KB] (D : WallDom) (m : MarkMap T C) : Prop :=
  ∀ ⦃A⦄, D.Valid A → ∀ a : KB, m 0 A (algebraMap KB T.A a) = (W.X A).sca a

/-- Spanning with a basepoint-free pair at a step
if two-steps-back object is nonzero. -/
def MarkCover (D : WallDom) (P : HMat ℕ → Prop) (m : MarkMap T C) : Prop :=
  ∀ ⦃A H s t⦄, D.Valid A → P H → H.Step → T.Pencil H s t →
    (W.X A).full ≠ ⊥ →
    (m H (A + H) t).im ⊔ (m H (A + H) s).im = (W.X (A + H + H)).full

end WallRep

namespace MarkMap

variable (m : MarkMap T C)

/-- Left-exact pencil Koszul complex. -/
def Lex (D : WallDom) (P : HMat ℕ → Prop) : Prop :=
  ∀ ⦃A H s t⦄, D.Valid A → P H → H.Step → T.Pencil H s t →
    IsPullback (m H A s) (m H A t) (m H (A + H) t) (m H (A + H) s)

/-- Intertwining marker action. Intended to be used with `WallRep.Hom`. -/
def Intertwine (D : WallDom) (P : HMat ℕ → Prop)
    (m' : MarkMap T C) (f : HMat ℕ → C.Arr) : Prop :=
  ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H →
    f (A + H) ⊚ m H A s = m' H A s ⊚ f A

/-- Agreeing on domain. -/
def Agree (D : WallDom) (P : HMat ℕ → Prop) (m' : MarkMap T C) : Prop :=
  ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H → m H A s = m' H A s

/-- Translate input, as in `WallRep.shift`. -/
def shift (B : HMat ℕ) : MarkMap T C :=
  fun H A => m H (B + A)

end MarkMap

end OAI.NumberTheory.BSD.RADCOM
