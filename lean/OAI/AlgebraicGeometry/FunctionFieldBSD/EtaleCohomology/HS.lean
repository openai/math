module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Frame
public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-!
# Hochschild–Serre over finite fields

* `HS.Setup π φ` says π : Y → X base change to the algebraic closure
  of a finite field, X qcqs, φ either Frobenius orientation.
* `HS.Data A B` packages restriction and Frobenius arrows between
  étale abelian sheaves; hence on cochains, giving a Selmer-style Frame.
* `HS` (interface) gives quasi-isomorphism mod n between arithmetic cochains
  and the Weil complex in this setting with genuine pullback.
  Gives quasi-isomorphism also integrally for torsion coefficients.

See `HSLES` for the resulting exact sequence.
-/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

universe u
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace HS

variable {X Y : Scheme.{0}}

/-- Frobenius in either direction. -/
def IsFrob (k : Type) {Ω : Type} [Field Ω] (σ : Ω →+* Ω) : Prop :=
  (∀ x, σ x = x ^ Nat.card k) ∨ (∀ x, σ x ^ Nat.card k = x)

inductive Setup (π : Y ⟶ X) (φ : Y ⟶ Y) : Prop
| mk {k Ω : Type} [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    [CompactSpace X] [QuasiSeparatedSpace X]
    {a : X ⟶ Sp k} {b : Y ⟶ Sp Ω}
    (pb : IsPullback π b a (Sp.map (algebraMap k Ω)))
    (over : φ ≫ π = π) {σ : Ω →+* Ω} (frob : IsFrob k σ)
    (w : φ ≫ b = b ≫ Sp.map σ)

lemma Setup.over {π : Y ⟶ X} {φ : Y ⟶ Y} (h : Setup π φ) : φ ≫ π = π := by
  cases h; assumption

structure Data (A : AbSh.{1,u} (EtSite X)) (B : AbSh.{1,u} (EtSite Y)) where
  res : A.Arrow B
  Φ : B.Arrow B
  comm : Φ.comp res = res

variable {A : AbSh.{1,u} (EtSite X)} {B : AbSh.{1,u} (EtSite Y)}

inductive Data.Valid (D : Data A B) : Prop
| mk {π : Y ⟶ X} {φ : Y ⟶ Y} (setup : Setup π φ)
    (res : D.res.base = EtSite.map π)
    (phi : D.Φ.base = EtSite.map φ)
    (bij : ∀ y, Function.Bijective (D.res.app y))

abbrev Data.frame (D : Data A B) : Sel.Frame where
  ar := (A.single 0).Rsections
  geo := (B.single 0).Rsections
  Φ := (D.Φ.single 0).rg
  res := (D.res.single 0).rg
  comm := (CxSh.Arrow.rg_comp ..).symm.trans
    (congrArg (fun f => (f.single 0).rg) D.comm)

end HS

/-- Hochschild–Serre comparison interface. -/
class HS : Prop where
  good {X Y : Scheme.{0}} {A : AbSh.{1,u} (EtSite X)} {B : AbSh.{1,u} (EtSite Y)}
    {D : HS.Data A B} (h : D.Valid) : D.frame.Good
  qiso {X Y : Scheme.{0}} {A : AbSh.{1,u} (EtSite X)} {B : AbSh.{1,u} (EtSite Y)}
    {D : HS.Data A B} (h : D.Valid) (ht : ∀ x, IsAddTorsion (A.stalk x)) :
    D.frame.hs.Qiso

end OAI.AlgebraicGeometry.FunctionFieldBSD
