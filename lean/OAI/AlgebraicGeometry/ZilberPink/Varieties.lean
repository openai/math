module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.KrullDimension

/-!
# Complex algebraic varieties

A variety is represented by a reduced separated scheme of finite type over ℂ
together with an identification of its complex points. The default topology
and plots are analytic. The topology `zar` is Zariski.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

/-- Complex variety structure. Use a fresh type (or canonical instances in this library)
to avoid diamonds. -/
class Var (X : Type) where
  /-- Reduced separated scheme of finite type over ℂ. -/
  model (X) : SchFT ℂ
  [model_reduced : IsReduced model.X]
  /-- Identification on points. -/
  points (X) : X ≃ model.ratPt
  /-- Analytic topology. -/
  [topology : TopologicalSpace X]
  /-- Smooth and holomorphic plots. -/
  [plots : Plots X]
  /-- Compatibility. -/
  hol_points : ∀ x, HolAt points x
  hol_points_symm : ∀ x, HolAt points.symm x

export Var (model points)
attribute [instance] Var.model_reduced
attribute [implicit_reducible] Var.topology Var.plots
attribute [scoped instance 100] Var.topology Var.plots

variable {X Y : Type} [Var X] [Var Y]

/-- Evaluation of morphisms. -/
def onPts (f : model X ⟶ model Y) (x : X) : Y :=
  (points Y).symm (f.pt (points X x))

/-- Morphism. -/
@[fun_prop] def Morph (f : X → Y) : Prop :=
  ∃ a : model X ⟶ model Y, f = onPts a

/-- Locally closed immersion. -/
def Imm (f : X → Y) : Prop :=
  ∃ a : model X ⟶ model Y, f = onPts a ∧ IsImmersion a.hom

/-- Underlying scheme point. -/
def supp (x : X) : (model X).X :=
  (points X x).val.support

/-- Zariski topology. -/
@[implicit_reducible]
def zar (X : Type) [Var X] : TopologicalSpace X := .induced supp inferInstance

/-- Zariski closed. -/
def ZC (s : Set X) : Prop := @IsClosed X (zar X) s

/-- Zariski open. -/
def ZO (s : Set X) : Prop := @IsOpen X (zar X) s

/-- Irreducible. -/
def ZI (s : Set X) : Prop := @IsIrreducible X (zar X) s

/-- Zariski locally closed. -/
def ZLC (s : Set X) : Prop := @IsLocallyClosed X (zar X) s

/-- Constructible. -/
def ZK (s : Set X) : Prop := @IsConstructible X (zar X) s

/-- Closure. -/
def zcl (s : Set X) : Set X := @closure X (zar X) s

/-- Closure inside the scheme. -/
def schClosure (s : Set X) : Set (model X).X := closure (supp '' s)

/-- Dimension of the closure; zero for empty. -/
def dimZ (s : Set X) : ℕ :=
  ((topologicalKrullDim (schClosure s)).unbotD 0).toNat

/-! ## Models over the algebraic numbers -/

/-- Model. -/
class QForm (X : Type) [Var X] where
  qmodel (X) : SchFT qbar
  qcart (X) : SFT.Cart (Sp.map (algebraMap qbar ℂ)) (model X) qmodel

export QForm (qmodel qcart)

variable [QForm X] [QForm Y]

/-- Identification with complex points. -/
def qpoints (X : Type) [Var X] [QForm X] :
    X ≃ (qmodel X).pt (Sp.pt (algebraMap qbar ℂ)) :=
  (points X).trans (qcart X).ratEquiv

/-- Automorphisms fixing the algebraic numbers. -/
abbrev QGal := ℂ ≃ₐ[qbar] ℂ

/-- Action on complex points. -/
def qconj (σ : QGal) (x : X) : X :=
  let p := SFT.pt.map (qpoints X x) σ.toAlgHom.toRingHom
  (qpoints X).symm (SFT.pt.cast p (by
    rw [Sp.pt_map]
    exact congrArg Sp.pt (RingHom.ext (fun r => σ.commutes r))))

/-- Algebraic point. -/
def QPt (x : X) : Prop := ∀ σ, qconj σ x = x

/-- Galois stable. -/
def Defined (s : Set X) : Prop := ∀ σ, MapsTo (qconj σ) s s

/-- Morphism over the algebraic numbers. -/
@[fun_prop] def QMorph (f : X → Y) : Prop :=
  ∃ a : qmodel X ⟶ qmodel Y, ∀ x, a.pt (qpoints X x) = qpoints Y (f x)

end OAI.AlgebraicGeometry.ZilberPink.AG
