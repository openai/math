module

public import OAI.NumberTheory.Transcendence.Geo.Along.Ops
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-!
# Picard varieties and retracts
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

section

variable {k K : Type} [Field k] [Field K]
  {X : SchFT k} {X' : SchFT K} {i : (Sp k).pt K}

/-- The action on geometric Picard classes by field endomorphisms.
Via pullback along `id × Spec σ`. -/
def picAct (c : SFT.Cart i.hom X' X) (σ : K →+* K) (h : i.map σ = i) :
    X'.X.Pic →+ X'.X.Pic :=
  (c.act (Sp.map σ) (congrArg Scheme.pt.hom h)).hom.picMap

end

/-- Picard variety controls the geometric torsion in Pic. -/
class PicVar : Prop where
  exists_var {k : Type} [Field k] (X : SchFT k)
    [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]
    (x : star k ⟶ X) :
    ∃ A : AGp (Sp k), A.AbVar ∧
      ∀ {K : Type} [Field K] [IsAlgClosed K]
        (i : (Sp k).pt K) {X' : SchFT K} (c : SFT.Cart i.hom X' X),
        ∃ (f : A.pt i →+ X'.X.Pic) (n : ℕ), Function.Injective f ∧
          (∀ σ h a, f (A.map σ h a) = picAct c σ h (f a)) ∧
          n ≠ 0 ∧ ∀ L : X'.X.Pic, IsOfFinAddOrder L → n • L ∈ f.range

/-- An abelian variety retracts off the Picard of a curve up to isogeny. -/
class JacobianRetract : Prop where
  retract {k : Type} [Field k] [Infinite k] (A : AGp (Sp k)) (h : A.AbVar) :
    ∃ (C : SchFT k) (_ : star k ⟶ C) (n : ℕ),
      IsProjective C.π ∧ Smooth C.π ∧ GeometricallyConnected C.π ∧
      Order.krullDim C.X = 1 ∧ n ≠ 0 ∧
      ∀ {K : Type} [Field K]
        (i : (Sp k).pt K) {C' : SchFT K} (c : SFT.Cart i.hom C' C),
        ∃ (f : A.pt i →+ C'.X.Pic) (g : C'.X.Pic →+ A.pt i),
          (∀ σ h a, f (A.map σ h a) = picAct c σ h (f a)) ∧
          (∀ σ h L, g (picAct c σ h L) = A.map σ h (g L)) ∧
          ∀ a, g (f a) = n • a

/-- A hyperplane-section type retraction on the geometric Picard,
splitting up to isogeny on torsion. -/
class PicProjector : Prop where
  retract {k : Type} [Field k] [Infinite k] (X : SchFT k)
    [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]
    (x : star k ⟶ X) :
    ∃ (C : SchFT k) (p : star k ⟶ C) (u : C ⟶ X),
      IsProjective C.π ∧ Smooth C.π ∧ GeometricallyConnected C.π ∧
      Order.krullDim C.X = 1 ∧ p ≫ u = x ∧
      ∀ {K : Type} [Field K] [IsAlgClosed K]
        (i : (Sp k).pt K) {X' C' : SchFT K}
        (d : SFT.Cart i.hom X' X) (c : SFT.Cart i.hom C' C),
        ∃ (f : C'.X.Pic →+ X'.X.Pic) (n : ℕ), n ≠ 0 ∧
          (∀ σ h L, f (picAct c σ h L) = picAct d σ h (f L)) ∧
          ∀ L : X'.X.Pic, IsOfFinAddOrder L →
            f ((c.liftMap d u).hom.picMap L) = n • L

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
