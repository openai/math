module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.OrbitInputs

/-!
# Finite field seam
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

open Availability
section
variable [M : World] [Arith M] [BandRules M] [AutWorld M]

variable {X : InternalSystem} {H : Hall'}

/-- Center context. -/
structure FieldPoint (F : CField) (f : Pass' H X) (k : ★ ℝ) (G : GSpace X) (y : X.Place) (P : PRoot X) : Prop where
  good : ☆(X.X.Good)
  limited : LimitedSize X
  huge : Huge k
  base : ☆(y ∈ X.X.base)
  place : PlaceIn (inc F) X y
  form : FormIn (inc F) X
  finite : FiniteDimensional F (Derivation ℚ F F)
  soft (z : F) : OrderBound.Soft k (cnorm z)
  softCenter (e) [Finite (IxOf X e)] : FinStock e → Both (OrderBound.Soft k) (center P e)
  pay : Compensates k G f
  mail : ∃ δ b, 0 < st δ ∧ Limited b ∧ st b < 1 ∧ OrbitInputs F f k δ b y P

variable {F : CField}

/-- Center comparison pair on any expression. -/
structure FieldDatum (k : ★ ℝ) (P : PRoot X)
    (e : ★ TensorExpr) [Finite (IxOf X e)] (s : IxOf X e → F) (v : Z X e) : Prop where
  stock : FinStock e
  cheap : Poly k ☆‖v‖
  comparison : (center P e).val *ᵥ (inc F ∘ s) = zComplex ∘ asVec ℤ _ v

abbrev Expect (G : GSpace X) (e : ★ TensorExpr) (v : Z X e) (h : ℕ) :=
  ☆(OpenOrbit G e (Int.cast ∘ v) ⬡(h : ★ ℕ))

def FieldCondition (k : ★ ℝ) (z : F) : Prop :=
  ∃ i : ★ ℤ, inc F z = zComplex i ∧ Poly k ☆‖i‖

end

/-- Goal: finite field rank with finitely many extra integer constants.
A seam between the field and template proofs. -/
def TransverseEstimate (M : World) [Arith M] [BandRules M] [AutWorld M] : Prop :=
  ∀ {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P},
    FieldPoint F f k G y P →
    ∀ {c}, OrderBound.Rule X c → OrbitColumns M →
    ∀ {e} [Finite (IxOf X e)] {s t : IxOf X e → F} {v w h},
      FieldDatum k P e s v → FieldDatum k P e t w →
      Expect G e v h →
      ☆(MumfordTate.FixesTensor G e w) →
      ∀ {C : Set F}, C.Finite → (∀ z ∈ C, FieldCondition k z) →
      ∀ {A}, TensorConnection (inc F) X e y A →
      ∃ D : Fin h → Derivation ℚ F F,
        (∀ i, covK A (D i) t = 0) ∧
        (∀ i, ∀ z ∈ C, D i z = 0) ∧
        LinearIndependent F (fun i => covK A (D i) s)

end OAI.AlgebraicGeometry.ZilberPink.Jet
