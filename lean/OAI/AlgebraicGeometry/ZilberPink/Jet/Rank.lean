module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.OpenOrbit
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitBounds
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorConnection
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Returns

/-!
# Jet rank interface
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags Matrix Function
open scoped Matrix.Norms.Elementwise
open Nonstandard Period

variable [M : World] [Arith M]

abbrev GSpace (X : InternalSystem) := ★(Subgroup (GL X.X.n ℂ))
abbrev V (X : InternalSystem) (e : ★ TensorExpr) := iVec ℂ (X.track e).E
abbrev Z (X : InternalSystem) (e : ★ TensorExpr) := iVec ℤ (X.track e).E
abbrev ZEnd (X : InternalSystem) (e : ★ TensorExpr) := iMat ℤ (X.track e).E (X.track e).E

/-- Inputs. `h` is the dimension lower bound. `y` are coordinates in a
sector, given via a joint tuple `x`; `s` the de Rham vector over them
and `t` its companion. `v`, `w` their Betti comparisons. -/
structure Test
    (X : InternalSystem) (u : ★ ℝ)
    (e : ★ TensorExpr) (G : GSpace X) (h : ℕ)
    (i : Ix) (x : ReturnEstimates.Space i)
    (π : ★(X.i → i.α)) (j : ★X.X.patch)
    (r : ReturnEstimates.Chart i) (D : ★(ReturnEstimates.RootModel i.α X.X))
    (y : X.Place)
    (s t : V X e) (v w : Z X e) : Prop where
  scale : Huge u
  stock : Standard ☆(stock e)
  pays : ReturnEstimates.Pays (.poly u) x
  projected : ☆(y = x ∘ π)
  sector : ☆(y ∈ X.X.U j)
  reads : ☆(∃ f, s = x ∘ f)
  shear : ∃ C : ZEnd X e, Poly u ☆‖C‖ ∧ ☆(t = C.map Int.cast *ᵥ s)

  v_small : Poly u ☆‖v‖
  w_small : Poly u ☆‖w‖
  compare : ☆((e.eval (X.X.P j y)).val *ᵥ s = Int.cast ∘ v)
  compare₂ : ☆((e.eval (X.X.P j y)).val *ᵥ t = Int.cast ∘ w)
  invariant : ☆(MumfordTate.FixesTensor G e w)
  aligned : ☆(D.Aligned π j r x)
  complex : ☆(Complex.I ∈ D.Y.E)
  fine : ReturnEstimates.Fine X u π j r x D
  reward (p : ★ TensorExpr) : Standard ☆(Period.stock p) →
    ∃ H : ★ ℝ, Poly u H ∧ ☆(MumfordTate.OrbitEstimate G p (MumfordTate.gammaOn X.X D.f p) H)
  orbit : ☆(OpenOrbit G e (Int.cast ∘ v) ⬡(h : ★ ℕ))

/-- Analogue of a transverse derivative rank bound.
To follow under availability for limited good X. -/
def Rank (X : InternalSystem) : Prop :=
  ∀ {u e G h i x π j r D y s t v w}, Test X u e G h i x π j r D y s t v w →
    ∀ [Finite (X.track e).E],
    ∀ {A}, TensorConnection (RingHom.id (★ ℂ)) X e y A →
    ∃ L : Fin h → Derivation (ReturnEstimates.tinyField u) (★ ℂ) (★ ℂ),
      (∀ i, covK A ((L i).restrictScalars ℚ) (asVec ℂ _ t) = 0) ∧
      LinearIndependent (★ ℂ) (fun i => covK A ((L i).restrictScalars ℚ) (asVec ℂ _ s))

end OAI.AlgebraicGeometry.ZilberPink.Jet
