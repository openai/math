module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAtoms
public import OAI.AlgebraicGeometry.ZilberPink.AG.Prod
public import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Orbit

/-!
# Inputs for boundary

`Needs` collects some facts from Pink geometry needed for the boundary interface,
below `Supply`. Not exhaustive (we use common toolbox as well).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary

open OAI.NumberTheory.Transcendence Groups
open Pink AG Set Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G R : QGrp}

/-- For GSp. -/
def AdjointCondition (h : Hodge G) : Prop :=
  ∀ (H : QGrp) (f : G.Hom H), f.Adjoint →
    H.Minimal ∧ H.Cartan (f (h iDel)) ∧ ¬ H.CompactType

/-- Pointwise adjoint weights criterion. -/
def Types (h : Hodge G) (U : Subgroup (GL G.n ℂ)) : Prop :=
  ∀ (p q : ℤ), ∀ A ∈ G.lie, A ≠ 0 →
    (∀ s, G.mat (h s) * A * G.mat ((h s)⁻¹) = char p q s • A) →
    -1 ≤ p ∧ -1 ≤ q ∧ p+q ≤ 0 ∧
    (A ∈ lieOf G.W ↔ p+q < 0) ∧ (A ∈ lieOf U ↔ p+q = -2)

/-- Criteria we give for Jacobi datum at the basepoint. -/
structure Seeds (h : Hodge G) (U : Subgroup (GL G.n ℂ)) (q : G.Hom R) : Prop where
  conn : G.Conn
  closedU : ZClosed (U : Set (GL G.n ℂ))
  ratU : DefinedOver ℚ (U : Set (GL G.n ℂ))
  normalU : G.sub ≤ Subgroup.normalizer (U : Set (GL G.n ℂ))
  leU : U ≤ G.W
  real : h.Real
  types : Types h U
  quot : q.QuotientBy G.W
  diag_gal (σ t) : h (twist σ t, twist σ t) = G.gal σ (h (t,t))
  center : range (fun t => q (h (t,t))) = Subgroup.center R
  nice : AdjointCondition (h.map q)

/-- Candidate element in second factor, on which the cocharacter
acts by weight 1 (type -1) at t=2. Used to test tangent dimension.
-/
def Candidate (H : Subgroup (G × R)) (h : Hodge R) (b : R) : Prop :=
  let t : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  (1,b) ∈ H ∧ b ≠ 1 ∧ h (t,1) * b * (h (t,1))⁻¹ = b ^ 2

/-- Witness for small relative MT-leaf dimension. Indeed the Lie kernel
of MT over first factor, weight -1 component for first Hodge index, has
exponentials producing candidates (injectively; if exp A = exp B, conjugate
by h₂(t,1) for arbitrary small t, use exp injective near 0). Thus has dimension
≤ d.
-/
def Thin (h₁ : Hodge G) (h₂ : Hodge R) (d : ℕ) : Prop :=
  ∃ H : Subgroup (G × R), ZClosed (H : Set (G × R)) ∧
    (∀ σ a b, (a,b) ∈ H → (G.gal σ a, R.gal σ b) ∈ H) ∧
    (∀ s, (h₁ s, h₂ s) ∈ H) ∧
    ∀ b, Candidate H h₂ b → d = 1 ∧
      ∀ b', Candidate H h₂ b' → ∃ t, h₂ (t,1) * b * (h₂ (t,1))⁻¹ = b'

/-- Requests for boundary. -/
class Needs : Prop where
  prime {G : QGrp} (h : Hodge G) :
    G.Conn → G.Red → h.Real → h.Types →
    (∀ t, h (t,t) ∈ Subgroup.center G) → AdjointCondition h →
    ∃ (S : PointedDomain) (f : G.Hom S.P), S.Prime ∧ f.Adjoint ∧ S.h S.pt = h.map f
  jac {G R : QGrp} {h : Hodge G} {U : Subgroup (GL G.n ℂ)} (q : G.Hom R) :
    Seeds h U q → Orbit.Input h U
  relations (s : System) {A B : PointedDomain} {K : A.Level} {L : B.Level} :
    A.IntegralNeat K → B.IntegralNeat L → ∀ d,
    ∃ C : Set (Set (A.Base s K × B.Base s L)), C.Countable ∧
      (∀ Z ∈ C, ZC Z ∧ (∀ x, dimZ {y | (x,y) ∈ Z} ≤ d) ∧
        Z = zcl {p ∈ Z | A.CM p.1 ∧ B.CM p.2}) ∧
      ∀ x y, Thin (A.h x) (B.h y) d → ∃ Z ∈ C, (A.proj s K x, B.proj s L y) ∈ Z

end OAI.AlgebraicGeometry.ZilberPink.Boundary
