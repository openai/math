module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Collar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit

/-!
# Upper-edge estimates needed for the characteristic fill ([V] N1)

Main definition `Intake`; see Thin for the
fill procedure, `Collar` for its output.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Wedge

variable {c : Source.Config}

/-- Properties of the base (not including high jets). -/
structure Base (s : Station c) : Prop where
  good : s.toBackground.Good c
  smooth : s.toBackground.RegPar ⊤
  settings : s.orbit.Settings
  solves : s.orbit.Solves

/-- Properties of the inserted play (not including gain or high jets). -/
structure Fits (s : Station c) (D : Drum) (p : Aug.Play c) : Prop where
  domain : p.D = D.wedge
  par : p.par = s.par .inner
  period : p.L = s.L
  free : p.force = 0
  settings : p.Settings
  solves : p.Solves

/-- Local operator for filling: even though near the axis there is no
feedback, it is convenient to freeze at the actual base readings
(on the entire cylinder). -/
abbrev nearOp (s : Station c) := (s.toBackground.law .inner).freeze (s.g .inner)

/-- Transfer of the local wave suffices at added points. -/
def Finish (s : Station c) (p : Aug.Play c) : Prop :=
  ∀ r : Rim, r.Good s.L (s.G .inner) (s.H .inner) →
    ∀ f : TenF, COn (Aug.mid c) f r.core →
    (∀ x ∈ r.core, ∀ᶠ y in 𝓝 x, y ∈ p.domain → f y = p.g y) →
    (∀ x ∈ r.core \ p.domain, (nearOp s).F f x = 0) →
    ∀ x ∈ r.core, (s.law .inner).F f x = 0

/-- High level (number of derivatives) for the fill inputs. -/
def prep (c : Source.Config) := c.r + 900

/-- We allow changing the extension off the wedge to have high derivatives
even up to the edge (other than axis). In particular on the upper graph
we can use the classical Eulerian derivatives. -/
structure Trim (s : Station c) (D : Drum) (p : Aug.Play c) (δ : ℝ)
    (g : TenF) : Prop where
  eq : EqOn g p.g p.domain
  periodic : Cyl.Periodic g s.L
  reg : COn (Aug.mid c) g p.domain
  high : COn (prep c) g (p.domain \ range p.ray)
  wave : ∀ y ∈ D.wedge, ‖D.rel y‖ ≤ δ → (nearOp s).F g (p.phi y) = 0

/-- Comparison inputs; burst insertion leaves the upper graph jets close. -/
structure Upper (s : Station c) (D : Drum) (K : Scale) (b : ℝ)
    (p : ℋ (Aug.Play c)) (δ : ℝ) (g : ℋ TenF) : Prop where
  pos : 0 < δ
  trim : Ev (Trim s D p δ g)
  jets : ∀ w : List (Fin 4), w.length ≤ prep c →
    ∀ y : ℋ (X 4), Ev (y ∈ D.wedge ∧ y ∈ D.punct ∧
      D.v y = D.hi (D.θ y) ∧ ‖D.rel y‖ ≤ δ) →
      K.Bd (-b) (pds w g (p.phi y) - pds w (s.g .inner) (s.orbit.phi y))

/-- Chart convergence at the gain rate. -/
def Placed (s : Station c) (K : Scale) (b : ℝ) (p : ℋ (Aug.Play c)) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ 4 → ∀ y : ℋ (X 4),
    K.Bd (-b) (pds w p.phi y - pds w s.orbit.phi y)

/-- Analytic inputs for the fill (there will also be geometry inputs). -/
structure Intake (s : Station c) (D : Drum) (K : Scale) (b : ℝ) (p : ℋ (Aug.Play c)) :
    Prop where
  base : Base s
  high : COn (prep c) (s.g .inner) ({x | rad x < 1} \ range s.orbit.ray)
  bounded : ∃ δ > 0, ∃ C : ℝ, ∀ y ∈ D.punct, ‖D.rel y‖ ≤ δ →
    D.hi (D.θ y) ≤ D.v y →
    ∀ w : List (Fin 4), w.length ≤ prep c →
      ‖pds w (s.g .inner) (s.orbit.phi y)‖ ≤ C
  pos : 0 < b
  fits : Ev (Fits s D p)
  finish : Ev (Finish s p)
  placed : Placed s K b p
  upper : ∃ δ g, Upper s D K b p δ g

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
