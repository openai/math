module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefectDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionBasic

/-!
# High-frequency relation for wave states

`HF L j s t x y` says the state sequences x, y, both weakly null at level j,
are compatible with qualitative transport at this level, from s to t.
It refers only to the two time slices and the limiting configuration L.
Defects are tested after projection to each sign (no cross-term constraint).

Construction from waves: `High`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace HF
open Ray PDO Torus Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type}

/-- Normalized state at level j. -/
def normalized (j : ℝ) (x : State ι) : V 3 (ι ⊕ ι) :=
  Sum.elim (up j x.1) (up (j-1) x.2)

/-- Symbol a = −ip/|ξ| in the normalized velocity graph. -/
def slope (q : WP) (e : Bool) (ξ : X 3) : ℂ :=
  -Complex.I * (↑(root q e ξ / len ξ) : ℂ)

/-- Phase involution reducing both signs to true when testing bounds. -/
def orient (e : Bool) (z : Phase 3) : Phase 3 :=
  if e then z else (z.1, -z.2)

variable [Fintype ι]

/-- Regularity hypothesis for a limiting configuration. -/
def Ready (L : LinearEq ι) (S : Set ℝ) : Prop :=
  ∃ I : Set ℝ, IsOpen I ∧ S ⊆ I ∧ L.Backdrop 25 I

variable [DecidableEq ι]

/-- Projection to the signed displacement. -/
def projection (L : LinearEq ι) (e : Bool) (t : ℝ) : Symb 3 (Matrix ι (ι ⊕ ι) ℂ) :=
  fun z =>
    let q := L.prin (event t z)
    let r := slope q (!e) z.2
    (slope q e z.2 - r)⁻¹ • Matrix.of fun i =>
      Sum.elim (fun j => if i = j then -r else 0) (fun j => if i = j then 1 else 0)

/-- Defect projected onto displacement of the specified sign. -/
def atSign (L : LinearEq ι) (j : ℝ) (e : Bool) (t : ℝ)
    (x : ℋ (State ι)) (a : Symb 3 (EndMat ι)) : ℝ :=
  defect (normalized j x)
    (fun z => let π := projection L e t z; π.conjTranspose * a z * π)

/-- Observable pullback, allowing the extra multiplier m. -/
def maskPull (L : LinearEq ι) (j s t : ℝ) (m : Phase 3 → ℝ) (e : Bool)
    (a : Symb 3 (EndMat ι)) : Symb 3 (EndMat ι) :=
  fun z =>
    let R := m (orient e z) •
      (weightedTransport L e j s t z).map Complex.ofReal
    star R * a (traj L.prin e s t z) * R

/-- Masked version (e.g. cutoffs during evolution).
`m` is specified for the true sign. -/
structure Masked (L : LinearEq ι) (j s t : ℝ) (m : Phase 3 → ℝ)
    (x y : ℋ (State ι)) : Prop where
  ready : Ready L (uIcc s t)
  mask : Obs m
  left : Weak (Y ι) j x
  right : Weak (Y ι) j y
  pull (e a) : Obs a →
    atSign L j e t y a = atSign L j e s x (maskPull L j s t m e a)

end HF

/-- High-frequency relation. -/
abbrev HF {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : LinearEq ι) (j s t : ℝ) (x y : ℋ (State ι)) : Prop :=
  HF.Masked L j s t 1 x y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
