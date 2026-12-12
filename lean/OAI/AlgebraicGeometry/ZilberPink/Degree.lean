module

public import OAI.AlgebraicGeometry.ZilberPink.Varieties
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective degree

Projective space carries the variety structure induced by its complex
points. Degree is calculated from the Hilbert polynomial of the closure.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {ι : Type}

instance [Finite ι] : Var (CP ι) where
  model := rel ι (Sp ℂ)
  model_reduced := Smooth.isReduced (rel ι (Sp ℂ)).π
  points := (relPtEquiv ι _).symm
  hol_points x := by
    apply regAt_subtype.mpr
    refine (rel_pb ι (Sp ℂ)).regAt_pt_iff.mpr ⟨?_, ?_⟩
    · exact regAt_const.congr (.of_forall fun y => (relPtLift _ y).prop.symm)
    · exact regAt_id.congr (.of_forall fun y => (relPt_lift _ y).symm)
  hol_points_symm x := ((relSnd ι _).regAt_pt _).comp regAt_subtype_val

instance [Finite ι] : QForm (CP ι) where
  qmodel := rel ι (Sp qbar)
  qcart := relCart ι _

/-- Homogeneous coordinate vectors. -/
def repSet (s : Set (CP ι)) : Set (ι → ℂ) :=
  {v | ∃ x ∈ s, Rep x v}

variable [Finite ι]

/-- Hilbert function of the projective closure: rank of restriction of homogeneous
polynomials. -/
def projHilbert (s : Set (CP ι)) (d : ℕ) : ℕ :=
  let ev : MvPolynomial ι ℂ →ₗ[ℂ] (repSet (zcl s) → ℂ) :=
    LinearMap.pi (fun v => (MvPolynomial.aeval v.val).toLinearMap)
  Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule ι ℂ d).map ev)

/-- Eventual Hilbert function as polynomial. -/
def projHilbertPoly (s : Set (CP ι)) : Polynomial ℚ :=
  Classical.epsilon fun p => ∀ᶠ n : ℕ in Filter.atTop, p.eval (n : ℚ) = projHilbert s n

/-- Projective degree. The rational value is a natural number, so the floor is exact. -/
def projDegree (s : Set (CP ι)) : ℕ :=
  let p := projHilbertPoly s
  ⌊p.leadingCoeff * p.natDegree.factorial⌋₊

end OAI.AlgebraicGeometry.ZilberPink.AG
