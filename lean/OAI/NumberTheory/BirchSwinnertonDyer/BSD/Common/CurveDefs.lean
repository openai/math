module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineSection
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Curves, orders of vanishing and degree

A `Curve R` is a smooth proper geometrically integral curve (or family thereof) over `R`.
For a section of a line bundle on a curve over a field we define:

* order at a point (minimum order along any formal arc through it)
* degree (over an algebraic closure, write the line bundle as a difference of effective
  divisors and count with multiplicity)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits AlgebraicGeometry
open scoped PowerSeries

namespace BSD.Common

section Definition

variable {R S : Type} [CommRing R] [CommRing S]

class Sch.IsCurve (X : Sch R) : Prop where
  exists_model : ∃ m : X.Model,
    SmoothOfRelativeDimension 1 m.obj.hom ∧ IsProper m.obj.hom ∧ GeometricallyIntegral m.obj.hom

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

instance (X : Sch R) [h : X.IsCurve] (f : R →+* S) : (X.bc f).IsCurve where
  exists_model := by
    obtain ⟨m, h₁, h₂, h₃⟩ := h.exists_model
    refine ⟨m.bc f, ?_⟩
    change SmoothOfRelativeDimension 1 (pullback.snd m.obj.hom (spMap f)) ∧
      IsProper (pullback.snd m.obj.hom (spMap f)) ∧
      GeometricallyIntegral (pullback.snd m.obj.hom (spMap f))
    exact ⟨MorphismProperty.pullback_snd _ _ h₁, inferInstance, inferInstance⟩

structure Curve (R : Type) [CommRing R] extends Sch R where
  isCurve : toSch.IsCurve

attribute [instance] Curve.isCurve

instance : Coe (Curve R) (Sch R) where
  coe := Curve.toSch

abbrev Curve.Hom (X Y : Curve R) := X.toSch ⟶ Y.toSch

@[instance_reducible]
def Curve.bc (X : Curve R) (f : R →+* S) : Curve S where
  toSch := X.toSch.bc f
  isCurve := inferInstance

end Definition

variable {K : Type} [Field K]

namespace Sch

variable (X : Sch K)

/-- An arc. -/
abbrev Arc := X.pts K⟦X⟧

def center (c : X.Arc) : X.pts K :=
  X.map PowerSeries.constantCoeff (by ext; simp) c

def constArc (x : X.pts K) : X.Arc := X.extend K _ x

/-- Arcs agree modulo X^n. -/
def ArcEq (c d : X.Arc) (n : ℕ) : Prop :=
  let I := Ideal.span {(PowerSeries.X : K⟦X⟧)^n}
  let i := Ideal.Quotient.mk I
  X.map i rfl c = X.map i rfl d

/-- A parametrized formal disc, specified by an arc with nonzero derivative. -/
structure Param (x : X.pts K) where
  arc : X.Arc
  center : X.center arc = x
  nondeg : ¬ X.ArcEq arc (X.constArc x) 2

end Sch

variable {X : Sch K}

namespace LineBundle

variable {L : LineBundle X}

/-- Expansion along an arc, using a chosen frame. -/
def taylor (L : LineBundle X) (c : X.Arc) (e : (L.fiber c).Frame) :
    L.Section →ₗ[K] K⟦X⟧ where
  toFun s := e.coord (s.app c)
  map_add' _ _ := map_add _ _ _
  map_smul' a s := by
    rw [Section.smul_app, map_smul]
    simp only [smul_eq_mul, Algebra.smul_def, RingHom.id_apply]

/-- Vanishing order at a rational point. -/
def Section.order (s : L.Section) (x : X.pts K) : ℕ∞ :=
  ⨅ (c : X.Arc) (_ : X.center c = x) (e : (L.fiber c).Frame), (L.taylor c e s).order

theorem Section.order_le (s : L.Section) {x : X.pts K} (c : X.Arc) (hc : X.center c = x)
    (e : (L.fiber c).Frame) : s.order x ≤ (L.taylor c e s).order :=
  iInf_le_of_le c (iInf_le_of_le hc (iInf_le _ e))

/-- Effective divisor of zeros (meaningful when section nonzero and field algebraically
closed). -/
def Section.zeros (s : L.Section) : X.pts K →₀ ℕ :=
  by classical
     exact if h : ∃ D : X.pts K →₀ ℕ, ∀ x, s.order x = ↑(D x) then h.choose else 0

def Section.zeroCount (s : L.Section) : ℕ := s.zeros.sum fun _ n => n

/-- Concretely defined degree over an algebraically closed field. -/
def rationalDegree (L : LineBundle X) : ℤ :=
  Classical.epsilon fun d =>
    ∃ (M : LineBundle X) (s : (L * M).Section) (t : M.Section),
      s ≠ 0 ∧ t ≠ 0 ∧ d = (s.zeroCount : ℤ) - t.zeroCount

def degree (L : LineBundle X) : ℤ :=
  (L.bc (algebraMap K (AlgebraicClosure K))).rationalDegree

end LineBundle

namespace Sch

/-- Genus recovered from section dimensions: over an algebraically closed field, this
is the maximal deficiency `deg L + 1 - h⁰(L)`. -/
def rationalGenus (X : Sch K) : ℕ :=
  ⨆ (L : LineBundle X), (L.degree + 1 - Module.finrank K L.Section : ℤ).toNat

def genus (X : Sch K) : ℕ :=
  (X.bc (algebraMap K (AlgebraicClosure K))).rationalGenus

variable {Y : Sch K}

def arcOrder (X : Sch K) (c : X.Arc) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : X.ArcEq c (X.constArc (X.center c)) n), (n : ℕ∞)

/-- Ramification index at a point (infinite for constant maps). -/
def NatHom.ramification (f : X ⟶ Y) (x : X.pts K) : ℕ∞ :=
  ⨅ (c : X.Arc) (_ : X.center c = x), Y.arcOrder (f.onPts _ c)

/-- Degree of a map of curves, via the effect of pullback on line bundles over
an algebraic closure; convention: zero for a constant map. -/
def NatHom.curveDegree (f : X ⟶ Y) : ℕ :=
  let i := algebraMap K (AlgebraicClosure K)
  Classical.epsilon fun d =>
    ∀ (L : LineBundle (Y.bc i)), (L.pull (f.bc i)).degree = d * L.degree

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
