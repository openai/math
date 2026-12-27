module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tangent
public import Mathlib.Analysis.Complex.Basic
-- For downstream users:
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin

open CategoryTheory AlgebraicGeometry Function Filter Topology
open BSD.Common BSD.Plate
open scoped Analytic
set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S] {Y B : QP R}

/-- Rational differential presentation `(a/b) dj`. -/
structure RatForm (Y : QP R) where
  j : Y ⟶ QP.ga R
  a : Y ⟶ QP.ga R
  b : Y ⟶ QP.ga R

@[instance_reducible]
def RatForm.bc (r : RatForm Y) (i : R →+* S) : RatForm (Y.bc i) :=
  ⟨r.j.bc i, r.a.bc i, r.b.bc i⟩

/-- Value of function. -/
def val (g : Y ⟶ QP.ga R) {i : R →+* S} (x : Y.space.pt i) : S :=
  g.hom.app i x

/-- Differential of function. -/
def dval (g : Y ⟶ QP.ga R) {i : R →+* S} (x : Y.space.pt i)
    (v : Y.space.Tangent x) : S :=
  (val g v.val).snd

section
variable {K : Type} [Field K] {i : R →+* K}

def RatForm.coeff (r : RatForm Y) (x : Y.space.pt i) : K :=
  val r.a x / val r.b x

def RatForm.eval (r : RatForm Y) (x : Y.space.pt i) (v : Y.space.Tangent x) : K :=
  r.coeff x * dval r.j x v

end

/-- Tangent maps bijective at points in the fiber over this ring. -/
def Light (f : Y ⟶ B) {i : R →+* S} (b : B.space.pt i) : Prop :=
  ∀ x : Y.space.pt i, f.hom.app i x = b → Bijective (f.hom.tangent x)

/-- Complex points above b have bijective tangent maps and are defined over S (lift as points). -/
def Clear (f : Y ⟶ B) {i : R →+* S} (v : S →+* ℂ) (b : B.space.pt i) : Prop :=
  Light f (B.space.map (g := v.comp i) v rfl b) ∧
    ∀ x : Y.space.pt (v.comp i), f.hom.app _ x = B.space.map v rfl b →
      ∃ x' : Y.space.pt i, Y.space.map v rfl x' = x

/-- Identity of differentials summed on one fiber, using any lifts
of a tangent vector. -/
def Sums (f : Y ⟶ B) {i : R →+* S} (b : B.space.pt i)
    (ω : ∀ x : Y.space.pt i, Y.space.Tangent x → S)
    (z : B.space.Tangent b → S) : Prop :=
  ∀ (u : B.space.Tangent b)
    (v : ∀ x : {x // f.hom.app i x = b}, Y.space.Tangent x.val),
    (∀ x, f.hom.tangentTo x.property (v x) = u) →
      (∑ᶠ x, ω x.val (v x)) = z u

section
variable {K : Type} [Field K]

structure FlatTarget {Y B : QP K} (v : K →+* ℂ) (t : Y ⟶ B)
    (e : B.space.pt (.id K)) : Prop where
  dim : B.Dim 1
  compact : CompactSpace (B.space.pt v)
  connected : ConnectedSpace (B.space.pt v)
  homeo : Nonempty (({B.space.map (g := v) v rfl e}ᶜ : Set _) ≃ₜ ℂ)
  tends : Tendsto (t.hom.app v) (cocompact _) (𝓝 (B.space.map v rfl e))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin
