module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.JCore

/-!
# Transport energy on pads

The primitive `prim` is obtained by taking an ultralimit on the ambient space,
then restricting to the pad. At finite levels we use radial primitives anchored
at beacons, so invariant under alphabet permutations. Energy with integral
monodromy is measured on a fundamental region.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace World.Pad

section
variable (S : World) (I : Span) (α : Type) [Finite α]

def pin (n : ℕ) : S.Ambient I α :=
  Ambient.insertBand I (b := window α n) (S.beacon _ 0)

def near (n : ℕ) : Primitive (S.Ambient I α) :=
  W.radial (pin S I α n)

def through : Ultrafilter ℕ := Ultrafilter.of atTop

lemma through_le : (through : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

def far : Primitive (S.Ambient I α) :=
  Primitive.ul (near S I α) through

def prim : Primitive (S.Pad I α) :=
  (far S I α).pull preserves_val isometry_val

end

variable {S : World} {I : Span}

/-- Integral monodromy. The matrix assignment need not be a homomorphism. -/
structure Mon {R Γ : Type} [SMul Γ R] {α : Type} [Fintype α] [DecidableEq α]
    (ρ : Γ → Matrix α α ℝ) (f : R → S.Pad I α) : Prop where
  integral : ∀ γ, GridIso (ρ γ) 0 0
  equivariant : ∀ γ z, f (γ • z) = (f z).act (ρ γ)

variable {R : Type} [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]
variable {Γ : Type} [Group Γ] [MulAction Γ R]

def J {α : Type} [Finite α] (a : Arena R Γ) (f : R → S.Pad I α) : ℝ :=
  a.energy (prim S I α).toCharge f

/-- A field with integral monodromy and finite total Dirichlet energy. -/
structure Valid {α : Type} [Fintype α] [DecidableEq α] (a : Arena R Γ) (ρ : Γ → Matrix α α ℝ)
    (f : R → S.Pad I α) : Prop where
  mon : Mon ρ f
  nice : ∀ z, NiceAt f z
  finite : (dir _).mass f a.fund < ∞

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
