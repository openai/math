module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Price

/-!
# Determinant: independence of nuclear test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal


variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Plaza} {L : Alphabet P}

namespace Board

variable (B : Board L 𝕜)

/-- Pointed real absolutely convex subset: subsheaf containing zero,
stable under negation and convex combinations (here, for r,s ≥ 0,
`r x + s y` is `(r+s)` times some element). -/
structure Test (X : B.C) where
  contains : ∀ {U : L.S.T}, Sec L (B.draw.obj X) U → Prop
  restrict {U V} (a : V ⟶ U) {x} : contains x → contains (res L a x)
  local_ {U x} (s : Sieve U) : s ∈ L.S.J U →
    (∀ V (a : V ⟶ U), s a → contains (res L a x)) → contains x
  zero {U} : contains (0 : Sec L (B.draw.obj X) U)
  neg {U} {x : Sec L (B.draw.obj X) U} : contains x → contains (-x)
  convex {U} {x y : Sec L (B.draw.obj X) U} (r s : ℝ) : contains x → contains y →
    0 ≤ r → 0 ≤ s → ∃ z, contains z ∧
      readout L (B.scalar X (↑(r+s) : 𝕜)) z =
        readout L (B.scalar X r) x + readout L (B.scalar X s) y

namespace Test

variable {B} {X : B.C} (T : B.Test X)

/-- Width of f(T) at real radius r: capacity of `r•f(T)` relative
to unit ball. Measuring on sections of T suffices (every section
of the image is locally the image of such a section). -/
def width (f : X ⟶ X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : Sec L (B.draw.obj X) U, ⨆ (_ : T.contains x),
    L.S.cost (fun a => B.ball X 1 (res L a
      (readout L (B.draw.map f ≫ B.scalar X r) x)))

def IsNuclear : Prop :=
  ∃ m : ℕ, ∀ t : ℝ, 0 ≤ t →
    T.width (𝟙 X) (Real.exp t) ≤ ENNReal.ofReal ((2+t)^m)

/-- f(T) contains (f-id)(Ball), for f an isomorphism. -/
def Captures (f : X ⟶ X) [IsIso f] : Prop :=
  ∀ U (x : Sec L (B.draw.obj X) U), B.ball X 1 x →
    T.contains (readout L (B.draw.map ((f - 𝟙 X) ≫ inv f)) x)

def average (f : X ⟶ X) (R : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..2, (T.width f (R*x)).toReal - (T.width (𝟙 X) (R*x)).toReal

end Test

/-- For any regular pivot the stated price by radius averages is
also the one obtained with any nuclear test capturing its deviation.
Finiteness of widths included; integrability thus automatic since
widths increase on nonnegative radii (by convexity with zero). -/

def WidthRule : Prop :=
  ∀ (X : B.C) (f : X ⟶ X) [IsIso f], B.Nuclear (f - 𝟙 X) →
    B.Priceable f ∧
    (∃ T : B.Test X, T.IsNuclear ∧ T.Captures f) ∧
    ∀ T : B.Test X, T.IsNuclear → T.Captures f →
      (∀ r : ℝ, 0 ≤ r → T.width (𝟙 X) r < ∞ ∧ T.width f r < ∞) ∧
      Tendsto (T.average f) atTop (𝓝 (B.logDet f).toReal)

end Board
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
