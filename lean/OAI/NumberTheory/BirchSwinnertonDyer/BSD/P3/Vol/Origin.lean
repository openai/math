module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
open CategoryTheory Limits
open SharedCat Probe

universe u
variable {P : Probe.{u}}

/-- Compact object with small reduction data. -/
structure Tiny (p : ℕ) (X : P.RAb) : Prop where
  compact : LCCompact X
  finite_kernel : LCFinite (kernel (p • 𝟙 X))
  finite_cokernel : LCFinite (cokernel (p • 𝟙 X))

/-- Admissibility for volume calculations. -/
structure Adm (p : ℕ) (X : P.RAb) : Prop extends Tiny p X where
  rational : LC (Frac.obj (some p) X)

/-- Origin of the line of the rationalization, assigning log volume
`-length(kernel)` to the image. Used on `Adm` objects. -/
def generator (p : ℕ) (X : P.RAb) : ℝ :=
  -(kernel (Frac.ι (some p) X)).entropy.toReal -
    volR ((⊤ : X.Part).image (Frac.ι (some p) X))

/-- Transported generator minus target generator (for an isomorphism). -/
def index {p : ℕ} {X Y : P.RAb}
    (f : Frac.obj (some p) X ⟶ Frac.obj (some p) Y) : ℝ :=
  generator p X - generator p Y - logDet f


/-- Rational isomorphism at which `index` applies. -/
structure Comparable {p : ℕ} {X Y : P.RAb}
    (f : Frac.obj (some p) X ⟶ Frac.obj (some p) Y) : Prop where
  left : Adm p X
  right : Adm p Y
  isIso : IsIso f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
