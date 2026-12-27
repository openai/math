module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Theta.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Case
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Link
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Calibrate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Presentation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.QuinticComparator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Polar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Heights
import OAI.NumberTheory.BirchSwinnertonDyer.Window
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Periods
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Over

/-!
# The quintic example
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common _root_.CategoryTheory CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

noncomputable def exhibit : Exhibit Fiber.shape b R PF.spec χ where
  generator := P6.Three89.cyclicF1
  localTrace := Fiber.localTrace
  globalTrace := setup.globalTrace
  av := A.spec_isAV
  dim := A.spec_dim.trans dimension
  empty := empty
  dataField := fieldData
  fieldLattice := field_lattice
  coords := Fiber.kernel
  coding := T
  link := linkage
  exhaustive := Fiber.exhaustive c
  optimal := Fiber.optimal c
  columns := Fiber.cols c aligned
  period := (P6.Three89.period_iff (-4) _).mpr F1.spec_period
  overField := by rw [F1.spec_period,h_eq]; exact Fiber.quinticOver
  phase := by rw [F1.spec_period,h_eq]; exact phase_exact
  sound := theta_exact.1
  theta_exact := theta_exact.2
  R := PA.spec
  induced := Wheel.inducedA ..
  dual := (Biext.spec_isDuality ..).mpr PA_dual
  polar := polar
  lattice := height d_eq' _
  detects := detects _ _
  presentation := presentation
  obstacle := obstacle

open BSDSpec.Quintic

/-- The exhibit for the actual case, along with any properties proved
for this very coding. -/
public lemma with_coding (G :
    ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {κ : Gal(K/ℚ) ≃* Multiplicative Five}
      (d : BSDSpec.Abelian.Hub F1.spec κ) {f : FieldData K} {N : Kernel f F1.spec d.A},
    Coding Fiber.shape N → Prop)
    (h : G b T) :
    ∃ θ : Exhibit Fiber.shape actual.hub R PF.spec χ, G actual.hub θ.coding := by
  refine return_to_H
    (fun _ _ _ κ => ∀ d : BSDSpec.Abelian.Hub F1.spec κ,
      ∃ θ : Exhibit Fiber.shape d R PF.spec χ, G d θ.coding) ?_ _
  intro b'
  rw [Wheel.hub_unique F1.toAV labeling c.emb b']
  exact ⟨exhibit,h⟩

public lemma actual_exhibit : Claim actual := by
  obtain ⟨θ,_⟩ := with_coding (fun {_} {_} {_} _ {_} {_} _ => True) trivial
  exact ⟨θ⟩

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Theta.statement : Statement :=
  ⟨_,actual_exhibit⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
