module
public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.EllipticRank.ScaleEj
public import OAI.NumberTheory.EllipticRank.Dense.Bill
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

/-- Number of columns per quote. -/
abbrev Quota : NSA.Obj := HFin (EjN 14)

/-- Mesh resolution -/
abbrev quoteMesh : ℝˢ := Slack 590000000

structure QuoteData where
  s : Stamp
  x : ℝ
  y : ℝ

abbrev Quotes := ★(QuoteData)
/-- Slot and widths to test single-column masks. -/
abbrev Quote := Hy QuoteData

namespace Quote
@[internal] def s (r : Quote) : Slot := ★(r.s)
@[internal] def x (r : Quote) : ℝˢ := ★(r.x)
@[internal] def y (r : Quote) : ℝˢ := ★(r.y)
/-- Slope floor through precision, forced on filled carts by reduction rebates. -/
@[internal] def floor (r : Quote) := (r.y - r.s.mu)*r.s.nu
end Quote

namespace Params
variable (z : Params)

/-- Admissible quote. Mass of slot measured by `mu` is significant
relative to mesh; widths at least `floorWide`, but may exceed the `Width`
range of a non-roomy trial. -/
@[internal] def Client (c : Quote) :=
  z.Live c.s ∧ quoteMesh⁻¹ ≤ c.s.mu ∧
  z.floorWide ≤ c.x ∧ c.x ≤ z.ledge ∧ z.floorWide ≤ c.y ∧ c.y ≤ z.ledge

/-- Branch matrices allowed as columns: zero, or (dyadic case) booked
version of an integral matrix meeting the width limit with slack. -/
@[internal] def Buys (c : Quote) (A : z.branch) :=
  A = 0 ∨ ∃ B : z.branch, A = z.booked B ∧ z.Dyad c.s ∧ z.OkB B ∧
    c.x + z.htB B + z.logSize z.bookingNum + (Ej 0)⁻¹ ≤ c.y

/-- Scale for surcharge. -/
@[internal] def target (c : Quote) :=
  z.K0 / 100 * c.s.self

/-- Cart budget per unit at empty cut. -/
@[internal] def cashBound (c : Quote) :=
  c.y*c.s.nu + z.K0/100000000 * c.s.self

/-- Batch of columns. Internal. -/
abbrev Cart := Arr Quota z.branch

@[internal] def Filled (c : Quote) (f : z.Cart) :=
  ∀ i, z.Buys c (f i)

@[internal] def replace (f : z.Cart) (i : Quota) (A : z.branch) : z.Cart :=
  ★(Function.update f i A)

end Params

namespace Plates
variable (z : Plates true) [z.G.Small Quota]

/-- Cost of a cart at a master tape cut. -/
def costCart (c : Quote) (f : z.Cart) (U : z.C.Zone z.w) :=
  z.bill c.s c.x c.y f ((z.X c.s).hull U)

@[legal] theorem legal_costCart : Legal z.costCart := by unfold costCart; legal

/-- Raw bill condition. -/
def Sale :=
  ∀ {c f}, z.Client c → z.Filled c f →
    z.costCart c f ⊥ ≤ z.G.res (z.cashBound c) * z.unit

/-- Unused cart column where replacements can't raise cost significantly (through Ej12). -/
def Saturated (c : Quote) (f : z.Cart) :=
  z.Filled c f ∧ ∃ i : Quota, f i = 0 ∧ ∀ A, z.Buys c A →
    (z.costCart c (z.replace f i A) ⊥).val ≤ₐ[Ej 12] (z.costCart c f ⊥).val

end Plates

/-- Small hyperfinite family of quotes. -/
structure QuoteSheet where
  J : NSA.Obj.{0}
  [finite : HFinite J]
  [nonempty : Nonempty J]
  ask : J ⟶ᵢ Quotes
  small : (hcard J : ℝˢ) ≤ Slack 580000000

attribute [instance] QuoteSheet.finite QuoteSheet.nonempty

namespace Params

def Quoted (z : Params) (q : QuoteSheet) :=
  ∀ j, z.Client (q.ask j)

/-- Covering the admissible quotes, preserving dyadic eligibility. -/
def Net (z : Params) (q : QuoteSheet) :=
  z.Quoted q ∧ ∀ c : Quote, z.Client c → ∃ j,
    let d : Quote := q.ask j
    |d.s.a - c.s.a| ≤ quoteMesh⁻¹ ∧
    |d.s.b - c.s.b| ≤ quoteMesh⁻¹ ∧
    |d.s.t - c.s.t| ≤ quoteMesh⁻¹ ∧
    |d.x - c.x| ≤ quoteMesh⁻¹ ∧
    |d.y - c.y| ≤ quoteMesh⁻¹ ∧
    (z.Dyad c.s → z.Dyad d.s)

end Params

end OAI.NumberTheory.RankCircuits.Square
