module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.House
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Slate.Run

/-!
# Earnings by renewal: ledger of rules

Contract for operating through both frames of emission, ADS demit, in
the Era. We state the earnings rules, and what we need of the format and
the nonlinear slate calculation. We bundle these conclusions (`Account`)
for passing between stages.

* In both frames we solve a slate and get its residual `R`.
* In the fan, we can cash this in for earnings on the target region
  (`Cash`).
* At emission stations there is an intermediate currency, backed by the
  blank studio, paying out less; then we carry a debt and cash it in for
  full earnings on the target region.
* `Cash` and its blank variant include a **gain at divergence**, for
  recovering the untested components etc. This comes from recovery in
  the (non-surrogate) studio.

The ledger itself doesn't refer to *how* a slate is solved, specific
gauges, etc. For instance, the gain at divergence is available for the
actual residual of any proposed qualified increment; likewise the gap
to initial debt. These mechanisms can also be used during rescue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast]

abbrev Slate.R [Zoom] {p : Frame} {s : Studio} {σ τ : Type} [Finite σ] [Finite τ]
    (q : Slate p s σ τ) (h : Panel s σ τ) : Line τ :=
  (q.Q h).eval

section

variable [Zoom]

namespace House

variable (b : House)

/-- A tax unit. -/
abbrev tax := b.c.f * Design.c 200

variable {σ τ : Type} [Finite σ] [Finite τ]

/-! ## Earnings -/

/-- Gain at divergence. The user selects a price not above `throughPrice`. -/
def Gain (a : Act) (U : Set K4) (throughPrice : ℝ) (R : Line τ) : Prop :=
  ∀ (k) ⦃p : ℝ⦄, p ≤ throughPrice → Raw.PriceOn U p (R k) →
    Raw.PriceOn U (p + 100 * b.tax)
      (Raw.div ((b.studio a).venue (sky k)) (R k))

/-- Earning in the active studio. -/
structure Cash (a : Act) (l lGap : ℝ) (g : Line τ) (f : Wire b.active τ) (R : Line τ) :
    Prop where
  gap (k X) : X ∈ b.roi → Price (b.tier lGap X) (R k X - b.sur g f k X)
  gain : b.Gain a b.roi ((55+l) * b.u) R
  gain_outside : b.Gain a b.outside ((8+2*l) * b.z.year.P 31) R

/-- Shared format of the residuals. -/
structure Shape (a : Act) (R : Line τ) : Prop where
  symm : Symm R
  real : Pair R R
  sync : Sync (b.frame a) R
  width : Width (b.studio a).w R
  fresh : Fresh (b.frame a) R

/-- Receipt for a qualified increment. Use `cast` below for the studio
frame properties (fine, symmetric, etc.). -/
structure Receipt (a : Act) (g : Line τ) (q : b.ListSlate a σ τ)
    (h : Panel (b.studio a) σ τ) : Prop where
  eval : q.g h = b.clean a g + h.eval
  fresh : Fresh (b.frame a) (q.g h - b.clean a g)
  bed : b.Bed a (q.g h)
  warm (k) : (q.take h k).Warm b.z.year
  shape : b.Shape a (q.R h)
  price : Price 0 (q.R h)

/-- Additional receipt at emission: earning in the blank studio,
and gap to initial debt. -/
structure BlankCash (g : Line τ) (q : b.ListSlate .emit σ τ)
    (h : Panel b.blank σ τ) : Prop where
  gap (k X) : X ∈ b.roi →
    Price (52 * b.u) (q.R h k X - (q.take h k).F X)
  gain : b.Gain .emit b.roi (50 * b.u) (q.R h)
  debt : Price (53 * b.u) (b.debt g (q.g h) 0 - q.R h)

/-! ## Rules -/

/-- Slate rules at chosen workloads. -/
structure SlateRules (b : House) (σ τ : Type) [Finite σ] [Finite τ] : Prop where
  cast {a} {q : b.ListSlate a σ τ} : q.Ready → q.Cast
  invoice {a} {q : b.ListSlate a σ τ} : q.Ready → q.Invoice
  receipt {a g} {q : b.ListSlate a σ τ} {h} :
    b.Plan a g q → q.Increment h → b.Receipt a g q h
  fan_cash {g} {q : b.ListSlate .fan σ τ} {h} :
    b.Plan .fan g q → q.Increment h →
      b.Cash .fan 0.58 0.64 (q.g h) 0 (q.R h)
  blank_cash {g} {q : b.ListSlate .emit σ τ} {h} :
    b.Plan .emit g q → q.Increment h → b.BlankCash g q h

/-- Rules for rescue. -/
structure DebtRules (b : House) (τ : Type) [Finite τ] : Prop where
  shape {g₀ g : Line τ} {f} :
    b.Entry .emit g₀ → b.Bed .emit g → b.Voice f →
    Fresh (b.frame .emit) (g - b.clean .emit g₀) →
      b.Shape .emit (b.debt g₀ g f)
  cash {g₀ g : Line τ} {f} :
    b.Entry .emit g₀ → b.Bed .emit g → b.Voice f →
      b.Cash .emit 0.47 0.57 g f (b.debt g₀ g f)
  delta {g g' : Line τ} {f} {p} :
    b.Bed .emit g → b.Bed .emit g' → b.Voice f → Price p (g' - g) →
      Price (min b.z.year.cap (p + 100 * b.tax))
        (b.sur g' f - b.sur g f - lin b.blank (g' - g))
  tape {P : Cloth Unit τ} {g} {f : Wire b.active τ} :
    b.Bed .emit g → b.Voice f →
    b.active.air.Bank lens b.active.cap P →
    Taped P (tick 1) g →
    (∀ i, P (tick 1) (fun _ z => f z.1 i z.2)) →
      Taped P (tick b.active.cap) (b.sur g f)

/-- The ledger. -/
structure Account (b : House) : Prop extends b.Lawful where
  clean {τ : Type} [Finite τ] {a} {g : Line τ} : b.Bed a g → b.Bed a (b.clean a g)
  set {τ : Type} [Finite τ] {a} {g : Line τ} : b.Bed a g → b.Bed a (b.set a g)
  slate {σ τ : Type} [Finite σ] [Finite τ] : b.SlateRules σ τ
  rescue {τ : Type} [Finite τ] : b.DebtRules τ

end House

end

/-- Earnings by renewal. -/
class Ledger : Prop where
  account [Zoom] {b : House} : b.Lawful → b.Account

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict
