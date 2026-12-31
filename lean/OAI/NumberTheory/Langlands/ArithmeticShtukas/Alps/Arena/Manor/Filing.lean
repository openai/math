module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Forecast
public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Harvest
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BadgeReceipt
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-! Filing criterion (PM1). -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


theorem Manor.filing
    {a : Arena x t s U f D ι} (h : a.Manor)
    {P : a.Blossom} {β : a.Ballot} (z : a.Sprinkles a.H P)
    {flat : Prop} (w : Pollinates (a.edict β) P) (q : (a.edict β).Partners flat) :
    ∃ d, NearZero (a.edict β) d ∧ a.crew.Controls (a.edict β) d flat := by
  have := openWater
  have := harborCore
  refine controls z ?_ h ?_ q
  · intro x Y m g t d
    refine w _ _ _ _ t (d.mono fun n ⟨s,e⟩ => ⟨?_,e⟩)
    exact ⟨s.allowed,⟨s.width.supports,s.width.current,s.width.le,s.current⟩,s.white,s.marked⟩
  · intro x m b
    refine Voucher.badgeInvoice ?_ h.key.aboard.toAdjusted
    exact ⟨m.toParcel,(h.key.basic.heading.bright m.live).1,m.marked,
      h.key.regular.sales _ _ m.live b⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
