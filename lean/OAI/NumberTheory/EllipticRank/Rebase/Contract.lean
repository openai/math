module
public import OAI.NumberTheory.EllipticRank.Rebase.Result

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

/-- Arithmetic, not hot or cold. Lets us choose a quote mesh before
assembling a station. -/
structure MeshParameters (z : Params) : Prop where
  large : 1000000000 ≤ z.K0
  low_bar : (SlackS 600000000).Mod z.bar

/-- Raw Mid trials. -/
class Rooted (z : Plates true) : Prop extends Pages z, PlusPage z where
  mesh : MeshParameters z.toParams
  has_air : ∃ a : Air z, AirPage a
  top : ∃ U, Sync z U ∧ ∀ V, V ≤ U
  prime_small {p} : z.Has p → z.u.Mod p.num
  mid : z.G = EjS 17
  sharp : z.sharp = z.G
  roomy : z.roomy = true
  sharper : z.G ≤ EjS 54
  large_n : (1 ≺ₐ[(EjS 54).v] (z.T : ℝˢ)) ∧
    ((z.T : ℝˢ)^4 ≺ₐ[(EjS 54).v] (z.n : ℝˢ))
  lanes : hlog (hcard z.L) ≺ₐ[(EjS 54).v] (z.n : ℝˢ)

/-- Priced raw Big Mid trials. -/
structure Watered (z : Plates true) [z.G.Small Quota] : Prop where
  rooted : Rooted z
  unit : z.unit = z.G.res (Ej 12)
  rebate : z.rate.val ≺ₐ[Ej 12] 1
  sale : z.Sale

/-- Endpoints at which we'll rebase. -/
structure Span (z : Plates true) where
  L : z.C.Zone z.w
  U : z.C.Zone z.w
  le : L ≤ U
  syncL : Sync z L
  syncU : Sync z U

namespace Span
variable {z : Plates true} (b : Span z)

/-- Mass difference. To be the rebased unit. -/
def amount := z.mass b.U - z.mass b.L

/-- Stability condition to retain grid action on rebased sheets. -/
def Grid (g : GridAction z.toSheets) :=
  ∀ M, b.L.image (g.strut M) ≤ b.L ∧ b.U.image (g.strut M) ≤ b.U

section
variable [z.G.Small Quota]

/-- Gain in a single flux test. -/
def gain (c : Quote) (f : z.Cart) :=
  z.costCart c f b.L - z.costCart c f b.U - z.G.res c.floor * b.amount

/-- Controlled-price span, for a single quote. Use when amount positive.
Cart may depend on quote. Test surcharge after dividing by amount, through Low. -/
def Paid (c : Quote) :=
  ∃ f, z.Saturated c f ∧
    (b.gain c f / b.amount).val ≤ₐ[Slack 600000000] (50 * z.target c)

/-- Payment criterion on all quotes of a sheet. -/
structure Mint (q : QuoteSheet) : Prop where
  quoted : z.Quoted q
  pos : 0 < b.amount
  big : 1 ≼ₐ[Ej 12] b.amount.val
  paid (j : q.J) : b.Paid (q.ask j)

end

/-- Sheets of the resulting trial (sharper outer accuracy, fewer width symbols;
arithmetic parameters and recipe shared with Raw). -/
def sheets [Rooted z] : Sheets false where
  toAmbient := z.toAmbient
  toSettings := { z.toSettings with
    roomy := false
    sharp := EjS 54
    sharp_ge := Rooted.sharper (z := z)
    bounds := Rooted.large_n (z := z) }
  fits := by
    rcases z.fits with ⟨a,x,c,d⟩
    exact ⟨a,x,c,d⟩
  motor := {
    sigX := z.sigX
    Q := z.Q
    w := z.w
    track := z.track
    legal_track := z.legal_track
    track_one := z.track_one
    track_mul := z.track_mul
    track_add := z.track_add
    unit := b.amount }
  liner := {
    v := fun x => (b.U ⊓ z.v (min z.ledge (max 0 x))) ⊔ b.L
    legal_v := by
      change Legal (fun x => (b.U ⊓ z.v (min z.ledge (max 0 x))) ⊔ b.L)
      legal
    den := b.L
    le := fun _ => le_sup_right }

end Span

/-- Family of rebased trials, one per span (even at zero amount). -/
structure Rolling (z : Plates true) [Rooted z] where
  printing (b : Span z) : Printing b.sheets
  pages (b : Span z) : Pages ⟨b.sheets, printing b⟩
  total (b : Span z) : Total ⟨b.sheets, printing b⟩
  grid (b : Span z) (g : GridAction z.toSheets) :
    b.Grid g → GridAction b.sheets
  strut (b g h) : (grid b g h).strut = g.strut

namespace Rolling
variable {z : Plates true} [Rooted z] (r : Rolling z)

def trial (b : Span z) : Trial false :=
  ⟨⟨b.sheets, r.printing b⟩, r.pages b⟩

/-- Specifies data preserved on rebasing, and price cap with payments.
Additional rank condition separate (`SoundScan`). -/
structure Sound : Prop where
  bounded {W} {b : Span z} {g} (h : b.Grid g) :
    RadixSync g W b.L → RadixSync g W b.U →
    Bounded (r.trial b).toPlates (r.grid b g h) W b.U
  cuts {W} {b : Span z} {g U} (h : b.Grid g) :
    RadixSync g W U → b.L ≤ U → U ≤ b.U →
    GoodCut (r.trial b).toPlates (r.grid b g h) U
  price [z.G.Small Quota] {b : Span z} {q} :
    Watered z → b.Mint q → MeshSale (r.trial b).toPlates q

end Rolling

/-- Floor guarantee for every filled quote on a synchronized span. -/
def GainLaw (z : Plates true) [z.G.Small Quota] :=
  ∀ (b : Span z) (c : Quote) (f : z.Cart),
    z.Client c → z.Filled c f →
      0 ≤ₐ[Ej 12] (b.gain c f).val

/-- Net and quote estimates. -/
structure MeshLaw (z : Params) : Prop where
  exists_net : ∃ q : QuoteSheet, z.Net q
  floor {c} : z.Client c → 0 ≤ c.floor ∧ c.floor ≤ Slack 580000000
  slack {c} : z.Client c → z.cashBound c ≤ c.floor + z.target c / 10000
  target {c} : z.Client c →
    (Slack 580000000)⁻¹ ≤ z.target c ∧ z.target c ≤ Slack 580000000
  width {c} : z.roomy = true → z.Client c → z.Wide c.x ∧ z.Wide c.y
  cheap {c A} : z.roomy = true → z.Client c → z.Buys c A → z.CheapB A

/-- Final upgrade after coarsening. -/
def Upgrade (z : Plates true) :=
  ∀ (q : QuoteSheet), z.Net q → MeshSale z q → PricePage z

end OAI.NumberTheory.RankCircuits.Square
