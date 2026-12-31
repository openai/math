module

public import OAI.NumberTheory.Langlands.Salon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Snowman
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Platform
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Joint

/-!
# Era booths and uniform solving at the day parameters

Here:

* `rd.thyme`: bare platform family (readers varying).
* `M.hutch`: era booth on the D side.
* `M.endcap`: corresponding EP deposit, yielding
  a valid booth as soon as we have Visits.
* `Hearth`: charter asserting bare solver and era booth validity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Place Supply PIT Teller Wall
open scoped Ac

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t}
variable {Flt : Fleet B.rates p} {d : Deck U}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {μ : Mist l y t} {w : m.Warranty s l Flt}

namespace Rise.RawD

variable (rd : x.RawD s r) (v : t.Valid) (U : UFrame I) (f : Face) (H : I → ℝ)

/-- Bare poster family, all readers. -/
abbrev thyme (p : x.Reads) :
    Poster f.cone ((rd.hedge v U f H).grove.seeds (bareHead f).eff) :=
  .ofScene ((rd.platform v U f H p).full.scene f.cone)

/-- The solver charter; peeling simultaneously allowed if `peel`. -/
abbrev Scented (G : I → ℝ) (peel : Prop) :=
  Varietal (rd.hedge v U f H) peel (rd.guard v G) (rd.thyme v U f H)

end Rise.RawD

namespace Maze

section D

variable (M : Maze t w z L Q) (k : Floor z U) (r : k.x.Forms t) (rd : k.x.RawD s r)
variable (v : t.Valid) (ρ : k.x.Reads)

/-- Paid platform. -/
abbrev loftPaid :=
  (M.cup k r (k.x.lit t s k.H)).platform rd v k.H ρ

/-- D era booth. -/
@[instance_reducible]
def hutch : Tyrol.Booth Q where
  A := (rd.platform v U f k.H ρ).full
  desk := ⟨(M.loftPaid k r rd v ρ).full, Q.bill⟩
  login := (DG.Graph.Map.id _).box
    (relief.reindex 0 (fun _ _ => Q.costs.E.zero_mem))

end D

omit [Serre.Available] [Brew] [Blend] in
lemma lit_ep (k : Floor z U) (w : m.Warranty s l Flt) : (k.epRun w).Lit := by
  intro i
  let a := m.toPodium.armor
  let u := Cloud.normalize (k.H i.1)
  exact Lamp.lit_of_fit (a.socket u).fit (a.rich u)

variable (M : Maze t w z L Q) (k : Floor z U) (e : Bool) (n : k.x.Pages m)

/-- EP endpoint deposit; its booth and stall are the ones from
`Deposit.asBooth` and `Deposit.asStall`. -/
abbrev endcap := (M.epTill k e n (lit_ep k w)).deposit

variable {M k e n} [Custodian.Period.TillKit]

lemma Key.endcap_fits (h : M.Key) (a : M.Visits k e n) :
    (M.endcap k e n).Fits (k.epRun w).buttons (dims S) :=
  (h.epRegister a).fits

lemma Key.endcap_valid [DayLaw] [DepositLaw] (h : M.Key) (a : M.Visits k e n) :
    (M.endcap k e n).asBooth.Valid (f.light (dims S)) :=
  (h.endcap_fits a).booth

end Maze
end

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} [QLinear B.N] {g : Foundry B S}
variable {s : g.Shop} {Flt : Fleet B.rates p}

structure Hearth (c : t.DayRights s l y Flt) (μ : Mist l y t) : Prop where
  bench {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face} {d : Deck U} {r : x.Forms t}
    (h : x.Stay t f d r) {H} (tale : Tale μ c (h.bare c H)) (ρ : x.Reads) :
    (Cart.center (((h.bare c H).platform ρ).full.scene f.cone)).P.Bench (f.light (dims S))
  strip {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face} {d : Deck U} {r : x.Forms t}
    (h : x.Stay t f d r) {H G : I → ℝ}
    (near : Tale μ c (h.bare c H)) (far : Tale μ c (h.bare c G))
    (le : ∀ i, (Cloud.normalize (H i)).val ≤ (Cloud.normalize (G i)).val)
    (peel : Prop) (mode : peel ∨ H = G) :
    (h.rawD s c.mood.charter).Scented c.amber.valid U f H G peel
  booth {I : Type} {U : UFrame I} {f : Face}
    {z : Island l y} {Z : Finset ℕ} {α : Type} {L : Legend l y Z α}
    {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
    {M : Maze t c.mood z L Q} (pays : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r) (ρ : k.x.Reads) :
    (M.hutch k r (h.rawD s c.mood.charter) c.amber.valid ρ).Valid (f.light (dims S))

variable {c : t.DayRights s l y Flt} {μ : Mist l y t}

lemma Hearth.thyme (h : Hearth c μ)
    {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face} {d : Deck U} {r : x.Forms t}
    (k : x.Stay t f d r) {H} (tale : Tale μ c (k.bare c H)) :
    (k.rawD s c.mood.charter).Scented c.amber.valid U f H H False :=
  h.strip k tale tale (fun _ => le_rfl) False (.inr rfl)

end

class HutchKit : Prop where
  hearth
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m} [QLinear B.N] {g : Foundry B S}
    {s : g.Shop} {Flt : Fleet B.rates p}
    {c : t.DayRights s l y Flt} {μ : Mist l y t}
    (sep : ∀ a, Display.Separable a t.pod) (σ : Snowman c μ) : Hearth c μ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
