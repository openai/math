module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Hymn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carol
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Reissue

/-! # Echo invocation and epic wages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

open Mitten Lander Custodian Epic Mirror Teller Wall Cabinet

variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Flt : Fleet B.rates p} {w : m.Warranty s l Flt}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {z : Island l y}


namespace Tyrol

open Alps

abbrev spot (z : Island l y) (f : Face) (c : Cabin) : Maze.Floor z frame :=
  ⟨baseCamp f,c,peak z⟩

abbrev solo (w : m.Warranty s l Flt) (f : Face) (z : Island l y) (e : Bool)
    (flap : Index → Option Tray) : Shooting w.tape frame y where
  d := baseCamp f
  m := pad m f z e
  T _ := z.T e
  W := z.W
  e := peak z
  flap := flap

/-- Fee source data. -/
structure Note (w : m.Warranty s l Flt) (f : Face) (z : Island l y) (e : Bool) where
  flap : Index → Option Tray
  lit : (solo w f z e flap).run.Lit
  rad : Radiation (solo w f z e flap).run (pad m f z e)

namespace Note

variable {e : Bool} (n : Note w f z e)

abbrev shoot := solo w f z e n.flap

abbrev till {σ : Type} {L : Legend l y Z σ} (price : L.O.Prices Q) :=
  cashier (n.shoot.period Flt f L (z.T e) n.lit) price n.rad

abbrev wages (L : Legend l y Z σ) (price : L.O.Prices Q) : Wages w.polished s Q z e :=
  (n.till (L := L) price).deposit.passbook.issue .direct

structure Rings : Prop where
  rad : n.shoot.run.Ground → Radiant n.rad
  back (i) : (n.shoot.back i).tray = (baseCamp f).tray i


abbrev carol (ma : Maze t w z L Q) (c : Cabin) : ma.Carol (spot z f c) where
  e := e
  n := pad m f z e
  flap := n.flap
  lit := n.lit
  rad := n.rad

end Note

open Lab Venue

variable [BareLaw] [RefrainLaw] [OfficeLaw] [BookLaw] [DayLaw] [SealLaw] [DepositLaw]
variable [Price.InitialAPI] [Period.TillKit]

variable {ma : Maze t w z L Q} {v : t.Valid}
variable {M : Model t w.polished s l y} {μ : Mist l y t}
variable {T : Rail M f} {k : ℕ} {Y : Bay M Q z} {e : Bool}

theorem Bay.Speaks.hymn (mt : mainTempo.Valid)
    (h : Y.Safe μ T k) (sp : Y.Speaks μ ma)
    (fin : ma.Finance v) (fol : ma.Follows)
    {n : Note w f z e} (a : n.Rings) :
    Y.Hymn μ e (n.wages L ma.price) := by
  intro c
  let r := n.carol ma c
  have l : r.Loud := ⟨a.rad,a.back,h.pad_tight mt c e⟩
  have p₁ := h.crown_peak mt c
  have p₂ := h.leaf_clear mt c e
  have x := l.earned fin p₁.snow p₁.high
  have y := l.visit fin p₁.snow p₁.high
  have d := (Maze.Carol.Earns.native l fin.toKey x).fits
  have d' := (Maze.Carol.Earns.visit fin.toKey y).fits
  have b := d'.booth
  refine ⟨ma.epStall (spot z f c) e r.leaf y.lit, b.certified, ?_⟩
  intro q hq

  constructor
  · exact (congrArg ((echo w.polished s f z c e).collect 1) (b.wage hq)).trans
      (Teller.Deposit.echo_fee (r := c.fstBurst frame) d d'
        (fol r l fin.toKey x y (zero_lt_one.trans_le fin.span)) hq)
  · intro τ
    exact ((sp (spot z f c) p₁ p₂ y.lit τ).collect (h.cert p₁ _) b.certified hq).trans
      (h.wage hq p₁ _)

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
