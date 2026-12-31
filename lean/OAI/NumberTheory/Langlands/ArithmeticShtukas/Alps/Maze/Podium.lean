module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sparkler
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prize.Medal
public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing

/-!
# Paid issuer API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Supply PIT
open scoped Ac

open Place Wall Lander Mitten
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {Flt : Fleet B.rates p}

namespace Maze

variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {w : m.Warranty s l Flt}

variable (M : Maze t w z L Q)

/-- `Period.Till.fee` in stationary parameters. -/
def yawCost : Q.Yaw →+ L.O.Fee :=
  M.price.read.toAddMonoidHom.comp
    (Q.costs.cost.toAddMonoidHom.comp Lab.qr.toAddMonoidHom)

/-- Issuer at this yaw cost map from any chamber cabinet. -/
def sprite {T : Theme I} {a : Run g.costumer T} (r : T.Records)
    (d : Cabinet a L.O) : Sparkler (a.years.machine r) Q.Yaw :=
  ⟨fun b => Cabinet.give d r (M.yawCost b)⟩

variable (k : Floor z U) (r : k.x.Forms t)

/-- Source sparks (as sold). -/
abbrev sparkle : Sparkler (k.x.engine s r) Q.Yaw :=
  M.sprite r (M.chief.cabinet s k.c k.H (width z))

/-- Keep the sparks of a higher cabinet. -/
abbrev glint (H : I → ℝ) (le : Chief.Lower k.H H) :
    Sparkler (k.x.engine s r) Q.Yaw :=
  M.sprite r (M.chief.narrow s k.c k.H (width z) H le)

/-- Carry the sparks of another cabinet. -/
abbrev ferry (v : t.Valid) (c : I → Cabin) (j : ∀ i, k.cabin.Reindex (c i)) :
    Sparkler (k.x.engine s r) Q.Yaw :=
  M.sprite r (M.chief.recore s k.c k.H (width z) v c j)

/-- Destination sparks matching `sparkle`. -/
abbrev twinkle (n : k.x.Pages m) (ep : Chief.Spots z k.c) :
    Sparkler (k.x.epEngine s w.polished n) Q.Yaw :=
  M.sprite n (M.chief.visitSale w k.c k.H (width z) ep)

namespace Finance

variable [JacketKit] {μ : Mist l y t} {v : t.Valid}
variable {M k}

/-- Axis backing record, without the station readiness prerequisites of full production. -/
structure Powered (pays : M.Finance v) (k : Floor z U) {r : k.x.Forms t}
    (h : k.Tower μ f r) (β : (pays.paid k h).Ballot) : Prop where
  prize : Prize ((pays.paid k h).edict β) (f.light (dims S)) Q.footing.cone
  bond : Q.Bond ((pays.paid k h).edict β) Q.bill
  sparkle : (M.sparkle k r).Empowers ((pays.paid k h).edict β) (f.light (dims S))
  glint (H le) : Chief.High z k.c H k.deck →
    (M.glint k r H le).Empowers ((pays.paid k h).edict β) (f.light (dims S))
  ferry (c j) : (M.ferry k r v c j).Empowers ((pays.paid k h).edict β) (f.light (dims S))
  twinkle (p : (pays.paid k h).Trail) :
    (M.twinkle k p.n p.turns).Empowers p.edict (f.light (dims S))
  cure (d a) : Q.Protected (Lab.qr a) d →
    (pays.paid k h).crew.Cure ((pays.paid k h).edict β) (Q.bill d) a

lemma Powered.full {r : k.x.Forms t} {pays : M.Finance v} {h : k.Tower μ f r}
    {β : (pays.paid k h).Ballot} (p : pays.Powered k h β)
    (ok : (pays.paid k h).crew.Sound ((pays.paid k h).edict β)) :
    Q.FullBond ((pays.paid k h).edict β) Q.bill where
  toBond := p.bond
  squares _ x := (Teller.apart_iff _ _ _ _ _).mpr x
  cure d z u := ⟨_,ok,p.cure d z u⟩

end Finance

end Maze

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
