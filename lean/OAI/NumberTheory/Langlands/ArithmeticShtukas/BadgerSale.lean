module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Chips
public import OAI.NumberTheory.Langlands.Livery
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Weathered
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Lease
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Seal

/-! An annual badge sale

The two payouts, at one appointment/year, backed simultaneously
over layout changes. No movement through years here. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.perAnnum (g : Config F) (σ : ℝ) :=
  g.postage (σ⁻¹ * σ⁻¹) / σ ^ (g.clock.totalDim / 2)

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.perAnnum_pos (g : Config F) {σ : ℝ} (h : 0 < σ) :
    0 < g.perAnnum σ :=
  div_pos (g.postage_pos _) (pow_pos h _)

open scoped Ac
open Supply Rush Lander Author Emission

variable {u : ℕ}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

open Mandate Mountain

/-- Annual slot, width and weather site at an arbitrary palette. -/
structure Appointment (_sx : x.Slot H) where
  W : ℝ
  wide : 1 ≤ W
  y : ℕ → g.setup.QuakeShape
  site : Site l y
  stay : site.annual.s.Stays site.t.venue
  f : Face

variable {sx : x.Slot H} (a : Appointment sx)

namespace Appointment

abbrev persona : Persona (sx.booth a.wide) a.y :=
  ⟨a.site.annual, a.stay, {(P.film.pad a.f a.site.t).card}, (P.film.pad a.f a.site.t).data⟩

abbrev Streets := (sx.booth a.wide).run.years.Streets

abbrev crew (s : a.Streets) :=
  (⟨(sx.booth a.wide).run.years, (sx.booth a.wide).run.buttons, s⟩ : Crew K _)

end Appointment

open AG Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k g.n g.Emb]
  [Orientation l.ground.k]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]
  [HaveLocale]

variable [Serre.Available.{0}]

abbrev Appointment.payout (r : Sash g l u) (c : Face) (s : a.Streets) :
    Award (a.crew s) frame a.persona.m c l.Weight :=
  fun k => r.chips sx c a.f a.site.t a.W (k.layouts (a.crew s))

/-- At each allowed annual appointment, both payouts are backed.
Authority stays put. The Levies at a fixed rate allow movement through layouts.
-/
def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Sale (r : Sash g l u) (sx : x.Slot H)
    (B : BoxOffice.Board) (T : Bundle g p → Prop) : Prop :=
  ∀ (a : Appointment sx), T a.site.s.q.tag →
    ∀ (D : Clearance.Domain g.clock) (o : Thermo a.persona.twin),
    a.persona.Weathered D o →
    ∀ (s : a.Streets) (K : Set l.Weight),
      Levy o.X K (g.perAnnum D.σ) (a.payout r a.site.X s) ∧
      Levy o.Y K (g.perAnnum D.σ) (a.payout r a.site.Y s) ∧
      a.persona.Tenancy B s (a.payout r a.site.X s) (a.payout r a.site.Y s)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
