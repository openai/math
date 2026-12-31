module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.SunPort
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Glade.Books.GDrive
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Lane.ClearLane

/-!
# Paired URI seats throughout a generic Era

Two probe lanes at the room with common Hero source data. Their Epoch
duet uses the *same* rigging. This lets us share the fixed stool (at the
`Seats.peer` step in `Origin.Seated`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup
open _root_.Filter Supply Stereo Cuisine Tide Emission Anchor
open Regional Gig

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}]
  {g : Config F}
  {W : Hanger g} {L : Daylight g.setup}
  {I J J' : Type} {U : UFrame I} {V : UFrame J} {V' : UFrame J'}

open Cabaret

structure Songs (W : Hanger g) : Prop where
  sings {S : Finset Nat.Primes} {r : Stage g.d.N} {I : Type} {U : UFrame I}
    {x} {a a' : CardG W.toPallas S r I} :
    g.S₀ ⊆ S → a.Lane U x → a'.Lane U x → ∀ pins,
      Sings W.good (a.plan pins) (a'.plan pins) U x.shape

variable {S : Finset Nat.Primes} {r : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
  {a : Glade g W.T.K} {hq : a.d.p ∉ g.S₀}
  {b : U.Branch V} {k : J → r.Packet → ℤ}
  {b' : U.Branch V'} {k' : J' → r.Packet → ℤ}
  {t t' : AlleyTerrain (W.scope a.d hq)}
  {s : Sign} {fc : Col → g.clock.Color}

lemma openYear [W.T.SecantLaws] [RankQuotients.{0}]
    (songs : Songs W) (guide : Camp.Guide _ _ W.good)
    (inc : g.S₀ ⊆ S)
    (p : a.Books W.toPallas S r hq x b k t L s fc)
    (q : a.Books W.toPallas S r hq x b' k' t' L s fc)
    (j : ℚ) (ρ : ℝ) (d : Deck U) :
    Ballroom ((a.book W.toPallas S r (W.τ r) hq x b k t).dial s fc j) ρ d
      (a.book W.toPallas S r (W.τ r) hq x b k t).run
      (a.book W.toPallas S r (W.τ r) hq x b' k' t').run := by
  let z := (a.book W.toPallas S r (W.τ r) hq x b k t).dial s fc j
  let P : CardG W.toPallas S r I :=
    ⟨_, hq, p.hot.good, z.n.ref, z.w, (a.book W.toPallas S r (W.τ r) hq x b k t).run⟩
  let Q := {P with run := (a.book W.toPallas S r (W.τ r) hq x b' k' t').run}
  have h : P.Lane U x := p.lane (W.τ r)
  have h' : Q.Lane U x := q.lane (W.τ r)
  let bill : Pins := ⟨s.left, s.right, j⟩
  filter_upwards [h.epoch d.epoch, h'.epoch d.epoch] with i hi hi'
  obtain ⟨t,t',tune,ban,M,lobby,sing⟩ :=
    songs.sings (a := P) (a' := Q) inc hi hi' bill
  refine ⟨_, p.hot.subset, t, t', ?_, ?_⟩
  · intro A zoom rate
    obtain ⟨_,pass⟩ := guide.fills sing.left A zoom rate
    exact ⟨_,pass, guide.transfers sing.left sing.right sing.lr sing.rl A zoom rate _ pass⟩
  · exact ⟨_, (P.plan bill).rig, (Q.plan bill).rig, sing.left.toFair, sing.right.toFair,
      ban, M, _, Finset.Subset.rfl, tune, lobby,
      sing.left.hears, sing.right.hears, .of_forall fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
