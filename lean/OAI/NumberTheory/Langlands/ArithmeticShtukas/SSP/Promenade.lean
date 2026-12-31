module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Airfield
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Annual
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Link.LinkPrint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Closely
import OAI.NumberTheory.Langlands.ModelProperties

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Assembly of yearly Offers. -/

open LatticeModifications.Pins Probability.Langlands.Amal
open WireSys ArithmeticIntersections FundamentalCurve
open scoped Ac

variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {κ : Type} {D : ChartBook (Slots.store κ)} {k : PackOn D B.R.N.op}
  {J : Type} [Finite J] {I : Type} {U : UFrame I}
  (world : Suit k (T.prod J).op)
  (spot : Suit k T.unary.op)
  (fold : Hall.Fold T J)
  {L : T.Lock} (level : Suit k (L.prod J).op)
  {E : RaceFrames} (z : E.Field → J → T.Z)
  {Λ : Type} [Finite Λ] (r : Race Λ E spot.w)

variable [B.Valid] [T.Valid] [T.ProductLaws] [E.fieldF.CI]
  [Retrolaw.LawAPI] [HasWireExtensions.{0}] [Reamp.{0}] [Stock.StepLaw]
  [BannerAPI] [GenerationAPI] [BidAPI]

theorem promenade (esc : ∀ p, T.Escapes (fun i => z ⟨p,i⟩) E.cupF.f)
    (src : r.Source)
    (recov : ∀ l : LieQuotient T.K,
      ∃ (L : T.Lock) (level : Suit k (L.prod J).op),
        L.H ≤ l.kernel ∧ r.Recovery (flight spot fold level z))
    (wr : Releases world.w)
    (sr : Releases spot.w)
    {core} (bank : (Slots.store κ).Bank core) :
    r.Offers (flight spot fold level z) core := by
  let : QLinear world.m.cat := world.m.wire.qLinear_target
  have rich (n) (h : 0 ≤ n) : ∃ X, len world.m.cat X = n := by
    obtain ⟨X,e⟩ := Stock.Sound.avail (W := world.w) n h
    exact ⟨X,(world.scale.len_eq _).symm.trans ((world.w.len_eq X).trans e)⟩
  have esc' := field_escapes z esc
  obtain ⟨j,w⟩ := Retrolaw.LawAPI.exists_placesV world.m spot.m esc'
  obtain ⟨a⟩ := level.stair world (L.prodSub J).incl.op
  obtain ⟨q⟩ := Stock.StepLaw.exists_step E.fieldF (fun _ => spot.w) (fun _ => spot.scale)
  obtain ⟨p⟩ := plaza world spot q j
  obtain ⟨b⟩ := land fold w p a
  refine Race.annual (q := q) src world.scale wr sr
    (closely world spot fold z r esc recov w p) ?_ a.gate a.moves p.moves _ b
  exact p.step.printers rich world.full world.dance
    (farBank bank E.fieldF _ (fun _ => rfl) (fun _ => rfl))
    (Retrolaw.LawAPI.supply esc' w) q.scales

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
