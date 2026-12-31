module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Plaza
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Fold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.API
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Passport

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! The recovered static charts at permitted levels. -/

open WireSys ArithmeticIntersections FundamentalCurve
open scoped Ac

variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D B.R.N.op}
  {J : Type} [Finite J] {I : Type} {U : UFrame I}
  (world : Suit k (T.prod J).op)
  (spot : Suit k T.unary.op)
  (fold : Hall.Fold T J)
  {L : T.Lock} (level : Suit k (L.prod J).op)
  (z : I → J → T.Z)

@[expose] def flight : Chart I level.slot spot.slot :=
  fun i => level.specialize spot (fold.fly L (z i)).op

variable {world spot level z}
  {q : Session U spot.w spot.scale}
  {j : WireSquare world.m.wire (spot.m.diagonal U)}
  (w : Retrolaw.PlacesV world.m spot.m z j)

include w in
theorem land [T.ProductLaws] (p : Plaza world spot q j)
    (a : level.Stair world (L.prodSub J).incl.op) :
    Nonempty (Bridge q (a.gate.seq p.gate) (flight spot fold level z)) := by
  apply p.bridge
  intro X u
  exact passport w L (fun i => fold.fly L (z i))
    (fun i r _ x => fold.fly_places L (z i) r x) u

variable [B.Valid] [T.Valid] [T.ProductLaws] [Retrolaw.LawAPI]
  [HasWireExtensions.{0}] [Reamp.{0}] [Stock.StepLaw]
  (world spot level)

include world in
theorem flight_moves (esc : T.Escapes z U.f) :
    (flight spot fold level z).Moves U ∧
      ∀ f, ∃ f', ClearsOne U (flight spot fold level z) f f' := by
  obtain ⟨d,r⟩ := Retrolaw.LawAPI.exists_placesV world.m spot.m esc
  obtain ⟨a⟩ := level.stair world (L.prodSub J).incl.op
  obtain ⟨u⟩ := Stock.StepLaw.exists_step U (fun _ => spot.w) (fun _ => spot.scale)
  obtain ⟨p⟩ := plaza world spot u d
  obtain ⟨b⟩ := land fold r p a
  exact ⟨b.moves (fun n => Gate.Moves.seq (a.moves n) (p.moves n)), b.lift⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
