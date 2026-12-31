module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Office
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Signal

/-! # P5 placement office of a booking -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Clearance Latitude Regional WireSys

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {g : Config F} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {W : Pallas g} {X : I → WireSys W.bg.N}

namespace Booking
variable (z : Booking W X U V)

def office : Office X z.o z.l z.a U V where
  t := z.t
  q := g.clock.vol z.δ
  run := z.run
  b := z.b
  T := z.T
  p := z.p

end Booking
namespace Signal

variable (z : Signal W)

lemma visit_opens (U : UFrame I) (e : ∀ i, (X i).Emb z.o.sys) (T : I → z.Track) :
    (z.visit U e T).office.Opens where
  live := z.visit_live ..
  works := .of_forall fun _ => Mission.valid_stationary ..

end Signal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
