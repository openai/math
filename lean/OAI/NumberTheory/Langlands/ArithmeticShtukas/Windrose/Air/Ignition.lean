module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Broker.Airborne
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Broker.Tumble
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Broker.Checkin
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EchoDuel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Clears

/-!
# Launch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

namespace Broker

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


variable [CoreLaw] [Illum.MotionLaw]

variable [GeneralizedBooleanAlgebra M] {br : A.Broker b a M}
    {Yf : A.Feed Y} {Xf : A.Feed X} {Ω : M}
    (k : br.Boarding Yf Xf s Ω)
include k

lemma propelled {u : br.Sextant} (h : u.Accredits) :
    u.Propels e := by
  obtain ⟨_,_,wind⟩ := wind k
  intro t w w' z z' r r' P P' left right x le le' step
  obtain ⟨lx,ly⟩ := lifts wind left.land right.land right.top le right.le x
    ⟨right.under,right.covers,right.tempo,right.ok⟩ step
  exact reeled e k.drift.inert (h.clear left) (h.clear right) lx ly
    ⟨(Coord.xy_mono le).1,
      by
        change Face.slots (w.lhs ∪ w.rhs) = Face.slots (w'.lhs ∪ w'.rhs)
        rw [Coord.slots_union,Coord.slots_union,lx.slots,ly.slots],
      lx.aug.enlarges⟩
    (h.moves left right le le' step.sub step.agree)

lemma endurance (h : br.Accredits) : br.Stamina e := by
  obtain ⟨u,v⟩ := h.sextant
  exact ⟨h.stocked,fun _ l lo => Fare.cofinal l _ lo,u,v.toOffers,propelled k v⟩

end Broker

set_option backward.isDefEq.lazyProjDelta false in
theorem ignition [CoreLaw] [Illum.MotionLaw] [Auctioneer] [Theme.GrowLaw] : HeroLaw where
  launch k h := by
    refine ⟨Broker.spool k,fun e => ?_⟩
    have ride := Broker.endurance (e := e) k h
    refine Broker.airborne k ride ?_ (echoLatch _ k.drift.inert) (echoDuel _) ?_
    · obtain ⟨_,_,_,_,u,l,_⟩ := Broker.can_call k ride (lot_base _ _ k.valid)
      exact (Broker.checkin h k.drift u l le_rfl le_rfl).closed
    · exact fun _ _ _ _ u l _ _ x y => (Broker.checkin h k.drift u l x y).valid

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
