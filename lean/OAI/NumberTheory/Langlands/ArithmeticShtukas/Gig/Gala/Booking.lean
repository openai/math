module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Enrollment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Concert
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Billboard
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Groove
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Done.Enclosed

/-!
# Booking through beat claims
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

set_option autoImplicit false

open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Cuisine Tide Stereo
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S} {P : Seat W X U}
  {O : Office (fun _ => X) (W.o p e) l a U V}
  {w : J → ℝ} {u : Tune l a}

theorem Gala.enroll (g : Gala W D)
    (hosts : P.Hosts O w) (hp : S.Strong p) (q : O.q = 1)
    (r : ∀ i, (P.years i).bench.S.Routes)
    {z : Mountain.Roll S P.years U P.m}
    (claim : ∀ j, 0 < j → ∃ fee, P.Patron O D u j fee ∧ P.claim O u j fee (z j)) :
    (P.ep O w).Enrollment D (hut W l (g.pol hp e)) u
      ⟨P.years, P.buttons, r⟩ (P.journey O w) ⊤ P.A ⟨P.deck,P.m⟩ z := by
  obtain ⟨_,k,c⟩ := claim 1 one_pos
  have air := hosts.onAir k.cred
  have unit (f) : slotScale O.q f = 1 := by rw [q,slotScale_one]
  refine ⟨air, Episode.era air hosts.performance.finale (unit _) (unit _) (unit _),
    ?_, c.ready, ?_, ?_⟩
  · intro j h
    obtain ⟨_,k,c⟩ := claim j h
    exact g.whole hosts k c
  · intro j h
    obtain ⟨_,_,c⟩ := claim j h
    exact c.active
  · intro j h n u air _ play
    obtain ⟨_,k,c⟩ := claim j h
    exact ⟨hosts.performance.done.enclosed _ _, fun _ =>
      g.cross hosts k c ⟨u.ok, air.links⟩ play⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
