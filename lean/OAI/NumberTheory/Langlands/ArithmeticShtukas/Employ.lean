module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Pad seats on and above a spark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L]
variable {G : GGov g L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev Spark.office (p : Spark g) (A : Face) (I : Type) : Ramp g.clock I :=
  ⟨A, fun _ => p.colors⟩

variable {p : Spark g} {A : Face} {s : Stage g.d.N}

lemma Spark.Short.office (hp : p.Short) (le : p.face ⊆ A)
    (U : UFrame I) (s : Stage g.d.N) :
    (g.district s I).Eligible U (p.office A I) :=
  ⟨p.nonempty.mono le, fun c _ => hp.packet U s c⟩

namespace Gov

abbrev seat (G : GGov g L) (p : Spark g) (A : Face) (t : Tempo U) : G.Pad U :=
  ⟨A,t,0,(G.workPatch p A).button ({⟨t,A,0⟩} : Deck U).tray⟩

lemma employ (hc : G.bureau.GCharter s) (hp : p.Short)
    (le : p.face ⊆ A) {t : Tempo U} (ht : t.Valid) :
    G.Works p A (G.seat p A t) := by
  let d : Deck U := {⟨t,A,0⟩}
  have hu : d.Under A := by
    refine ⟨Deck.valid_singleton _ ht, Finset.singleton_nonempty _, ?_, ?_⟩
    · simp only [d, Finset.mem_singleton, forall_eq]
      exact p.nonempty.mono le
    · simp only [d, Finset.mem_singleton, forall_eq]
      exact le_rfl
  have h := (hc.settled U).can (hp.office le U s) hu
  exact Theme.Patch.fits (i := G.seat p A t) (β := ⊤) ⟨le,le_rfl⟩ ht
    (Theme.Patch.ok_button hu.valid h)

lemma Works.expand {i : G.Pad U} (hi : G.Works p A i)
    (hc : G.bureau.GCharter s) (hp : p.Short) {A' : Face} (le : A ⊆ A') :
    G.Works p A' i := by
  have sub : p.face ⊆ A := hi.pal.1.trans hi.pal.2
  have hu : ({i.card} : Deck U).Under A := by
    refine ⟨hi.valid, Finset.singleton_nonempty _, ?_, ?_⟩
    · simp only [Finset.mem_singleton, forall_eq]
      exact p.nonempty.mono hi.pal.1
    · simp only [Finset.mem_singleton, forall_eq]
      exact hi.pal.2
  have h := ((hc.settled U).ext (hp.office sub U s) (hp.office (sub.trans le) U s)
    ⟨le,.of_forall fun _ _ _ => rfl⟩ hu).mp hi.works
  exact Theme.Patch.fits (β := ⊤) ⟨hi.pal.1,hi.pal.2.trans le⟩ hi.in_time h

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
