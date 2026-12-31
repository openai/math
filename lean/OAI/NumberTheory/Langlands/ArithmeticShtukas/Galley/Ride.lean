module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aye
public import OAI.NumberTheory.Langlands.DG.Graph.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic

/-!
# Dressing versus spectator actions
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

abbrev Bow.ride (z : Bow x) (F) (L) : (z.seeds F L).Carriage x.Spool :=
  Hedge.Open.carriage _ (show (z.hedge F L).Open from rfl)

namespace Winch

abbrev dress (P : x.Spool) : Winch z F L L :=
  lay (Wind.id L) P

namespace Tight

variable [Db.Law] [PrismLaw] [PricingAPI] [InkLaw] [U.CI] [S.Pulls] [SealLaw]

theorem dress_iso
    (p : Performance A.D x.Spool)
    (q : A.sec.Revel Bench.Thread.wt p)
    (r : (z.ride F L).Rides A.gen.trace p.action)
    (P : x.Spool) (h : (dress P).Tight A A)
    (hp : 0 < Bench.Thread.wt P) :
    Nonempty (p.actor P ≅ (dress P).send A A) := by
  have d : 0 < (dress (z := z) (F := F) (L := L) P).weight :=
    lt_of_lt_of_eq hp (x.rank P).symm
  obtain ⟨j, m, -⟩ := r
  obtain ⟨i, -⟩ := h.compare d (f := p.actor P) (fun _ e =>
    Price.Factor.mk_shows (q.factor P e) hp)
    (fun v X => (j (z.name F L ⟨v, X⟩) P).untri)
    (by
      intro u v X Y f
      have a := m (z.write F L f) P
      rw [p.actor_map] at a
      exact a)
  exact ⟨i⟩

end Tight
end Winch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
