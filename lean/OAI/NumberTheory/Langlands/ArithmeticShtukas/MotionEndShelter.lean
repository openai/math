module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SparkPlan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Retreat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
A long campaign with absolute host campaigns at each year.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace LongPlan

def plan (p : LongPlan g K I) (v : I → Vista g K) (i : I) : AbsPlan g K :=
  ⟨v i, (p.acre i).visits⟩

structure Shelter (p : LongPlan g K I) (U : UFrame I) (v : I → Vista g K) : Prop where
  ok : p.OK U
  ref : ∀ i, p.r i = (v i).r
  abs : ∀ᶠ i in U.f, (p.plan v i).OK

structure Rotates (p : LongPlan g K I) (U : UFrame I) (v : I → Vista g K)
    (d : I → g.d.Leg → ℝ) : Prop where
  spin {b : Spark g} : b.Short → (b.spin U d).Pal b.slot (p.Color U)
  turn {b : Spark g} : b.Short → ∀ᶠ i in U.f, (b.atTurn (d i)).All (p.plan v i).Fits

variable {p q : LongPlan g K I} {v : I → Vista g K} {d : I → g.d.Leg → ℝ}

lemma Shelter.drops (h : Shelter p U v) (i) :
    (p.plan v i).acre.DropsTo (p.acre i) :=
  ⟨(h.ref i).symm, List.subset_cons_of_subset _ fun _ => id⟩

structure Cuts (p q : LongPlan g K I) : Prop where
  ref : q.r = p.r
  sub : q.visits.Sublist p.visits
  ne : q.visits ≠ []

namespace Cuts

lemma lng (h : Cuts p q) : County.Retreat (.long p) (.long q) :=
  .lng h.ref h.sub h.ne

lemma abs (h : Cuts p q) (v) (i) :
    County.Retreat (I := J) (.absolute (p.plan v i)) (.absolute (q.plan v i)) :=
  .ab rfl (h.sub.map _)

lemma shelter (h : Cuts p q) (hp : Shelter p U v) :
    Shelter q U v where
  ok := h.lng.ok (U := U) hp.ok
  ref i := by rw [h.ref, hp.ref i]
  abs := hp.abs.mono fun i hi => (h.abs v i).ok (U := U) hi

lemma rotates (h : Cuts p q) (hp : Rotates p U v d) : Rotates q U v d where
  spin hb := { hp.spin hb with all := fun a ha => h.lng.color ((hp.spin hb).all a ha) }
  turn hb := (hp.turn hb).mono fun _ hi a =>
    ⟨(hi a).vista, fun v hv => (hi a).extra v ((h.sub.map _).subset hv)⟩

end Cuts

end LongPlan

namespace Lander

variable {x y : Lander g K s I} {v : I → Vista g K}

lemma Parks.shelter (h : x.Parks y U v) : (x.remote y v).Shelter U v :=
  ⟨h.remote_ok, fun _ => rfl, h.host_ok⟩

lemma Parks.rotates (h : x.Parks y U v) : (x.remote y v).Rotates U v x.lag :=
  ⟨fun hb => h.spin_remote hb, fun hb => h.atTurn_host hb⟩

def solo (x : Lander g K s I) (v : I → Vista g K) : LongPlan g K I :=
  ⟨fun i => (v i).r, [x.visit]⟩

lemma cuts_left : (x.remote y v).Cuts (x.solo v) :=
  ⟨rfl, .cons_cons _ (List.nil_sublist _), List.cons_ne_nil _ _⟩

lemma cuts_right : (x.remote y v).Cuts (y.solo v) :=
  ⟨rfl, .cons _ (.refl _), List.cons_ne_nil _ _⟩

end Lander

end OAI.NumberTheory.Langlands.ArithmeticShtukas
