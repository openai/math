module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Retreat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
# Annual sampling baskets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

/-- Long campaign and its year's absolute campaign. -/
structure Basket (g : Config F) (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [Evaluators K] (I : Type) where
  plan : LongPlan g K I
  basket : I → AbsPlan g K

namespace Basket

structure Good (B : Basket g K I) (U : UFrame I) : Prop where
  plan : B.plan.OK U
  basket : ∀ᶠ i in U.f, (B.basket i).OK
  meets (i) : (B.basket i).acre.DropsTo (B.plan.acre i)

/-- Retreat to another basket. -/
structure Retreat (B C : Basket g K I) : Prop where
  plan : County.Retreat (.long B.plan) (.long C.plan)
  basket (i) {J : Type} :
    County.Retreat (I := J) (.absolute (B.basket i)) (.absolute (C.basket i))

end Basket

namespace Lander

/-- The path's endpoint campaign. -/
def pack (x y : Lander g K s I) (v : I → Vista g K) : Basket g K I :=
  ⟨x.remote y v, x.host y v⟩

/-- The lighter campaign used for travel comparing paths. -/
def light (y : Lander g K s I) (v : I → Vista g K) : Basket g K I :=
  ⟨⟨fun i => (v i).r, [y.visit]⟩, fun i => ⟨v i, [y.stop i]⟩⟩

variable {x y : Lander g K s I} {v : I → Vista g K}

lemma unload : (x.pack y v).Retreat (y.light v) where
  plan := .lng rfl ((List.Sublist.refl _).cons _) (List.cons_ne_nil _ _)
  basket _ := .ab rfl ((List.Sublist.refl _).cons _)

lemma Parks.pack (h : x.Parks y U v) : (x.pack y v).Good U where
  plan := h.remote_ok
  basket := h.host_ok
  meets _ := ⟨rfl, List.subset_cons_of_subset _ (List.Subset.refl _)⟩

lemma Parks.light (h : x.Parks y U v) : (y.light v).Good U where
  plan := unload.plan.ok h.pack.plan
  basket := h.pack.basket.mono fun _ p => (unload.basket _ (J := I)).ok (U := U) p
  meets _ := ⟨rfl, List.subset_cons_of_subset _ (List.Subset.refl _)⟩

end Lander
end OAI.NumberTheory.Langlands.ArithmeticShtukas
