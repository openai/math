module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch
public import OAI.NumberTheory.Langlands.Routes
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker

/-!
# Permanent workspace schedules

Use the globally chosen routes to instantiate kits at any point.
Everything is pointwise, specializing literally through sampling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Supply PIT Emission Cache Filter Stereo

namespace Room
variable {S : Store} (R : S.Routes) {a b : Room}

lemma eval_place (a : Room) : a.eval R.place = R.place a.lanes :=
  a.eval_eq _ R.union

lemma bank (h : a.lanes.Infinite) : S.Bank (a.eval R.place) :=
  by rw [eval_place]; exact R.bank h.nonempty

lemma disjoint (h : Disjoint a.lanes b.lanes) : Disjoint (a.eval R.place) (b.eval R.place) :=
  by simp only [eval_place]; exact R.disjoint h

lemma le (h : a.lanes ⊆ b.lanes) : a.eval R.place ≤ b.eval R.place :=
  by simp only [eval_place]; exact R.mono h

end Room

lemma Kit.Fits.valid {S : Store} {k : Kit} (h : k.Fits) (R : S.Routes) :
    (k.layout R.place).Valid :=
  ⟨⟨Room.bank R h.seed, Room.bank R h.test, Room.disjoint R h.disjoint, by
      change S.Bank (k.seed.eval R.place ⊔ k.test.eval R.place)ᶜ
      simpa only [Room.eval_place, R.compl, R.union] using R.bank h.room⟩,
    h.rolesSeed, h.rolesTest, h.roles_disjoint, h.roles_room⟩

lemma Knapsack.Fits.twin {S : Store} {k : Knapsack} (h : k.Fits) (R : S.Routes) :
    TwinRoom (k.X.layout R.place) (k.Y.layout R.place)
      (k.gap.eval R.place) (k.gapX.eval R.place) :=
  ⟨h.x.valid _, h.y.valid _, Room.bank R h.gap, Room.bank R h.gapX,
    Room.le R h.seed_le, Room.le R h.test_le, Room.le R h.gap_le, Room.le R h.gapX_le,
    Room.disjoint R h.seed_gap, Room.disjoint R h.test_gap,
    Room.disjoint R h.seed_gapX, Room.disjoint R h.test_gapX, Room.disjoint R h.disjoint⟩

variable {I : Type}

/-- The mobile years on an itinerary. Can be used with any frame. -/
structure Crew (K : Ac.{0}) [Tensor K] (S : Theme I) where
  years : Years K S
  p : years.Buttons
  streets : ∀ i, (years i).bench.S.Routes

variable {K : Ac.{0}} [Tensor K] {S : Theme I}

abbrev Room.place (r : Room) (c : Crew K S) (i : I) :=
  r.eval (c.streets i).place

abbrev Kit.layouts (k : Kit) (c : Crew K S) : c.years.Layouts :=
  fun i => k.layout (c.streets i).place

abbrev Kit.years (k : Kit) (c : Crew K S) :=
  c.years.resize (k.layouts c)

namespace Knapsack

abbrev cfg (k : Knapsack) (c : Crew K S) : Config c.years :=
  ⟨k.X.layouts c, k.Y.layouts c, k.gap.place c, k.gapX.place c⟩

abbrev perch (k : Knapsack) (c : Crew K S) (U : UFrame I) (t : Twin) (m : S.Records) :=
  (k.cfg c).atPair U t.fx t.fy m

lemma Fits.cfg {k : Knapsack} (h : k.Fits) {c : Crew K S} {U : UFrame I} :
    (k.cfg c).Valid U :=
  Eventually.of_forall fun i => h.twin (c.streets i)

example (k : Knapsack) (c : Crew K S) :
    (k.next.X.years c) = (k.cfg c).ez := rfl

end Knapsack

/-- Crew after specialization. Knapsack config is the pointwise pull. -/
abbrev Crew.pull (c : Crew K S) {J : Type} (f : J → I) : Crew K (S.pull f) where
  years := c.years.pull f
  p j := c.p (f j)
  streets j := c.streets (f j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
