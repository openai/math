module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Lane.Split
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Workspace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Stroke

/-!
# Prize stroke

Surface-level reaches properties; exterior extension below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open Galley

open Laureate
variable {S : Store} (r : S.Routes)

private lemma route_apart {f g : ℕ ↪ ℕ} (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (S.act (r.route f) ⊤) (S.act (r.route g) ⊤) := by
  rw [r.act_top, r.act_top]
  exact r.disjoint h

lemma route_halves :
    Disjoint (S.act (r.route (Lane.turn Lane.L)) ⊤)
      (S.act (r.route (Lane.turn Lane.R)) ⊤) :=
  route_apart r (Lane.turn_disjoint Lane.halves)

def stroke : Stroke S where
  l := Lane.L
  r := Lane.R
  apart := Lane.halves
  t := ⟨_,_,route_halves r⟩

lemma left_squeeze : (stroke r).Left (squeeze r) :=
  let ⟨k,e⟩ := Lane.lf
  ⟨r.route k, by
    change r.route Lane.M = r.route (Lane.turn Lane.L) * _
    rw [← r.trans, e]⟩

lemma left_boost : (stroke r).Left (boost r) := by
  obtain ⟨k,e⟩ := left_squeeze r
  exact ⟨k * squeeze r, by rw [boost_eq, ← mul_assoc, ← e]⟩

lemma reaches : (stroke r).Reaches (squeeze r) := by
  obtain ⟨h,e,d⟩ := Lane.reach
  refine ⟨r.route h, ?_, ?_⟩
  · change _ * r.route Lane.M = r.route Lane.M * r.route (Lane.turn Lane.R)
    rw [← r.trans, ← r.trans, e]


  · change Disjoint (S.act (r.route Lane.M * r.route (Lane.turn Lane.L)) ⊤) _
    rw [← r.trans]
    exact route_apart r d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
