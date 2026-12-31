module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup.LineupReel

/-!
# Firemarks, cylinder and naturality
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Epoch Filter Cuts Lineup Real
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable {w : Stand L e} {k : w.film.price.Recovery}

def mark (w : Stand L e) (k : w.film.price.Recovery) (S : Floor) (x : ℝ) :=
  w.mark k S (e.heat x)

def stove (w : Stand L e) (k : w.film.price.Recovery) (S T : Floor) (x y : ℝ) :=
  k.S.act (L.sensorMul S T) (k.S.mul (mark w k S x) (mark w k T y))

lemma emit (w : Stand L e) (k : w.film.price.Recovery) (P : Spool) (X : Lab finiteKit) (x : ℝ) :
    P.emit X w k (e.heat x) = mark w k (P.roll X) x := by
  rw [Spool.emit,Spool.reel,belt_heat,oven]; rfl

variable (sc : w.Scans k)
include sc

lemma zero (S : Floor) : mark w k S 0 = 0 := by
  rw [mark,← blank_eq]
  exact sc.blank _

variable [VerticalSystem] [TestAPI] [Nontrivial N]

lemma stove_clip (S T : Floor) {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stove w k S T x y = w.mark k (S ⋄₉ T) (bothClip (e.heat x) (e.heat y)) :=
  sc.prod S T (pay e S hx).tame (pay e T hy).tame

theorem cylinder {x} (hx : 0 ≤ x) :
    ∃ z : k.S.Section,
      (∀ S : Floor, z (L.sensorRow S) = mark w k S x) ∧
      ∀ A : Row C, z (L.rMk A Floor.one) = 0 := by
  obtain ⟨z,h⟩ := sc.hearth _ (fun _ => hx)
  refine ⟨z,fun S => ?_,fun A => ?_⟩
  · rw [h,oven]; rfl
  rw [h,oven]
  have d := tape e Floor.one hx (le_refl _)
  have u := sc.dist_sq (L.rMk A Floor.one) d.left.tame d.right.tame d.there
  rw [← blank_eq, sc.blank,show mass Floor.one = 0 from Shelf.Decor.size_unit _, zero_mul] at u
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp u)

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
