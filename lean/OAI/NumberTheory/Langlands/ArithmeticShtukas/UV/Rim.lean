module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Prism.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Color

/-!
# Reaching Tint on the rim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector _root_.Filter
open scoped Ac
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}

variable (s : Shadow u p p') (t : Shadow u q q') (h : P.Plugged)
local notation "bill" => ballot x.U x.v.lamp
local notation "pay" => ballot y.U y.v.lamp

def spur (X : Sides x.v.lamp p) : Sides x.v.lamp s.core :=
  fun i => (x.v.map s.go i).push (X i)

def rim (w : Holds x p) : Prism (meal x.U x.v.lamp p) (meal y.U y.v.lamp p') :=
  Prism.paints (s.compare h w)
    h.flash.left_scales zero_lt_one (Flash.right_scales _ _)


lemma ballot_spur (w : Holds x p) (X : Sides x.v.lamp p) :
    bill s.core (spur s X) = (s.iso w).hom.push (bill p X) :=
  (Heart.plan x.U x.H).totalSub_push _ _ w (s.core_holds w) (x.v.map s.go) X

lemma rim_spur (w : Holds x p) {X : Sides x.v.lamp p} {X' : Sides y.v.lamp p'}
    (ht : s.strip.Tints (spur s X) X') :
    (rim s h w).sees (bill p X) (pay p' X') := by
  let e := (s.strip.place h).total (s.core_holds w)
  have hp : e.hom.push (h.flash.left.sub (bill s.core (spur s X))) =
      (Flash.right b y.H).sub (pay p' X') :=
    (ht.tint h).total (s.core_holds w)
      ((Heart.plan x.U x.H).totalSub_hom _ _ _)
      ((Heart.plan y.U y.H).totalSub_hom _ _ _)
  rw [ballot_spur s w, h.flash.left_scales.exact.sub_push, ← Mor.seq_push] at hp
  exact hp


lemma rim_spur_congr (w : Holds x p) {X : Sides x.v.lamp p}
    {Y : Sides x.v.lamp s.core} {X' : Sides y.v.lamp p'}
    (hy : ∀ᶠ i in x.U.f, spur s X i = Y i)
    (ht : s.strip.Tints Y X') :
    (rim s h w).sees (bill p X) (pay p' X') := by
  apply rim_spur
  filter_upwards [hy, ht] with i hi hx
  rw [hi]
  exact hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
