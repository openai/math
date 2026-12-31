module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FloorBox

/-!
# repeated sensor comparison
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Lineup

open Measurements Epoch Filter Cuts
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

variable (X : Lab finiteKit) (P : Spool)
variable {x y : e.Clip (fun _ => X)} {a b v : ℝ}

def tapeCost (a : ℝ) (s) := Nat.card (P.index s) * a

lemma End.reel (h : End (fun _ => 1) x (fun _ => a)) :
    End norming (P.reel X x) (tapeCost P a) where
  tame := P.tame_reel X h.tame
  price s := by
    let := Fintype.ofFinite (P.index s)
    rw [← price_pull (e := (P.tape X s).symm),P.pull_reel]
    simp only [Equiv.apply_symm_apply]
    change (crowd (fun _ : P.index s => x s)).val.price.toReal = _
    rw [price_crowd (fun _ : P.index s => x s) (fun _ => h.tame.clear s), EReal.toReal_coe]
    simp [h.price, tapeCost, Nat.card_eq_fintype_card]

lemma repeated (h : Letters x y a b v) :
    Pair norming (P.reel X x) (P.reel X y) (tapeCost P a) (tapeCost P b) (P.rate*v) where
  left := h.left.reel X P
  right := h.right.reel X P
  there := by
    simpa [finsum_eq_sum_of_fintype] using! Curve.belt P.single X (fun _ => h.there)
  back := by
    simpa [finsum_eq_sum_of_fintype] using! Curve.belt P.single X (fun _ => h.back)

open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable {w : Stand L e} {k : w.film.price.Recovery}

lemma gaussian (sc : w.Scans k) (h : Letters x y a b v) :
    let r := P.emit X w k x
    let s := P.emit X w k y
    displacement r s = gaussianReal 0 (dist r s ^ 2).toNNReal :=
  sc.gauss P.single X (fun _ => h.left.tame) (fun _ => h.right.tame)
    (fun _ => h.there) (fun _ => h.back)

end Lineup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
