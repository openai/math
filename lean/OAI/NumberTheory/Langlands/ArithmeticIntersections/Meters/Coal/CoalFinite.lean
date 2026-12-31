module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup.LineupSeam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal

/-!
# Even the finite heat identity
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

variable [Nontrivial N] [VerticalSystem] [TestAPI]
variable (ok : w.Valid)
include ok
variable (S : Floor)
local notation "A" => L.sensorRow S

open Patchwork

lemma finite_price {x y} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {J} (hJ : 0 < J) (s) :
    normalized (scale s) (Film.charge A J s)
      ((w.scan A (e.heat x)).strip.raw (aid _) (w.scan A (e.heat y)).strip J s) =
    ((log (Nat.card (S.flat s)) / (2*scale s) *
        (√(height J s ^ 2 + (x-y)^2) - height J s) : ℝ) : EReal) := by
  have t := tape e S hx hy
  have hp := height_pos hJ s
  have dim : (A).dim = 1 := Row.dim_one (C := C)
  rw [ok.scan _ t.left.tame, ok.scan _ t.right.tame, ok.normalized A hJ
    (t.there.link s _ hp), dim, Real.log_one, mul_zero, zero_add]
  change (((bill (e.c s) (height J s)
    ((e.heat x : e.Clip S.flat) s) ((e.heat y : e.Clip S.flat) s)) / _ / _ : ℝ) : EReal) = _
  rw [bill,heat,heat,price_fire_pair _ _ hx hy hp.le,price_fire _ _ hx,price_fire _ _ hy]
  simp only [EReal.toReal_coe, Perimeter.span, height, norming]
  have := scale_pos s
  congr 1
  field_simp
  ring

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
