module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup.LineupReel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.ScanPrice

/-!
# The F raw conclusion in one step
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Lineup

open Measurements Epoch Filter Cuts
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable {w : Stand L e} {k : w.film.price.Recovery}

variable (w k) (S : Floor)
local notation "A" => L.sensorRow S

structure Settle (x : e.Clip S.flat) (a : ℕ → ℝ) : Prop where
  slate : (w.scan A x).strip = w.slate A x
  rebate : ∀ s, Stand.rebate x s = -(a s)/2
  zero : rk (w.mark k S x) = 0

structure Seam (x y : e.Clip S.flat) (a b : ℕ → ℝ) (v : ℝ) : Prop where
  left : Settle w k S x a
  right : Settle w k S y b
  price (J : ℝ) (hJ : 0 < J) :
    (w.scan A x).strip.val (aid _) (w.scan A y).strip J = ↑(v/(2*J))
  dist : dist (w.mark k S x) (w.mark k S y) ^ 2 = v

variable {w k} {x y : e.Clip S.flat} {a b : ℕ → ℝ} {v : ℝ}
variable (ok : w.Valid) (sc : w.Scans k)
include ok sc

lemma End.settle (h : End norming x a) : Settle w k S x a where
  slate := ok.scan A h.tame
  rebate s := by rw [Stand.rebate,h.price]
  zero := sc.rank A h.tame

theorem Pair.seam (h : Pair norming x y a b v) : Seam w k S x y a b v where
  left := h.left.settle S ok sc
  right := h.right.settle S ok sc
  dist := sc.dist_sq A h.left.tame h.right.tame h.there
  price J hJ := by
    have dim : (A).dim = 1 := Row.dim_one (C := C)
    rw [ok.scan A h.left.tame,ok.scan A h.right.tame,ok.curve A h.there hJ,
      dim, Real.log_one, mul_zero, zero_add]

theorem letters (X : Lab finiteKit) (P : Spool)
    {x y : e.Clip (fun _ => X)} {a b : ℝ} (h : Letters x y a b v) :
    Seam w k (P.roll X) (P.reel X x) (P.reel X y) (tapeCost P a) (tapeCost P b) (P.rate*v) ∧
      displacement (P.emit X w k x) (P.emit X w k y) = gaussianReal 0 (P.rate*v).toNNReal := by
  have seam := (repeated X P h).seam (P.roll X) ok sc
  exact ⟨seam, by rw [← seam.dist]; exact gaussian X P sc h⟩

end Lineup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
