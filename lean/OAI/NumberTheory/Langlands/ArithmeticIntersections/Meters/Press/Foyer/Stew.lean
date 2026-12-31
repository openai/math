module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Skillet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorDisplay

/-!
# Old points and sensor marks pulled from raw calculations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter
open scoped Ac SG PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable [HaveSys] {p : Nat.Primes}

namespace Press.Foyer

open Tiny

variable {d : Press B} (j : d.Foyer) (rd : d.Ready)
variable (e : Dish (fun i : d.c.Sky p => (j.k i).S))
variable (n : ℕ)

open Floor Harp

theorem mark (S : Bank n) (x : ∀ i : d.c.Sky p, (d.c.harp i).r.Clip S.flat)
    (h : Hot e (j.R.sensorRow (lot S)) (fun i =>
      ((d.c.harp i).stand _).mark (j.k i) (lot S) (x i))) :
    Hot (j.pan rd e n) ((d.L n).sensorRow S) (fun i =>
      (d.w n i).mark (d.k n i) S (x i)) := by
  apply j.pan_hot rd e n _ (fun k i => (d.w n i).mark (k i) S (x i))
  simp only [cases, Floor.mark]
  exact h

theorem spread {A : Row B.R.Bs} (x : (B.prime p).Lat A.asB.bdl)
    (h : Hot e (j.R.inclR.row A) (fun i =>
      (d.c.harp i).spread _ (j.k i) x.pt)) :
    Hot (j.pan rd e n) ((d.L n).inclR.row A) (fun i =>
      (d.c.harp i).spread _ (d.k n i) x.pt) := by
  apply j.pan_hot rd e n _ (fun k i => (d.c.harp i).spread _ (k i) x.pt)
  have t : (fun i => (d.c.harp i).spread _ (j.cases rd n i) x.pt) =
      fun i => (d.c.harp i).spread _ (j.k i) x.pt := funext fun i => by
    rw [spread_pt,spread_pt]
    exact congrArg (j.k i).map (lower_frame _ (rd.results n i) (j.res i) _)
  rw [t]; exact h


lemma spool {l} (X : Fin l → Floor) (y : ∀ a i, (j.k i).S (j.R.sensorRow (X a)))
    (h : ∀ a, Hot e _ (y a)) :
    Hot e _ (fun i => spoolUp (j.k i).S X (fun a => y a i)) := by
  induction l with
  | zero => exact e.cooks.zero _
  | succ l ih =>
    exact e.cooks.act (e.cooks.mul (h 0)
      (ih (X ∘ Fin.succ) (fun a => y a.succ) (fun a => h a.succ))) _

end Press.Foyer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
