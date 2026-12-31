module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Foyer.Stew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Spool.LaneReel

/-!
# Calculations with lane repeats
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

open Epoch

variable (P : Spool) (X : Lab finiteKit)

lemma empty (x : ∀ i, (d.c.harp i).r.Clip (fun _ => X)) :
    Hot e _ (fun i => Spool.empty.emit X _ (j.k i) (x i)) := by
  simp only [Spool.emit_empty X (j.scans _)]
  exact e.cooks.zero _

theorem echoes (I : Type) [Finite I] {x : ∀ i, (d.c.harp i).r.Clip (fun _ => X)}
    (t : ∀ i, (d.c.harp i).r.Tame (fun _ => 1) (x i))
    (cook : Hot e _ (fun i => P.emit X _ (j.k i) (x i))) :
    Hot e _ (fun i => P.emit (Power I X) _ (j.k i) (echo I (x i))) := by
  let := Fintype.ofFinite I
  apply Hot.iso _ (fun i => P.emit_echo X (Fintype.equivFin I).symm (j.scans i) (t i))
  apply spool
  intro _
  exact cook

end Press.Foyer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
