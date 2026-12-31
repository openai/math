module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Foyer.Stew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Foyer.Broth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Panel.FloorPortrait

/-!
# Points on repeated columns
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

open Floor Drawer
variable (P : Panel n.factorial)
variable {C : Drawer n.factorial → Spool} (h : P.Layout C)
include h

theorem strip (X : Lab finiteKit)
    (x : Drawer n.factorial → ∀ i, (d.c.harp i).r.Clip (fun _ => X))
    (t : ∀ a i, (d.c.harp i).r.Tame (fun _ => 1) (x a i))
    (cook : ∀ a, Hot e _ (fun i => (C a).emit X _ (j.k i) (x a i))) :
    Hot (j.pan rd e n) _ (fun i => (d.w n i).mark (d.k n i) _ (P.strip X (fun a => x a i))) := by
  apply j.pan_hot rd e n _ (fun k i => (d.w n i).mark (k i) _ (P.strip X (fun a => x a i)))
  let π := (Fintype.equivFin (Drawer n.factorial)).symm
  apply Hot.iso _ (fun i =>
    P.unpack_drawer (w := d.w n i) j.R (rd.lawful n i) (rd.results n i)
      (j.lawful i) (j.res i) (j.k i) (j.scans i) h π X (fun a => x a i) (fun a => t a i))
  apply spool
  intro a
  exact cook _

open Digit
variable [VerticalSystem] [PacketAPI] [PeriodAPI] [Digit.RowAPI]

theorem display (gust : Air.Updraft) (cook : Semiplump e) (taste : ∀ a, j.Tang e (C a))
    (D : ALab finiteKit) [PPower p D] {m : ℝ} {U : DShell p D}
    (hU : Stony (Digit.delta (P.factor * m) U)) :
    Hot (j.pan rd e n) _ (fun i => (d.w n i).display P (d.k n i) m D U) := by
  apply j.pan_hot rd e n _ (fun k i => (d.w n i).display P (k i) m D U)
  let π := (Fintype.equivFin (Drawer n.factorial)).symm
  apply Hot.iso _ (fun i =>
    P.unpack_rescaled (w := d.w n i) j.R (rd.lawful n i) (rd.results n i)
      (j.lawful i) (j.res i) (j.k i) (j.scans i) h π D hU)
  apply spool
  intro a
  apply j.broth e gust cook _ (taste _)
  rw [← P.mul_exp, ← rescale_delta]
  obtain ⟨b,hb,f⟩ := hU.bounded
  exact ⟨hU.shell.rescale _, _, mul_nonneg (Real.exp_pos (P.t (π a))).le hb,
    by simpa only [mul_zero] using f.rescale (P.t (π a))⟩

end Press.Foyer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
