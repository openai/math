module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Paid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.EP
public import OAI.NumberTheory.Langlands.Low.Door.Generic

/-! Gap certificates between actual cuts and year generic cuts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Timbral

open CategoryTheory.Langlands
open Display Showroom LatticeModifications

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable [GenericKit.{0}]
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

abbrev Flow (d : Place.Actual B p) (a : Band (chart p)) (m : Cabin) (A : Lab B.K) :=
  m.J → a.End → Sb (d.outpost.rep.fiber.wire A)

abbrev baton (A : Lab B.K) := (t.Demb a m) (B.rep.wire A)

abbrev DCut (A : Lab B.K) := Sb ((t.Drep a m).fiber.wire A)

variable {A : Lab B.K}

abbrev Act (A : Lab B.K) (e : ℝ) := (t.scene a m).act.Cut e (t.baton a m A)

abbrev EndWin (A : Lab B.K) (e : ℝ) := (t.scene a m).ends.Cut e (t.baton a m A)

abbrev replicate (Y : Flow d a m A) (e : ℝ) : t.Act a m A e :=
  (t.scene a m).double.stitch fun j => genRed e (Y j.1 (a.trim j.2))

abbrev present (Y : Flow d a m A) (e : ℝ) (z : a.Ends m.J) : t.EndWin a m A e :=
  (t.scene a m).single.stitch fun j => genRed e (Y j (z j))

abbrev OpenCut (X : t.DCut a m A) : Prop :=
  (t.scene a m).act.door.GenOn (X:=t.baton a m A) X

abbrev washer {t : Timbral d} (h : t.Valid) (z : a.Ends m.J) :=
  (t.scene a m).ep ((h.valid a).holds _) z

abbrev rinse {t : Timbral d} (h : t.Valid)
    (z : a.Ends m.J) {e : ℝ} (he : 0 < e) (q : t.Act a m A e) : t.EndWin a m A e :=
  (washer a m h z).wash he q

structure Reply (Y : Flow d a m A) (cost : ℝ) (X : t.DCut a m A) : Prop where
  on : t.OpenCut a m X
  ep (e) (he : 0 < e) (z) (h : t.Valid) :
    gap (t.present a m Y e z) (rinse a m h z he (genRed e X)) ≤ e * cost
  ambient (e) (he : 0 < e) :
    gap (t.replicate a m Y e) (genRed e X) ≤ e * cost

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
