module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WalkData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bands

/-!
# Scalar thin and thick leg rules

* `Wade.thin`: if a slot lives at both endpoints and imposes
  a thin edge, then on this slot the second leg equation
  is divisible by the first leg equation.
* `thick`: on any slot live at both endpoints the shift by a
  thick edge has image contained in the sum of the two leg
  images, as measured on test spaces.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}


namespace Sense

open Patch

lemma Wade.thin (w : S.Wade x y E ps) (hne : x ≠ y)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : Leg.Thin E a b c d) (k : ℕ) :
    S.pondAct x w.left (Leg.xiA p S.n (k • Leg.band a b)) ∣
      S.pondAct y w.right (Leg.xiA p S.n (k • Leg.band c d)) := by
  exact w.thin_impl hne hab hcd h k

universe u
open Limits

lemma thick (hne : x ≠ y)
    (lx : QSlot.Live S.mat [S.unet.c x] ps) (ly : QSlot.Live S.mat [S.unet.c y] ps)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {k l : ℕ} (h : Leg.Thick E a b c d k l)
    (r : Obj S.P ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
    (v : test (S.pond ps) r) :
    ∃ vx vy, (test (S.pond ps) r).shift (seamCut x y E) v =
      testNat (S.pondAct x lx (Leg.xiA p S.n (k • Leg.band a b))) r vx +
      testNat (S.pondAct y ly (Leg.xiA p S.n (l • Leg.band c d))) r vy := by
  exact thick_impl hne lx ly hab hcd h r v

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
