module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Foyer.Stew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Ready.PressSound

/-!
# Heat calculated from raw heats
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

def Burns : Prop :=
  ∀ (S : Floor) (t : ℝ), 0 ≤ t →
    Hot e (j.R.sensorRow S) (fun i =>
      ((d.c.harp i).stand _).mark (j.k i) S ((d.c.harp i).r.heat t))

variable [VerticalSystem] [TestAPI]

lemma flame (fuel : j.Burns e) (S : Bank n)
    {t : Drawer n.factorial → ℝ} (ht : 0 ≤ t) :
    Hot (j.pan rd e n) ((d.L n).sensorRow S) (fun i =>
      (d.w n i).mark (d.k n i) S ((d.c.harp i).r.oven S t)) := by
  apply mark
  let π := (Fintype.equivFin (Drawer n.factorial)).symm
  apply Hot.iso (j.R.sensorMap (tyer S π)) (fun i =>
    unfold_mark S (j.scans i) π (fun a => (d.c.harp i).r.heat (t a))
      (fun a => (d.c.harp i).r.heat_tame (S.dec.ok a) (ht a)))
  apply spool
  intro a
  exact fuel _ _ (ht _)


theorem pan_heat (fuel : j.Burns e) (M : ℝ) (A : Row (d.L n).cat) :
    Hot (j.pan rd e n) A (fun i => d.heat n i M A) := by
  let g : ((d.L n).inclR.row A.lBase * (d.L n).sensorRow A.lLab).Iso A :=
    Row.lIso _ A (.lUnit _) (.mulOne A.lBase)
  apply Hot.iso g.symm (fun i => (d.heat n i M).act _)
  simp only [LMS.Section.mul]
  apply (j.pan rd e n).cooks.mul
  · have h i : d.heat n i M ((d.L n).inclR.row A.lBase) = 0 :=
      (rd.sound {p}).heat_old ⟨p,by simp⟩ n i M A.lBase
    simp only [h]
    exact (j.pan rd e n).cooks.zero _
  · simp only [rd.oven]
    exact j.flame rd e n fuel _ (reds_nonneg (le_max_right ..))

end Press.Foyer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
