module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.MatchSlip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage.Baton

/-! Kit receipts; cost hereafter is relative. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands

open Display Showroom LatticeModifications Filter
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable [GenericKit.{0}]
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

abbrev FRep (d : Place.Actual B p) := d.R.castRep B d.emb
abbrev inks := (t.Drep a m).fiber.sub

variable {A A' : Lab B.K}

def Coupon (x : Flow d a m A) (size ratio : ℝ) (u : t.DCut a m A) : Prop :=
  t.Slip a m (X := t.baton a m A) x size (ratio * size) u

lemma coupon_unit : t.Coupon a m (fun _ _ => (FRep d).sub.unit) 1 0 (t.inks a m).unit := by
  have hx : rk (t.inks a m).unit = 1 := (t.scene a m).act.rk_unit B (t.Demb a m)
  have hy : rk (FRep d).sub.unit = 1 := d.R.rk_unit B d.emb
  unfold inks at *
  rw [KitRep.sub_unit] at hx hy
  simp only [KitRep.sub_unit,Coupon,zero_mul]
  refine ⟨Low.Door.genOn_top _ _,hx,.of_forall fun _ _ => hy,?_,?_⟩
  · intro e he z h
    rw [genRed_top,Low.Door.Wash.top,mul_zero]
    exact gap_nonpos.mpr le_top
  · intro e he
    rw [genRed_top,mul_zero]
    exact gap_nonpos.mpr le_top

lemma note_pass (A A' : Lab B.K) (j : m.J) :
    (passT d.A m.V j).iso (Stage.note B (t.Demb a m) A A') = Stage.note B d.emb A A' := by
  apply IsoA.ext
  exact congrArg (· ≫ₐ _) (Mor.aid_seq _)

namespace Coupon

variable {t a m} {x : Flow d a m A} {y : Flow d a m A'}
variable {u : t.DCut a m A} {v : t.DCut a m A'} {r s c c' : ℝ}

lemma mul (hx : t.Coupon a m x r c u) (hy : t.Coupon a m y s c' v) :
    t.Coupon a m (fun j z => (FRep d).sub.mul (x j z) (y j z)) (r*s) (c+c')
      ((t.inks a m).mul u v) := by
  have h : (t.inks a m).mul u v = _ := (t.scene a m).act.mul B (t.Demb a m) u v
  rw [Coupon,h,show (c+c')*(r*s) = s*(c*r) + r*(c'*s) by ring]
  refine Slip.change _ (Slip.pair hx hy) ?_
  intro j z
  rw [note_pass]
  exact d.R.mul B d.emb (x j z) (y j z)

lemma act (hx : t.Coupon a m x r c u) (g : Lab.Gate A A') :
    t.Coupon a m (fun j z => (FRep d).sub.act g (x j z)) r c ((t.inks a m).act g u) :=
  Slip.change ((t.Demb a m).iso (B.rep.gate g)) hx fun _ _ => rfl

lemma reply (hx : t.Coupon a m x r c u) :
    t.Reply a m x (c*r) u :=
  ⟨Slip.on hx,Slip.ep hx,Slip.ambient hx⟩

end Coupon
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
