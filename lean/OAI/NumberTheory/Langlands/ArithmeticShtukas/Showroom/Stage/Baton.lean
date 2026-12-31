module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Tabs
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.PlaceActual
public import OAI.NumberTheory.Langlands.Low.Door.GenOn
import OAI.NumberTheory.Langlands.GenericCylinder

/-! How the kit operations are realized on stage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage

open LatticeModifications
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable (B : Backdrop) {D : Cloud} [D.Central] (R : Stage D)
variable (E : TFun B.N D.N)

abbrev castRep := KitRep.fiber (B.rep.seq (E.seq R.F).core)

abbrev baton (A : Lab B.K) := E (B.rep.wire A)

abbrev note (A A' : Lab B.K) : IsoA (baton B E A ⊗ₒ baton B E A') (baton B E (A.prod A')) :=
  (E.mul _ _).trans (E.iso (B.rep.tensIso A A'))

variable {A A' : Lab B.K} (x : R.Gen (baton B E A)) (y : R.Gen (baton B E A'))

lemma mul : (R.castRep B E).sub.mul x y =
    R.runIso (note B E A A') (R.mesh x y) := by
  unfold castRep
  rw [KitRep.sub_mul, KitRep.fiber_tensIso]
  change ((gen _).map (((R.F.mul _ _).hom ≫ₐ R.F.map (E.mul _ _).hom) ≫ₐ
    R.F.map (E.map (B.rep.tensIso A A').hom))).push _ = _
  rw [Mor.seq_assoc, ← AF.map_seq, AF.map_seq, Mor.seq_push]
  rfl

lemma act (g : Lab.Gate A A') : (R.castRep B E).sub.act g x =
    R.runIso (E.iso (B.rep.gate g)) x := rfl

lemma rk_unit : rk (R.castRep B E).sub.unit = 1 := by
  rw [KitRep.sub_unit,Sb.rk_top]
  exact ((len _).iso (Y := _) (X := tUnit _) (R.castRep B E).unit).symm.trans FG.len_unit

structure Logged (size : ℝ) (u : Sb ((R.castRep B E).wire A)) : Prop where
  on : R.door.GenOn (X := baton B E A) u
  rank : rk u ≤ size

lemma logged_unit : R.Logged B E 1 (R.castRep B E).sub.unit :=
  ⟨by rw [KitRep.sub_unit]; exact R.door.genOn_top _, (R.rk_unit ..).le⟩

namespace Logged
variable [LengthComplete D.C] {B R E x y} {r s : ℝ}

lemma mul (hx : R.Logged B E r x) (hy : R.Logged B E s y) :
    R.Logged B E (r*s) ((R.castRep B E).sub.mul x y) := by
  rw [R.mul]
  refine ⟨(hx.on.tensor hy.on).push _,?_⟩
  rw [R.rank_iso,R.rank_mesh]
  exact mul_le_mul hx.rank hy.rank (rk_nonneg _) ((rk_nonneg _).trans hx.rank)

lemma act (hx : R.Logged B E r x) (g : Lab.Gate A A') :
    R.Logged B E r ((R.castRep B E).sub.act g x) := by
  rw [R.act]
  exact ⟨hx.on.push _, (R.rank_iso ..).le.trans hx.rank⟩

end Logged
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage
