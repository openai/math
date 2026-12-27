module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm

/-!
# Betti image of the Kummer class

The minus sign follows the Čech-to-Betti evaluation rule.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray

namespace Scint

open scoped Analytic
open Sing Real unitInterval

variable {k : Type} [Field k] [CharZero k] {X : QP k}
variable (B : Vista k)
variable (n : ℕ) [NeZero n]

lemma betti_germKum :
    (germKum B n).betti = -(QP.gmMark B.emb).winding (ZMod n) := by
  let c := QP.gmMark B.emb
  refine c.winding_ext (deg_betti (germKum B n)) c.deg_winding.neg ?_
  rw [map_neg, c.evalLoop_winding]

  -- Lift the positive loop through power.
  let z := fun t : I => (t:ℝ) * (2 * π * Complex.I) / n
  let y := QP.gmExp B.emb ∘ z
  have val (t) : gmVal B.emb (y t) = Complex.exp (z t) := QP.gmExp_val ..
  let p : Path (y 0) (y 1) :=
    { toFun := y
      continuous_toFun := (QP.continuous_gmExp B.emb).comp (by dsimp [z]; fun_prop)
      source' := rfl
      target' := rfl }
  let P := powerCanopy B n
  have lift (t) : P.map (y t) = c.turnPath 1 t := by
    apply gmVal_injective B.emb
    refine (gmVal_power _ _).trans (Eq.trans ?_ (QP.turnPath_val _ _ _).symm)
    rw [val,
      ← Complex.exp_nat_mul, Int.cast_one, one_mul]
    rw [mul_div_cancel₀ _ (NeZero.ne _)]

  have hs : P.map (y 0) = c.base := (lift 0).trans (c.turnPath 1).source
  have ht : P.map (y 1) = c.base := (lift 1).trans (c.turnPath 1).target
  have eqp : c.loop =
      ((PathQ.mk p).push P.continuous).cast hs.symm ht.symm := by
    apply congrArg PathQ.mk
    apply Path.ext
    exact funext fun t => (lift t).symm

  erw [eqp, (etch_germKum B n).betti_loop (.mk p) hs ht]
  congr 1
  apply ZMod.injective_stdAddChar
  rw [Bud.std_bite, stdAddChar_one]
  change gmVal _ (y _) / gmVal _ (y _) = _
  rw [val,val]
  simp [z]

lemma betti_kum (u : X ⟶ QP.gm k) :
    (kum B n u).betti = -u.B B.emb (ZMod n) ((QP.gmMark B.emb).winding _) := by
  rw [kum, betti_pull, betti_germKum, map_neg]

lemma betti_kum_int (u : X ⟶ QP.gm k) :
    (kum B n u).betti = -bCoeff _ (Int.castRingHom (ZMod n)).toAddMonoidHom
      (bPull (u.hom.continuous_app B.emb) ℤ ((QP.gmMark B.emb).winding ℤ)) := by
  rw [betti_kum, ← bPull_bCoeff, CircleMark.bCoeff_winding]
  rfl

end Scint
end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
