module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TilePrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Spectator pricing theorems
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator

open Elim
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C]
variable (H : Spectator R) (F : TFun C R.B) {A B : C}

theorem wire_gen_map (f : Mor A B) (p : (H.wire F).pred A) :
    (H.wire F).map f p = (R.gen.map (H.obj.inB ◁ₐ F.map f)).push p := by
  rw [gen_map_wl]; rfl

theorem wire_gen_cyl (B : C) (p : (H.wire F).pred A) :
    (H.wire F).ten.cyl B p =
      (R.gen.map (F.joiner H.obj.inB A B).hom).push ((tRight (R.gen (F B))).sub p) := by
  rw [gen_joiner, TFun.joiner_hom, Mor.seq_push]
  rfl

theorem d_broadcast (p : (R.wireOver F).pred A)
    (hp : Bundle.Rational (F A) p) :
    (H.obj.tensor (F A)).d (H.broadcast F p) = Bundle.d (F A) p := by
  have hc : H.broadcast F p = (tLeft H.obj.gen).sub p :=
    TensorPP.ofCategory_lcyl R.G H.obj.gen p
  rw [hc, Bundle.d_left_sub _ _ hp, H.neutral.d_top_zero,
    zero_mul, zero_add, H.rank, EReal.coe_one, mul_one]

variable [Coherent R]

theorem degree_top (A : C) : H.degree F A ⊤ = Bundle.d (F A) ⊤ := by
  have e := H.d_broadcast F (A := A) ⊤ (Bundle.rational_top _)
  rwa [RawPP.Hom.app_top] at e

theorem degree_cyl (B : C) (p : (H.wire F).pred A) (hp : H.degree F A p ≠ ⊥) :
    H.degree F (A ⊗ₒ B) ((H.wire F).ten.cyl B p) =
      H.degree F A p * ↑((H.wire F).mass B) + H.degree F B ⊤ * ↑(rk p) := by
  rw [wire_gen_cyl, H.mass_wire, H.degree_top]
  refine (d_gen_iso _ _).trans ?_
  exact Bundle.d_right_sub (H.obj.tensor (F A)) (F B) ((Bundle.d_ne_bot ..).mp hp)

theorem isPrice : H.IsPrice F where
  sum {A B} p q := by
    rw [(H.wire F).prod_eq_sup, wire_gen_map, wire_gen_map]
    exact d_gen_prod (F.toAF.seq (tLeft H.obj.inB)) (A := A) (B := B) p q
  iso e p := by
    rw [wire_gen_map]
    exact d_gen_iso ((tLeft H.obj.inB).iso (F.toAF.iso e)) p
  cylinder B p hp := (H.degree_cyl F B p hp).ge

theorem priceAPI : PriceAPI :=
  ⟨fun H F => H.isPrice F⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator
