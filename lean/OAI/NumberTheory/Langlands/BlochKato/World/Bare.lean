module

public import OAI.NumberTheory.Langlands.BoothUnit
public import OAI.ArithmeticGeometry.Langlands.BareProduct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact

/-!
# Bare product in external lattice
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Packet

variable {S : Space}

private lemma len_inf {x y : S.pred Mat.one} (d : Apart x y) :
    S.len (x ⊓ y) = S.len x * S.len y := by
  let f (z : S.pred Mat.one) := Cut.place (.single 0) z
  have eq (z : S.pred Mat.one) (g : Sym) : f (g • z) = g • f z := by
    unfold f
    rw [Cut.smul_place]
    rw [show g • Frame.single 0 = Frame.single 0 by ext <;> simp]
  have d' : Apart (f x) (f y) := ((d.map _ (eq y)).symm.map _ (eq x)).symm
  have e := d'.symm.prod (d'.supported_right.unitK (S := S.toMobilePP)) |>.symm
  have e' := (e.supported_left.unitK (S := S.toMobilePP)).prod e
  have l (z : S.pred Mat.one) : f z ≤ Cut.unit := Cut.place_le_place.mpr le_top
  have b := Cut.bare_unit.of_le (l y)
  have h := Cut.inf_tensor_inf Cut.bare_unit b e'
  rw [inf_of_le_left (l x), inf_of_le_right (l y), Cut.tensor_unit, Cut.unit_tensor] at h
  rw [← Cut.rk_place (.single 0), Cut.place_inf]
  rw [← h, Cut.rk_tensor b d'.symm]
  simp [f]

open OrderDual

theorem rk_dual (x : (S.pred Mat.one)ᵒᵈ) :
    rk x = 1 - S.len (ofDual x) := by
  rw [← toDual_ofDual x, rk_toDual, Ranked.dualOffset_eq, S.rk_bot, S.rk_eq, S.len_one, zero_add]
  rfl

theorem space_bare (S : Space) : BareProduct ((S.pred Mat.one)ᵒᵈ) where
  supported x := S.exists_local (ofDual x)
  one := by rw [rk_dual, ofDual_top, S.len.bot, sub_zero]
  rk_inf {x y} d := by
    have h := rk_sup_add_rk_inf (ofDual x) (ofDual y)
    simp only [S.rk_eq, len_inf (show Apart (ofDual x) (ofDual y) from d)] at h
    rw [rk_dual, ofDual_inf, rk_dual, rk_dual]
    linarith

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

theorem bare : BareProduct W.Ext := space_bare _

end OAI.NumberTheory.Langlands.BlochKato.World
